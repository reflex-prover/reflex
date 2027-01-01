//! CRAQ protocol host implementation.
//!
//! Bridges the generic framework traits with the transpiler-generated
//! verified exec functions. The host scheduler maps incoming network
//! messages to the appropriate C* function calls, mirroring the ChainReplication
//! host but with CRAQ's versioned dirty-read model.

use crate::common::framework::args_t::*;
use crate::common::framework::protocol_trait::*;
use crate::common::native::io_s::*;
use crate::generated::CRAQ::craq_gen;
use crate::generated::CRAQ::types_gen::*;
use crate::implementation::CRAQ::message::*;
use std::collections::HashSet;
use std::sync::Arc;

/// CRAQ protocol configuration.
pub struct CraqConfig {
    /// All peer endpoints (ordered along the chain: index 0 = head, last = tail).
    pub peers: Vec<EndPoint>,
    /// This node's index in the peers list (determines role).
    pub my_index: u64,
    /// This node's address, copied from `me`.
    pub _me: EndPoint,
}

impl ProtocolConfig for CraqConfig {
    fn parse_config(me: &EndPoint, args: &Args) -> Option<Self> {
        // Expected args format: [endpoint0, endpoint1, ..., endpointN]
        // Ordered along the chain: index 0 = head, last index = tail.
        // The endpoint matching `me` determines my_index.
        if args.len() < 1 {
            eprintln!("CRAQ: need at least 1 arg (chain of >= 1 node)");
            return None;
        }

        let mut peers: Vec<EndPoint> = Vec::new();
        let mut my_index: Option<u64> = None;

        for i in 0..args.len() {
            let ep = EndPoint {
                id: args[i].clone(),
            };
            if ep.id == me.id {
                my_index = Some(i as u64);
            }
            peers.push(ep);
        }

        let my_index = match my_index {
            Some(idx) => idx,
            None => {
                eprintln!("CRAQ: own endpoint not found in args");
                return None;
            }
        };

        Some(CraqConfig {
            peers,
            my_index,
            _me: me.clone(),
        })
    }

    fn get_peers(&self) -> &Vec<EndPoint> {
        &self.peers
    }
}

/// The CRAQ host wrapping protocol state.
pub struct CraqHost {
    /// The verified protocol state.
    pub state: CState,
}

impl CraqHost {
    /// Build the protocol constants for this node.
    fn constants(config: &CraqConfig) -> CConstants {
        CConstants {
            node_id: config.my_index,
            chain_len: config.peers.len() as u64,
        }
    }

    /// Get the successor endpoint (if any).
    fn successor_endpoint(config: &CraqConfig, state: &CState) -> Option<EndPoint> {
        if state.has_successor {
            let succ_idx = state.successor as usize;
            if succ_idx < config.peers.len() {
                Some(config.peers[succ_idx].clone_up_to_view())
            } else {
                None
            }
        } else {
            None
        }
    }

    /// Get the predecessor endpoint (if any).
    fn predecessor_endpoint(config: &CraqConfig, state: &CState) -> Option<EndPoint> {
        if state.has_predecessor {
            let pred_idx = state.predecessor as usize;
            if pred_idx < config.peers.len() {
                Some(config.peers[pred_idx].clone_up_to_view())
            } else {
                None
            }
        } else {
            None
        }
    }

    /// Pick the smallest pending version that is >= 1 and <= latest_version,
    /// so that `history[version - 1]` is in range (history.len() == latest_version).
    fn pick_pending_version(state: &CState) -> Option<u64> {
        let mut best: Option<u64> = None;
        for &v in state.pending_sent.iter() {
            if v >= 1 && v <= state.latest_version {
                if best.map_or(true, |b| v < b) {
                    best = Some(v);
                }
            }
        }
        best
    }

    /// Head node step: handle ClientWrite / Ack / VersionReply, timer forward.
    fn head_step(
        &mut self,
        config: &CraqConfig,
        packet: Option<GenericPacket<CraqMessage>>,
    ) -> StepResult<CraqMessage> {
        if !self.state.alive {
            return StepResult {
                ok: true,
                outbound: GenericOutbound::None,
            };
        }

        if let Some(pkt) = packet {
            match pkt.msg {
                CraqMessage::ClientWrite { value } => {
                    return self.head_receive_write(config, value);
                }
                CraqMessage::Ack { version, value } => {
                    return self.receive_ack(config, version, value);
                }
                CraqMessage::VersionReply {
                    requester, version
                } => {
                    if requester != config.my_index {
                        return StepResult {
                            ok: true,
                            outbound: GenericOutbound::None,
                        };
                    }
                    return self.receive_version_reply(config, version);
                }
                _ => {
                    return StepResult {
                        ok: true,
                        outbound: GenericOutbound::None,
                    };
                }
            }
        }

        // No message -- try round-robin internal action: forward to successor
        self.try_forward_to_successor(config)
    }

    /// Middle node step: handle Forward / Ack / ClientRead / VersionReply, timer forward.
    fn middle_step(
        &mut self,
        config: &CraqConfig,
        packet: Option<GenericPacket<CraqMessage>>,
    ) -> StepResult<CraqMessage> {
        if !self.state.alive {
            return StepResult {
                ok: true,
                outbound: GenericOutbound::None,
            };
        }

        if let Some(pkt) = packet {
            match pkt.msg {
                CraqMessage::Forward { version, value } => {
                    return self.receive_update(config, version, value);
                }
                CraqMessage::Ack { version, value } => {
                    return self.receive_ack(config, version, value);
                }
                CraqMessage::ClientRead => {
                    return self.client_read(config);
                }
                CraqMessage::VersionReply {
                    requester, version
                } => {
                    if requester != config.my_index {
                        return StepResult {
                            ok: true,
                            outbound: GenericOutbound::None,
                        };
                    }
                    return self.receive_version_reply(config, version);
                }
                _ => {
                    return StepResult {
                        ok: true,
                        outbound: GenericOutbound::None,
                    };
                }
            }
        }

        // No message -- try round-robin internal action: forward to successor
        self.try_forward_to_successor(config)
    }

    /// Tail node step: handle Forward / ClientRead / VersionQuery, timer commit.
    fn tail_step(
        &mut self,
        config: &CraqConfig,
        packet: Option<GenericPacket<CraqMessage>>,
    ) -> StepResult<CraqMessage> {
        if !self.state.alive {
            return StepResult {
                ok: true,
                outbound: GenericOutbound::None,
            };
        }

        if let Some(pkt) = packet {
            match pkt.msg {
                CraqMessage::Forward { version, value } => {
                    return self.receive_update(config, version, value);
                }
                CraqMessage::ClientRead => {
                    return self.client_read(config);
                }
                CraqMessage::VersionQuery { requester } => {
                    return self.tail_handle_version_query(config, requester);
                }
                _ => {
                    return StepResult {
                        ok: true,
                        outbound: GenericOutbound::None,
                    };
                }
            }
        }

        // No message -- try round-robin internal action: commit
        self.try_tail_commit(config)
    }

    /// Head: receive a ClientWrite, create the new dirty version and ack chain.
    fn head_receive_write(
        &mut self,
        config: &CraqConfig,
        value: u64,
    ) -> StepResult<CraqMessage> {
        if !matches!(self.state.role, CNodeRole::Head) {
            return StepResult {
                ok: true,
                outbound: GenericOutbound::None,
            };
        }
        if !self.state.alive {
            return StepResult {
                ok: true,
                outbound: GenericOutbound::None,
            };
        }

        let constants = Self::constants(config);
        let (ns, _sent) = craq_gen::CHeadReceiveWrite(&self.state, &constants, &value);
        self.state = ns;

        StepResult {
            ok: true,
            outbound: GenericOutbound::None,
        }
    }

    /// Head/Middle: pick a pending version and forward it to the successor.
    fn try_forward_to_successor(&mut self, config: &CraqConfig) -> StepResult<CraqMessage> {
        if !matches!(self.state.role, CNodeRole::Head | CNodeRole::Middle) {
            return StepResult {
                ok: true,
                outbound: GenericOutbound::None,
            };
        }
        if !self.state.alive {
            return StepResult {
                ok: true,
                outbound: GenericOutbound::None,
            };
        }
        if !self.state.has_successor {
            return StepResult {
                ok: true,
                outbound: GenericOutbound::None,
            };
        }
        let version = match Self::pick_pending_version(&self.state) {
            Some(v) => v,
            None => {
                return StepResult {
                    ok: true,
                    outbound: GenericOutbound::None,
                }
            }
        };

        let constants = Self::constants(config);
        let (ns, _sent) = craq_gen::CForwardToSuccessor(&self.state, &constants, &version);
        self.state = ns;

        match Self::successor_endpoint(config, &self.state) {
            Some(succ_ep) => {
                let value = self.state.history[version as usize - 1];
                StepResult {
                    ok: true,
                    outbound: GenericOutbound::Send {
                        dst: succ_ep,
                        msg: CraqMessage::Forward { version, value },
                    },
                }
            }
            None => StepResult {
                ok: true,
                outbound: GenericOutbound::None,
            },
        }
    }

    /// Middle/Tail: receive a Forward message, append the version.
    fn receive_update(
        &mut self,
        config: &CraqConfig,
        version: u64,
        value: u64,
    ) -> StepResult<CraqMessage> {
        if !matches!(self.state.role, CNodeRole::Middle | CNodeRole::Tail) {
            return StepResult {
                ok: true,
                outbound: GenericOutbound::None,
            };
        }
        if !self.state.alive {
            return StepResult {
                ok: true,
                outbound: GenericOutbound::None,
            };
        }
        // CReceiveUpdate requires version == latest_version + 1.
        if version != self.state.latest_version.wrapping_add(1) {
            return StepResult {
                ok: true,
                outbound: GenericOutbound::None,
            };
        }

        let constants = Self::constants(config);
        let (ns, _sent) = craq_gen::CReceiveUpdate(&self.state, &constants, &version, &value);
        self.state = ns;

        StepResult {
            ok: true,
            outbound: GenericOutbound::None,
        }
    }

    /// Tail: commit the next version and send the Ack to the predecessor.
    fn try_tail_commit(&mut self, config: &CraqConfig) -> StepResult<CraqMessage> {
        if !matches!(self.state.role, CNodeRole::Tail) {
            return StepResult {
                ok: true,
                outbound: GenericOutbound::None,
            };
        }
        if !self.state.alive {
            return StepResult {
                ok: true,
                outbound: GenericOutbound::None,
            };
        }
        // CTailCommit requires version == clean_version + 1 and version <= latest_version.
        let version = self.state.clean_version.wrapping_add(1);
        if version > self.state.latest_version {
            return StepResult {
                ok: true,
                outbound: GenericOutbound::None,
            };
        }

        let constants = Self::constants(config);
        let (ns, _sent) = craq_gen::CTailCommit(&self.state, &constants, &version);
        self.state = ns;
        let value = self.state.obj_value;

        match Self::predecessor_endpoint(config, &self.state) {
            Some(pred_ep) => StepResult {
                ok: true,
                outbound: GenericOutbound::Send {
                    dst: pred_ep,
                    msg: CraqMessage::Ack { version, value },
                },
            },
            None => StepResult {
                ok: true,
                outbound: GenericOutbound::None,
            },
        }
    }

    /// Head/Middle: receive an Ack, mark version clean, propagate up the chain.
    fn receive_ack(
        &mut self,
        config: &CraqConfig,
        version: u64,
        value: u64,
    ) -> StepResult<CraqMessage> {
        if !matches!(self.state.role, CNodeRole::Head | CNodeRole::Middle) {
            return StepResult {
                ok: true,
                outbound: GenericOutbound::None,
            };
        }
        if !self.state.alive {
            return StepResult {
                ok: true,
                outbound: GenericOutbound::None,
            };
        }
        if !self.state.pending_sent.contains(&version) {
            return StepResult {
                ok: true,
                outbound: GenericOutbound::None,
            };
        }

        let constants = Self::constants(config);
        let (ns, _sent) = craq_gen::CReceiveAck(&self.state, &constants, &version, &value);
        self.state = ns;

        // Propagate Ack to predecessor if this is a Middle node (Head has none).
        if matches!(self.state.role, CNodeRole::Middle) {
            match Self::predecessor_endpoint(config, &self.state) {
                Some(pred_ep) => {
                    return StepResult {
                        ok: true,
                        outbound: GenericOutbound::Send {
                            dst: pred_ep,
                            msg: CraqMessage::Ack { version, value },
                        },
                    };
                }
                None => {}
            }
        }

        StepResult {
            ok: true,
            outbound: GenericOutbound::None,
        }
    }

    /// Any node: serve a client read locally when clean, or query the tail when dirty.
    fn client_read(&mut self, config: &CraqConfig) -> StepResult<CraqMessage> {
        if !self.state.alive {
            return StepResult {
                ok: true,
                outbound: GenericOutbound::None,
            };
        }

        let constants = Self::constants(config);

        // Clean read: serve locally.
        if self.state.clean_version == self.state.latest_version
            && self.state.pending_sent.is_empty()
        {
            let (ns, _value, _sent) = craq_gen::CClientReadClean(&self.state, &constants);
            self.state = ns;
            return StepResult {
                ok: true,
                outbound: GenericOutbound::None,
            };
        }

        // Dirty read: only non-tail nodes can query the tail.
        if !matches!(self.state.role, CNodeRole::Head | CNodeRole::Middle) {
            return StepResult {
                ok: true,
                outbound: GenericOutbound::None,
            };
        }
        if self.state.clean_version >= self.state.latest_version {
            return StepResult {
                ok: true,
                outbound: GenericOutbound::None,
            };
        }

        let (ns, _sent) = craq_gen::CClientReadDirty(&self.state, &constants);
        self.state = ns;

        match Self::tail_endpoint(config) {
            Some(tail_ep) => StepResult {
                ok: true,
                outbound: GenericOutbound::Send {
                    dst: tail_ep,
                    msg: CraqMessage::VersionQuery {
                        requester: config.my_index,
                    },
                },
            },
            None => StepResult {
                ok: true,
                outbound: GenericOutbound::None,
            },
        }
    }

    /// Tail: answer a VersionQuery with its committed version.
    fn tail_handle_version_query(
        &mut self,
        config: &CraqConfig,
        requester: u64,
    ) -> StepResult<CraqMessage> {
        if !matches!(self.state.role, CNodeRole::Tail) {
            return StepResult {
                ok: true,
                outbound: GenericOutbound::None,
            };
        }
        if !self.state.alive {
            return StepResult {
                ok: true,
                outbound: GenericOutbound::None,
            };
        }

        let constants = Self::constants(config);
        let (ns, _sent) = craq_gen::CTailHandleVersionQuery(&self.state, &constants, &requester);
        self.state = ns;
        let version = self.state.clean_version;

        // Reply directly to the requesting node's endpoint.
        if requester < config.peers.len() as u64 {
            StepResult {
                ok: true,
                outbound: GenericOutbound::Send {
                    dst: config.peers[requester as usize].clone_up_to_view(),
                    msg: CraqMessage::VersionReply { requester, version },
                },
            }
        } else {
            StepResult {
                ok: true,
                outbound: GenericOutbound::None,
            }
        }
    }

    /// Head/Middle: serve the read from the VersionReply's committed version.
    fn receive_version_reply(
        &mut self,
        config: &CraqConfig,
        version: u64,
    ) -> StepResult<CraqMessage> {
        if !matches!(self.state.role, CNodeRole::Head | CNodeRole::Middle) {
            return StepResult {
                ok: true,
                outbound: GenericOutbound::None,
            };
        }
        if !self.state.alive {
            return StepResult {
                ok: true,
                outbound: GenericOutbound::None,
            };
        }
        // CReceiveVersionReply requires 0 <= version <= latest_version.
        if version > self.state.latest_version {
            return StepResult {
                ok: true,
                outbound: GenericOutbound::None,
            };
        }

        let constants = Self::constants(config);
        let (ns, _read_value, _sent) = craq_gen::CReceiveVersionReply(&self.state, &constants, &version);
        self.state = ns;

        // The read value would be returned to the client in a deployment; it is
        // consumed here as a no-op on the network, mirroring ChainReplication.
        let _ = _read_value;

        StepResult {
            ok: true,
            outbound: GenericOutbound::None,
        }
    }

    /// Get the tail endpoint (last index in the chain).
    fn tail_endpoint(config: &CraqConfig) -> Option<EndPoint> {
        if config.peers.is_empty() {
            None
        } else {
            Some(config.peers[config.peers.len() - 1].clone_up_to_view())
        }
    }
}

impl ProtocolHost for CraqHost {
    type Msg = CraqMessage;
    type Cfg = CraqConfig;

    fn init(config: &Self::Cfg) -> Option<Self> {
        let constants = Self::constants(config);
        if constants.chain_len < 1 {
            return None;
        }
        if constants.node_id >= constants.chain_len {
            return None;
        }
        if constants.node_id >= u64::MAX {
            return None;
        }

        if constants.node_id == 0 {
            // Head node: CInit requires node_id >= 1, so build the head state directly.
            let state = CState {
                role: CNodeRole::Head,
                history: Arc::new(Vec::new()),
                pending_sent: Arc::new(HashSet::new()),
                clean_version: 0,
                latest_version: 0,
                obj_value: 0,
                has_predecessor: false,
                predecessor: 0,
                has_successor: constants.chain_len > 1,
                successor: if constants.chain_len > 1 { 1 } else { 0 },
                alive: true,
            };
            Some(CraqHost { state })
        } else {
            let state = craq_gen::CInit(&constants);
            Some(CraqHost { state })
        }
    }

    fn next(
        &mut self,
        config: &Self::Cfg,
        packet: Option<GenericPacket<Self::Msg>>,
    ) -> StepResult<Self::Msg> {
        match &self.state.role {
            CNodeRole::Head => self.head_step(config, packet),
            CNodeRole::Middle => self.middle_step(config, packet),
            CNodeRole::Tail => self.tail_step(config, packet),
        }
    }
}