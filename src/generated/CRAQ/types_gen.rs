// Auto-generated concrete types by verus-transpiler
// DO NOT EDIT MANUALLY

use crate::common::collections::hashsets::clone_hashset_u64;
use crate::protocol::CRAQ::craq::*;
use crate::protocol::CRAQ::types::*;
use std::collections::HashSet;
use std::sync::Arc;
use vstd::prelude::*;
use vstd::set::*;

verus! {

pub struct CState {
    pub role: CNodeRole,
    pub history: Arc<Vec<u64>>,
    pub pending_sent: Arc<HashSet<u64>>,
    pub clean_version: u64,
    pub latest_version: u64,
    pub obj_value: u64,
    pub has_predecessor: bool,
    pub predecessor: u64,
    pub has_successor: bool,
    pub successor: u64,
    pub alive: bool,
}

impl Clone for CState {
    #[verifier(external_body)]
    fn clone(&self) -> (res: Self)
    ensures
        crate::common::collections::hash_wf::hash_set_ok(&*self.pending_sent) ==> res@ == self@,
        self.valid() ==> res.valid(),
        res.role == self.role,
        res.clean_version == self.clean_version,
        res.latest_version == self.latest_version,
        res.obj_value == self.obj_value,
        res.has_predecessor == self.has_predecessor,
        res.predecessor == self.predecessor,
        res.has_successor == self.has_successor,
        res.successor == self.successor,
        res.alive == self.alive,
    {
        CState {
            role: self.role,
            history: self.history.clone(),
            pending_sent: self.pending_sent.clone(),
            clean_version: self.clean_version,
            latest_version: self.latest_version,
            obj_value: self.obj_value,
            has_predecessor: self.has_predecessor,
            predecessor: self.predecessor,
            has_successor: self.has_successor,
            successor: self.successor,
            alive: self.alive,
        }
    }
}

impl CState {
    pub open spec fn valid(&self) -> bool {
        &&& self.role.valid()
        &&& crate::common::collections::hash_wf::hash_set_ok(&*self.pending_sent)
    }
}

impl View for CState {
    type V = LState;

    open spec fn view(&self) -> LState {
        LState {
            role: self.role@,
            history: self.history@.map(|i: int, x: u64| x as int),
            pending_sent: self.pending_sent@.map(|x: u64| x as int),
            clean_version: self.clean_version as int,
            latest_version: self.latest_version as int,
            obj_value: self.obj_value as int,
            has_predecessor: self.has_predecessor,
            predecessor: self.predecessor as int,
            has_successor: self.has_successor,
            successor: self.successor as int,
            alive: self.alive,
        }
    }
}

#[derive(Clone, Copy)]
pub struct CConstants {
    pub node_id: u64,
    pub chain_len: u64,
}

impl CConstants {
    pub open spec fn valid(&self) -> bool {
        true
    }
}

impl View for CConstants {
    type V = LConstants;

    open spec fn view(&self) -> LConstants {
        LConstants {
            node_id: self.node_id as int,
            chain_len: self.chain_len as int,
        }
    }
}

#[derive(Clone, Copy)]
pub enum CNodeRole {
    Head,
    Middle,
    Tail,
}

impl CNodeRole {
    pub open spec fn valid(&self) -> bool {
        match self {
            CNodeRole::Head => true,
            CNodeRole::Middle => true,
            CNodeRole::Tail => true,
        }
    }
}

impl View for CNodeRole {
    type V = LNodeRole;

    open spec fn view(&self) -> LNodeRole {
        match self {
            CNodeRole::Head => LNodeRole::Head,
            CNodeRole::Middle => LNodeRole::Middle,
            CNodeRole::Tail => LNodeRole::Tail,
        }
    }
}

#[derive(Clone, Copy)]
pub enum CCraqMessage {
    Forward {
        version: u64,
        value: u64,
    },
    Ack {
        version: u64,
        value: u64,
    },
    VersionQuery {
        requester: u64,
    },
    VersionReply {
        requester: u64,
        version: u64,
    },
}

impl CCraqMessage {
    pub open spec fn valid(&self) -> bool {
        match self {
            CCraqMessage::Forward { version, value } => true,
            CCraqMessage::Ack { version, value } => true,
            CCraqMessage::VersionQuery { requester } => true,
            CCraqMessage::VersionReply { requester, version } => true,
        }
    }
}

impl View for CCraqMessage {
    type V = LCraqMessage;

    open spec fn view(&self) -> LCraqMessage {
        match self {
            CCraqMessage::Forward { version, value } => LCraqMessage::Forward { version: *version as int, value: *value as int },
            CCraqMessage::Ack { version, value } => LCraqMessage::Ack { version: *version as int, value: *value as int },
            CCraqMessage::VersionQuery { requester } => LCraqMessage::VersionQuery { requester: *requester as int },
            CCraqMessage::VersionReply { requester, version } => LCraqMessage::VersionReply { requester: *requester as int, version: *version as int },
        }
    }
}

} // verus!
