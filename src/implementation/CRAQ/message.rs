//! CRAQ protocol network messages.
//!
//! Extends the CRAQ chain-message set with client-facing variants
//! (ClientWrite / ClientRead) so a client can drive writes into the head and
//! reads from any node, matching the CRAQ spec's dirty-read model where a node
//! that has unacknowledged versions queries the tail for the committed version.

use crate::common::framework::protocol_trait::ProtocolMessage;

#[derive(Clone)]
pub enum CraqMessage {
    /// Forward a write (version, value) to the next node in the chain.
    Forward {
        version: u64,
        value: u64,
    },
    /// Acknowledge a committed version back up the chain.
    Ack {
        version: u64,
        value: u64,
    },
    /// A non-tail node asks the tail for its latest committed version.
    VersionQuery {
        requester: u64,
    },
    /// The tail replies with its committed version.
    VersionReply {
        requester: u64,
        version: u64,
    },
    /// Client sends a write request to the head.
    ClientWrite {
        value: u64,
    },
    /// Client sends a read request to any node.
    ClientRead,
}

// Message tags for serialization
const TAG_FORWARD: u64 = 1;
const TAG_ACK: u64 = 2;
const TAG_VERSION_QUERY: u64 = 3;
const TAG_VERSION_REPLY: u64 = 4;
const TAG_CLIENT_WRITE: u64 = 5;
const TAG_CLIENT_READ: u64 = 6;

/// Read a u64 from a byte slice at the given byte offset.
fn read_u64(data: &Vec<u8>, offset: usize) -> u64 {
    u64::from_le_bytes([
        data[offset + 0],
        data[offset + 1],
        data[offset + 2],
        data[offset + 3],
        data[offset + 4],
        data[offset + 5],
        data[offset + 6],
        data[offset + 7],
    ])
}

impl ProtocolMessage for CraqMessage {
    fn serialize_to_bytes(&self, buf: &mut Vec<u8>) {
        match self {
            CraqMessage::Forward { version, value } => {
                buf.extend_from_slice(&TAG_FORWARD.to_le_bytes());
                buf.extend_from_slice(&version.to_le_bytes());
                buf.extend_from_slice(&value.to_le_bytes());
            }
            CraqMessage::Ack { version, value } => {
                buf.extend_from_slice(&TAG_ACK.to_le_bytes());
                buf.extend_from_slice(&version.to_le_bytes());
                buf.extend_from_slice(&value.to_le_bytes());
            }
            CraqMessage::VersionQuery { requester } => {
                buf.extend_from_slice(&TAG_VERSION_QUERY.to_le_bytes());
                buf.extend_from_slice(&requester.to_le_bytes());
            }
            CraqMessage::VersionReply { requester, version } => {
                buf.extend_from_slice(&TAG_VERSION_REPLY.to_le_bytes());
                buf.extend_from_slice(&requester.to_le_bytes());
                buf.extend_from_slice(&version.to_le_bytes());
            }
            CraqMessage::ClientWrite { value } => {
                buf.extend_from_slice(&TAG_CLIENT_WRITE.to_le_bytes());
                buf.extend_from_slice(&value.to_le_bytes());
            }
            CraqMessage::ClientRead => {
                buf.extend_from_slice(&TAG_CLIENT_READ.to_le_bytes());
            }
        }
    }

    fn deserialize_from_bytes(data: &Vec<u8>) -> Option<Self> {
        if data.len() < 8 {
            return None;
        }
        let tag = read_u64(data, 0);
        match tag {
            TAG_FORWARD => {
                if data.len() < 24 {
                    return None;
                }
                let version = read_u64(data, 8);
                let value = read_u64(data, 16);
                Some(CraqMessage::Forward { version, value })
            }
            TAG_ACK => {
                if data.len() < 24 {
                    return None;
                }
                let version = read_u64(data, 8);
                let value = read_u64(data, 16);
                Some(CraqMessage::Ack { version, value })
            }
            TAG_VERSION_QUERY => {
                if data.len() < 16 {
                    return None;
                }
                let requester = read_u64(data, 8);
                Some(CraqMessage::VersionQuery { requester })
            }
            TAG_VERSION_REPLY => {
                if data.len() < 24 {
                    return None;
                }
                let requester = read_u64(data, 8);
                let version = read_u64(data, 16);
                Some(CraqMessage::VersionReply { requester, version })
            }
            TAG_CLIENT_WRITE => {
                if data.len() < 16 {
                    return None;
                }
                let value = read_u64(data, 8);
                Some(CraqMessage::ClientWrite { value })
            }
            TAG_CLIENT_READ => Some(CraqMessage::ClientRead),
            _ => None,
        }
    }
}