// Auto-generated concrete types by verus-transpiler
// DO NOT EDIT MANUALLY

use crate::common::collections::hashsets::clone_hashset_u64;
use crate::implementation::Raft::helpers::*;
use crate::implementation::Raft::membership_helpers::*;
use crate::protocol::Raft::membership::*;
use crate::protocol::Raft::raft::*;
use crate::protocol::Raft::raft_composite::*;
use crate::protocol::Raft::types::*;
use std::collections::HashMap;
use std::collections::HashSet;
use std::sync::Arc;
use vstd::prelude::*;
use vstd::set::*;
use vstd::set_lib::*;

verus! {

pub struct CLogEntry {
    pub term: u64,
    pub value: u64,
    pub change: CConfChange,
}

impl Clone for CLogEntry {
    fn clone(&self) -> (res: Self)
    ensures
        res@ == self@,
        self.valid() ==> res.valid(),
        res.term == self.term,
        res.value == self.value,
    {
        CLogEntry {
            term: self.term,
            value: self.value,
            change: self.change.clone(),
        }
    }
}

impl CLogEntry {
    pub open spec fn valid(&self) -> bool {
        &&& self.change.valid()
    }
}

impl View for CLogEntry {
    type V = LLogEntry;

    open spec fn view(&self) -> LLogEntry {
        LLogEntry {
            term: self.term as int,
            value: self.value as int,
            change: self.change@,
        }
    }
}

pub struct CReadReq {
    pub ctx: u64,
    pub tag: u64,
    pub read_index: u64,
    pub has_origin: bool,
    pub origin: u64,
    pub acks: HashSet<u64>,
}

impl Clone for CReadReq {
    fn clone(&self) -> (res: Self)
    ensures
        crate::common::collections::hash_wf::hash_set_ok(&self.acks) ==> res@ == self@,
        self.valid() ==> res.valid(),
        res.ctx == self.ctx,
        res.tag == self.tag,
        res.read_index == self.read_index,
        res.has_origin == self.has_origin,
        res.origin == self.origin,
    {
        CReadReq {
            ctx: self.ctx,
            tag: self.tag,
            read_index: self.read_index,
            has_origin: self.has_origin,
            origin: self.origin,
            acks: clone_hashset_u64(&self.acks),
        }
    }
}

impl CReadReq {
    pub open spec fn valid(&self) -> bool {
        &&& crate::common::collections::hash_wf::hash_set_ok(&self.acks)
    }
}

impl View for CReadReq {
    type V = LReadReq;

    open spec fn view(&self) -> LReadReq {
        LReadReq {
            ctx: self.ctx as int,
            tag: self.tag as int,
            read_index: self.read_index as int,
            has_origin: self.has_origin,
            origin: self.origin as int,
            acks: self.acks@.map(|x: u64| x as int),
        }
    }
}

pub struct CState {
    pub current_term: u64,
    pub role: CServerRole,
    pub has_voted: bool,
    pub voted_for: u64,
    pub log: Arc<Vec<CLogEntry>>,
    pub commit_index: u64,
    pub votes_granted: Arc<HashSet<u64>>,
    pub match_index: Arc<HashMap<u64, u64>>,
    pub next_index: Arc<HashMap<u64, u64>>,
    pub config: Arc<HashSet<u64>>,
    pub outgoing: Arc<HashSet<u64>>,
    pub conf_index: u64,
    pub pending_reads: Arc<Vec<CReadReq>>,
    pub served_ctxs: Arc<HashSet<u64>>,
}

impl Clone for CState {
    #[verifier(external_body)]
    fn clone(&self) -> (res: Self)
    ensures
        crate::common::collections::hash_wf::hash_set_ok(&*self.votes_granted) && crate::common::collections::hash_wf::hash_map_ok(&*self.match_index) && crate::common::collections::hash_wf::hash_map_ok(&*self.next_index) && crate::common::collections::hash_wf::hash_set_ok(&*self.config) && crate::common::collections::hash_wf::hash_set_ok(&*self.outgoing) && crate::common::collections::hash_wf::hash_set_ok(&*self.served_ctxs) ==> res@ == self@,
        self.valid() ==> res.valid(),
        res.current_term == self.current_term,
        res.role == self.role,
        res.has_voted == self.has_voted,
        res.voted_for == self.voted_for,
        res.commit_index == self.commit_index,
        res.conf_index == self.conf_index,
    {
        CState {
            current_term: self.current_term,
            role: self.role,
            has_voted: self.has_voted,
            voted_for: self.voted_for,
            log: self.log.clone(),
            commit_index: self.commit_index,
            votes_granted: self.votes_granted.clone(),
            match_index: self.match_index.clone(),
            next_index: self.next_index.clone(),
            config: self.config.clone(),
            outgoing: self.outgoing.clone(),
            conf_index: self.conf_index,
            pending_reads: self.pending_reads.clone(),
            served_ctxs: self.served_ctxs.clone(),
        }
    }
}

impl CState {
    pub open spec fn valid(&self) -> bool {
        &&& self.role.valid()
        &&& crate::common::collections::hash_wf::hash_set_ok(&*self.votes_granted)
        &&& crate::common::collections::hash_wf::hash_map_ok(&*self.match_index)
        &&& crate::common::collections::hash_wf::hash_map_ok(&*self.next_index)
        &&& crate::common::collections::hash_wf::hash_set_ok(&*self.config)
        &&& crate::common::collections::hash_wf::hash_set_ok(&*self.outgoing)
        &&& crate::common::collections::hash_wf::hash_set_ok(&*self.served_ctxs)
    }
}

impl View for CState {
    type V = LState;

    open spec fn view(&self) -> LState {
        LState {
            current_term: self.current_term as int,
            role: self.role@,
            has_voted: self.has_voted,
            voted_for: self.voted_for as int,
            log: self.log@.map(|i: int, x: CLogEntry| x@),
            commit_index: self.commit_index as int,
            votes_granted: self.votes_granted@.map(|x: u64| x as int),
            match_index: self.match_index@,
            next_index: self.next_index@,
            config: self.config@.map(|x: u64| x as int),
            outgoing: self.outgoing@.map(|x: u64| x as int),
            conf_index: self.conf_index as int,
            pending_reads: self.pending_reads@.map(|i: int, x: CReadReq| x@),
            served_ctxs: self.served_ctxs@.map(|x: u64| x as int),
        }
    }
}

pub struct CRaftPacket {
    pub src: u64,
    pub dst: u64,
    pub msg: CRaftMessage,
}

impl Clone for CRaftPacket {
    fn clone(&self) -> (res: Self)
    ensures
        res@ == self@,
        self.valid() ==> res.valid(),
        res.src == self.src,
        res.dst == self.dst,
    {
        CRaftPacket {
            src: self.src,
            dst: self.dst,
            msg: self.msg.clone(),
        }
    }
}

impl CRaftPacket {
    pub open spec fn valid(&self) -> bool {
        &&& self.msg.valid()
    }
}

impl View for CRaftPacket {
    type V = LRaftPacket;

    open spec fn view(&self) -> LRaftPacket {
        LRaftPacket {
            src: self.src as int,
            dst: self.dst as int,
            msg: self.msg@,
        }
    }
}

pub struct CConstants {
    pub servers: HashSet<u64>,
    pub init_config: HashSet<u64>,
    pub my_id: u64,
}

impl Clone for CConstants {
    fn clone(&self) -> (res: Self)
    ensures
        crate::common::collections::hash_wf::hash_set_ok(&self.servers) && crate::common::collections::hash_wf::hash_set_ok(&self.init_config) ==> res@ == self@,
        self.valid() ==> res.valid(),
        res.my_id == self.my_id,
    {
        CConstants {
            servers: clone_hashset_u64(&self.servers),
            init_config: clone_hashset_u64(&self.init_config),
            my_id: self.my_id,
        }
    }
}

impl CConstants {
    pub open spec fn valid(&self) -> bool {
        &&& crate::common::collections::hash_wf::hash_set_ok(&self.servers)
        &&& crate::common::collections::hash_wf::hash_set_ok(&self.init_config)
    }
}

impl View for CConstants {
    type V = LConstants;

    open spec fn view(&self) -> LConstants {
        LConstants {
            servers: self.servers@.map(|x: u64| x as int),
            init_config: self.init_config@.map(|x: u64| x as int),
            my_id: self.my_id as int,
        }
    }
}

#[derive(Clone, Copy)]
pub enum CServerRole {
    Follower,
    Candidate,
    Leader,
}

impl CServerRole {
    pub open spec fn valid(&self) -> bool {
        match self {
            CServerRole::Follower => true,
            CServerRole::Candidate => true,
            CServerRole::Leader => true,
        }
    }
}

impl View for CServerRole {
    type V = LServerRole;

    open spec fn view(&self) -> LServerRole {
        match self {
            CServerRole::Follower => LServerRole::Follower,
            CServerRole::Candidate => LServerRole::Candidate,
            CServerRole::Leader => LServerRole::Leader,
        }
    }
}

pub enum CConfChange {
    NoChange,
    AddVoter {
        node: u64,
    },
    RemoveVoter {
        node: u64,
    },
    EnterJoint {
        adds: HashSet<u64>,
        removes: HashSet<u64>,
    },
    LeaveJoint,
}

impl Clone for CConfChange {
    fn clone(&self) -> (res: Self)
    ensures
        res@ == self@,
        res.valid() == self.valid(),
    {
        match self {
            CConfChange::NoChange => CConfChange::NoChange,
            CConfChange::AddVoter { node } => CConfChange::AddVoter { node: *node },
            CConfChange::RemoveVoter { node } => CConfChange::RemoveVoter { node: *node },
            CConfChange::EnterJoint { adds, removes } => { proof { crate::common::collections::hash_wf::trusted_hash_set_ok(adds); crate::common::collections::hash_wf::trusted_hash_set_ok(removes); } CConfChange::EnterJoint { adds: clone_hashset_u64(adds), removes: clone_hashset_u64(removes) } },
            CConfChange::LeaveJoint => CConfChange::LeaveJoint,
        }
    }
}

impl CConfChange {
    pub open spec fn valid(&self) -> bool {
        match self {
            CConfChange::NoChange => true,
            CConfChange::AddVoter { node } => true,
            CConfChange::RemoveVoter { node } => true,
            CConfChange::EnterJoint { adds, removes } => true,
            CConfChange::LeaveJoint => true,
        }
    }
}

impl View for CConfChange {
    type V = LConfChange;

    open spec fn view(&self) -> LConfChange {
        match self {
            CConfChange::NoChange => LConfChange::NoChange,
            CConfChange::AddVoter { node } => LConfChange::AddVoter { node: *node as int },
            CConfChange::RemoveVoter { node } => LConfChange::RemoveVoter { node: *node as int },
            CConfChange::EnterJoint { adds, removes } => LConfChange::EnterJoint { adds: adds@.map(|x: u64| x as int), removes: removes@.map(|x: u64| x as int) },
            CConfChange::LeaveJoint => LConfChange::LeaveJoint,
        }
    }
}

pub enum CRaftMessage {
    RequestVote {
        term: u64,
        candidate: u64,
        last_log_index: u64,
        last_log_term: u64,
    },
    VoteResponse {
        term: u64,
        granted: bool,
        voter: u64,
    },
    CommitInfo {
        term: u64,
        commit: u64,
        commit_term: u64,
    },
    AppendEntries {
        term: u64,
        leader: u64,
        prev_index: u64,
        prev_term: u64,
        entry_term: u64,
        value: u64,
        entry_change: CConfChange,
        has_entry: bool,
        leader_commit: u64,
        read_ctx: u64,
    },
    AppendResponse {
        term: u64,
        success: bool,
        match_index: u64,
        follower: u64,
        read_ctx: u64,
    },
    ReadIndexResp {
        term: u64,
        ctx: u64,
        index: u64,
        origin: u64,
    },
    Snapshot {
        term: u64,
        index: u64,
        snap_term: u64,
        prefix: Vec<CLogEntry>,
    },
}

impl Clone for CRaftMessage {
    fn clone(&self) -> (res: Self)
    ensures
        res@ == self@,
        res.valid() == self.valid(),
    {
        match self {
            CRaftMessage::RequestVote { term, candidate, last_log_index, last_log_term } => CRaftMessage::RequestVote { term: *term, candidate: *candidate, last_log_index: *last_log_index, last_log_term: *last_log_term },
            CRaftMessage::VoteResponse { term, granted, voter } => CRaftMessage::VoteResponse { term: *term, granted: *granted, voter: *voter },
            CRaftMessage::CommitInfo { term, commit, commit_term } => CRaftMessage::CommitInfo { term: *term, commit: *commit, commit_term: *commit_term },
            CRaftMessage::AppendEntries { term, leader, prev_index, prev_term, entry_term, value, entry_change, has_entry, leader_commit, read_ctx } => CRaftMessage::AppendEntries { term: *term, leader: *leader, prev_index: *prev_index, prev_term: *prev_term, entry_term: *entry_term, value: *value, entry_change: entry_change.clone(), has_entry: *has_entry, leader_commit: *leader_commit, read_ctx: *read_ctx },
            CRaftMessage::AppendResponse { term, success, match_index, follower, read_ctx } => CRaftMessage::AppendResponse { term: *term, success: *success, match_index: *match_index, follower: *follower, read_ctx: *read_ctx },
            CRaftMessage::ReadIndexResp { term, ctx, index, origin } => CRaftMessage::ReadIndexResp { term: *term, ctx: *ctx, index: *index, origin: *origin },
            CRaftMessage::Snapshot { term, index, snap_term, prefix } => CRaftMessage::Snapshot { term: *term, index: *index, snap_term: *snap_term, prefix: crate::common::collections::vecs::clone_vec_view(prefix) },
        }
    }
}

impl CRaftMessage {
    pub open spec fn valid(&self) -> bool {
        match self {
            CRaftMessage::RequestVote { term, candidate, last_log_index, last_log_term } => true,
            CRaftMessage::VoteResponse { term, granted, voter } => true,
            CRaftMessage::CommitInfo { term, commit, commit_term } => true,
            CRaftMessage::AppendEntries { term, leader, prev_index, prev_term, entry_term, value, entry_change, has_entry, leader_commit, read_ctx } => entry_change.valid(),
            CRaftMessage::AppendResponse { term, success, match_index, follower, read_ctx } => true,
            CRaftMessage::ReadIndexResp { term, ctx, index, origin } => true,
            CRaftMessage::Snapshot { term, index, snap_term, prefix } => true,
        }
    }
}

impl View for CRaftMessage {
    type V = LRaftMessage;

    open spec fn view(&self) -> LRaftMessage {
        match self {
            CRaftMessage::RequestVote { term, candidate, last_log_index, last_log_term } => LRaftMessage::RequestVote { term: *term as int, candidate: *candidate as int, last_log_index: *last_log_index as int, last_log_term: *last_log_term as int },
            CRaftMessage::VoteResponse { term, granted, voter } => LRaftMessage::VoteResponse { term: *term as int, granted: *granted, voter: *voter as int },
            CRaftMessage::CommitInfo { term, commit, commit_term } => LRaftMessage::CommitInfo { term: *term as int, commit: *commit as int, commit_term: *commit_term as int },
            CRaftMessage::AppendEntries { term, leader, prev_index, prev_term, entry_term, value, entry_change, has_entry, leader_commit, read_ctx } => LRaftMessage::AppendEntries { term: *term as int, leader: *leader as int, prev_index: *prev_index as int, prev_term: *prev_term as int, entry_term: *entry_term as int, value: *value as int, entry_change: entry_change@, has_entry: *has_entry, leader_commit: *leader_commit as int, read_ctx: *read_ctx as int },
            CRaftMessage::AppendResponse { term, success, match_index, follower, read_ctx } => LRaftMessage::AppendResponse { term: *term as int, success: *success, match_index: *match_index as int, follower: *follower as int, read_ctx: *read_ctx as int },
            CRaftMessage::ReadIndexResp { term, ctx, index, origin } => LRaftMessage::ReadIndexResp { term: *term as int, ctx: *ctx as int, index: *index as int, origin: *origin as int },
            CRaftMessage::Snapshot { term, index, snap_term, prefix } => LRaftMessage::Snapshot { term: *term as int, index: *index as int, snap_term: *snap_term as int, prefix: prefix@.map(|i: int, x: CLogEntry| x@) },
        }
    }
}

} // verus!
