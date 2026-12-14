//! Port of openraft `openraft/src/engine/engine_config.rs` (pinned: third_party/openraft.lock).
//! Seeded verbatim by scripts/port_seed_openraft.py (import re-anchoring and
//! dropping proc-macro attributes only); every further edit is logged in
//! docs/ghost-log/openraft/port-audit.md. Measure against the original with
//! scripts/port_diff_openraft.sh.

use crate::ports::openraft::type_config_impl::C;
use std::time::Duration;

use crate::ports::openraft::shims::rand::RngExt;

use crate::ports::openraft::AsyncRuntime;
use crate::ports::openraft::Config;
use crate::ports::openraft::RaftTypeConfig;
use crate::ports::openraft::engine::time_state;
use crate::ports::openraft::type_config::alias::AsyncRuntimeOf;
use vstd::prelude::*;

verus! {

/// Config for Engine
#[derive(Clone, Debug)]
#[derive(PartialEq, Eq)]
pub struct EngineConfig {
    /// The id of this node.
    pub id: <C as crate::ports::openraft::RaftTypeConfig>::NodeId,

    /// The maximum number of applied logs to keep before purging.
    pub max_in_snapshot_log_to_keep: u64,

    /// The minimal number of applied logs to purge in a batch.
    pub purge_batch_size: u64,

    /// The maximum number of entries per payload allowed to be transmitted during replication
    pub max_payload_entries: u64,

    pub allow_log_reversion: bool,

    /// Inclusive lower bound for a sampled election timeout, in milliseconds.
    pub election_timeout_min: u64,

    /// Exclusive upper bound for a sampled election timeout, in milliseconds.
    pub election_timeout_max: u64,

    pub timer_config: time_state::Config,

    pub enable_leader_restore: bool,

    /// Duration of each alternating heartbeat phase after the Leader lease expires.
    pub quorum_loss_probe_interval: Option<Duration>,
}

impl EngineConfig
{
    /// [contract audit, K8] Log reversion is off in the configuration (`Config::allow_log_reversion` unset or
    /// `false`, the default): the premise under which a conflict never lowers a follower's acknowledged match
    /// (`Updater::update_conflicting`, S row 43). Owed by the host that builds the configuration; required where a
    /// replication result enters (`CoreProtocol::handle_notification`).
    pub open spec fn no_reversion(&self) -> bool {
        !self.allow_log_reversion
    }

    #[verifier::external_body]
    pub(crate) fn new(id: <C as crate::ports::openraft::RaftTypeConfig>::NodeId, config: &Config) -> Self {
        let mut this = Self {
            id,
            max_in_snapshot_log_to_keep: config.max_in_snapshot_log_to_keep,
            purge_batch_size: config.purge_batch_size,
            max_payload_entries: config.max_payload_entries,
            allow_log_reversion: config.get_allow_log_reversion(),
            election_timeout_min: config.election_timeout_min,
            election_timeout_max: config.election_timeout_max,

            timer_config: time_state::Config {
                election_timeout: crate::ports::openraft::shims::verus_glue::duration_zero(), // sampled below
                smaller_log_timeout: Duration::from_millis(config.election_timeout_max * 2),
                leader_lease: Duration::from_millis(config.election_timeout_max),
            },

            enable_leader_restore: config.enable_leader_restore(),
            quorum_loss_probe_interval: config.quorum_loss_probe_interval.map(Duration::from_millis),
        };
        this.resample_election_timeout();
        this
    }

    #[allow(dead_code)]
    pub(crate) fn new_default(id: <C as crate::ports::openraft::RaftTypeConfig>::NodeId) -> Self {
        Self {
            id,
            max_in_snapshot_log_to_keep: 1000,
            purge_batch_size: 256,
            max_payload_entries: 300,
            allow_log_reversion: false,
            election_timeout_min: 150,
            election_timeout_max: 300,
            timer_config: time_state::Config::default(),
            enable_leader_restore: true,
            quorum_loss_probe_interval: None,
        }
    }

    /// Sample the timeout that gates the next election campaign.
    pub(crate) fn resample_election_timeout(&mut self)
        ensures self.id == old(self).id, self.timer_config.leader_lease == old(self).timer_config.leader_lease, self.quorum_loss_probe_interval == old(self).quorum_loss_probe_interval, self.max_in_snapshot_log_to_keep == old(self).max_in_snapshot_log_to_keep, self.purge_batch_size == old(self).purge_batch_size, self.allow_log_reversion == old(self).allow_log_reversion,
    {
        let election_timeout =
            crate::ports::openraft::shims::verus_glue::random_range(self.election_timeout_min, self.election_timeout_max);
        self.timer_config.election_timeout = Duration::from_millis(election_timeout);
    }
}

} // verus!
