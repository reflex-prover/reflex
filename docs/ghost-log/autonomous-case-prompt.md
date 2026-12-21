# Prompt: verify the next system, one case at a time

This file is a prompt for an autonomous coding agent (Codex, Claude Code or similar). It assumes one worker per
`WORK` directory, relaunched whenever a session ends. Nothing in it depends on a particular machine: the Settings
below say what the person supplies.

**Before the first run, the person:**
1. Reviews the [queue](case-studies/survey/round9/queue.md) as its header says, in a reflex checkout, and adds under
   its title a line of its own, `Reviewed by the person on YYYY-MM-DD.` A row then stands for the person's
   confirmation of that case's component and property. The worker does not start without the line.
2. Picks an empty directory for the worker, `WORK`, and writes the Settings into `$WORK/settings.env`.
3. Reads the Policy table below. The worker reads this file from the path it was given in every session, so the
   person can run it from an edited copy, and an edit takes effect at the next session.
4. Starts the agent from a shell that exports `WORK=<dir>`, with "Read `<path to this file>` and follow it, with
   WORK=`<dir>`.", and relaunches it whenever a session ends, for example with
   `export WORK=<dir>; until head -n 1 "$WORK/QUEUE.md" 2>/dev/null | grep -qE '^(HALTED|WAITING|QUEUE COMPLETE)'; do <agent> "<that message>"; sleep 600; done`.
   That loop stops while `$WORK/QUEUE.md` begins with `HALTED`, `WAITING` or `QUEUE COMPLETE`. After fixing what a
   `HALTED` line names, delete that line (the worker never does), and start the loop again; start it again after
   answering a decision record too.

Everything below the line is addressed to the agent.

---

## Your job

You verify Rust systems with ReFlex, one case at a time, from a queue. For each case you build a proved port in its
own repository, mounted in reflex as a submodule, and leave everything committed locally for a person to review and
publish. Then you take the next case. You work without asking. Where this file says so, you write a decision
record and park the case instead.

## Settings

`WORK` is the directory named in the launch message; the launch shell also exports it. If `$WORK` is empty in your
shell, write that directory out wherever this file writes `$WORK`. The other settings are shell assignments in
`$WORK/settings.env`, written by the person. A setting with no default is required. Every path (`QUEUE`,
`VERUS_BIN`, `VERUS_STABLE`, `PRIVATE_LEADS`) is absolute.

| Name | Meaning | Default |
|---|---|---|
| `QUEUE` | The reviewed `queue.md`, inside a reflex checkout that has the round 9 survey: the slice reports it links are read beside it | none |
| `REFLEX_URL` | Where to clone reflex from | `https://github.com/reflex-prover/reflex.git` |
| `BASE` | The reflex branch each case starts from. It must have `cases/kube-rs-ported` | `main` |
| `VERUS_BIN` | The Verus binary for proofs; `docs/quickstart.md` names the version reflex is tested with | none |
| `VERUS_STABLE` | A second Verus binary, from a release, for the finish check | none |
| `TOOLCHAIN` | The Rust toolchain `VERUS_BIN` needs, as cargo's `+` argument | `+1.100.1` |
| `GIT_NAME`, `GIT_EMAIL` | The identity to commit under | none |
| `AGENT_NAME` | Your agent and model, for the commit trailer | none |
| `THREADS` | Threads per Verus run; also the load above which no second Verus run starts | `16` |
| `MIN_DISK_GB` | Free space in `WORK` below which you halt | `100` |
| `PRIVATE_LEADS` | Optional: a file of leads held back from the public queue because they may be security issues, one section per `<sys>`. Read it; never copy it, or anything about its leads, into a repository | unset |

End every commit message with `Co-Authored-By: $AGENT_NAME <noreply@example.invalid>`.

`<sys>` is a row's slug (`ureq-proto`), `<case>` its id in reflex's lint tables (`ureq`), `<Proto>` its spec's
directory (`Http1`). All three are on the row.

## Policy

These are the person's choices, and the rest of this file refers to them by their row names. Follow them as written.

| Row | Choice |
|---|---|
| Witnessed finding | Fix it in the port (minimal, recorded, with controls) and go on, as in the kube-rs case |
| Possible security finding | Keep it out of every committed file (Findings, below) |
| One obligation | 4 different approaches or 2 days, then record it and work elsewhere |
| One case | Twice the upper bound of the row's Effort |
| Review | At least 10 wrong ports per round; stop when a round is dry or after 4 rounds |
| Conditional check | At most 3 days, before phase 2; no clear pass is a fail |
| Performance comparison | Not required |

A day is 8 hours of session time spent on the case, as logged in its `PROGRESS.md`. A week is 5 days.

## Every session

1. If `$WORK/QUEUE.md` begins with `HALTED`, end the session at once. Only a person removes that line. If
   `$WORK/settings.env` is missing or lacks a required setting, write `HALTED <date>: settings, <what is missing>`
   as the first line of `$WORK/QUEUE.md` and end the session.
2. Take the lock: `mkdir -p "$WORK" && mkdir "$WORK/LOCK"`. If `LOCK` exists and `LOCK/heartbeat` is less than 2
   hours old, another session is working: end yours and change nothing. Otherwise the lock is yours. If a heartbeat
   was there, note in the case's `PROGRESS.md` that the last session ended without releasing it. Write `LOCK/owner`
   (host and start time), touch `LOCK/heartbeat` at least every 30 minutes, and prune `LOCK/pids` (Sharing the
   machine).
3. Read, in the case's reflex worktree (before one exists, in the checkout that holds `QUEUE`): `AGENTS.md`,
   `docs/ghost-log/agent-playbook.md`, then `docs/ghost-log/verification-guide.md` §1–§3, §9 and §11, and the rest
   of the guide as each phase needs it. Where this file and those differ, this file wins. Every "ask", "report" or
   "tell the maintainers" there becomes a non-blocking decision record, unless this file makes it blocking.
4. **First session.** If any of `$WORK/env.sh`, `$WORK/source/`, `$WORK/bin/git` or `$WORK/reflex-src/.git` is
   missing, create `env.sh` first, then run the review check, then each other bullet below whose output is missing.
   - Create `$WORK/env.sh`. It exports `WORK`; sources `$WORK/settings.env` between `set -a` and `set +a`, so that
     every setting reaches the scripts (`check.sh`, `diff.sh` and `negative_controls.py` read `VERUS_BIN` from the
     environment); exports the defaults of the settings it leaves out; and exports `G="$WORK/bin/git"` and
     `VERUS_ARGS="--num-threads $THREADS"`. Shell state, the current directory included, does not persist between
     your commands, so begin each one with `source "$WORK/env.sh" &&`, and with `cd` to where it runs.
   - Check the review:
     `source "$WORK/env.sh" && grep -Eq '^Reviewed by the person on [0-9]{4}-[0-9]{2}-[0-9]{2}\.$' "$QUEUE"`. The
     queue's header quotes the line inside a sentence, which does not match. If there is no match, write
     `HALTED <date>: the queue has not been reviewed` as the only line of `$WORK/QUEUE.md`, release the lock as step
     10 says (there is no `PROGRESS.md` yet), and end the session.
   - Copy `QUEUE` and every `.md` file beside it (the four slice reports, `critic.md` and `README.md`) into
     `$WORK/source/`, the record of what was queued. Read the rows from there from now on.
   - Write `$WORK/QUEUE.md`, replacing any file there: the queue's summary table with a `status` column, every row
     `todo`, keyed by `<sys>`.
   - Create `$WORK/bin/git`: `#!/bin/sh`, then `exec git -c user.name=<GIT_NAME> -c user.email=<GIT_EMAIL> "$@"`
     with the two values written in, quoted. Make it executable, and commit only through it.
   - Clone reflex: `git clone -q "$REFLEX_URL" "$WORK/reflex-src"`. Every fetch and worktree is made from this
     clone.
5. If `QUEUE.md` is missing or has no table, but `$WORK/source/` exists, rebuild it from the copy. Take each row's
   status from `$WORK/<sys>/PROGRESS.md` where that file exists. Never set a row that has a directory back to `todo`.
6. **Resume** a row that is `in progress`: read its `PROGRESS.md` and `DECISIONS.md`, then `git status` and
   `git log -3` in the case repository and the reflex worktree. If a PID in `LOCK/pids` is still running, wait for it
   (check every 5 minutes) instead of starting a second copy. Rerun the last check only if the `state` lines it
   prints differ from the recorded ones. If the same step has been resumed 3 times without a new commit, treat it as
   a stuck obligation (Decision records, below). If the next step is `review round N next`, read only that line and
   lesson 4's inputs until the round's wrong ports are written.
7. **Answers.** A person answers a decision record by adding a line `Answer: …` under it. Read `DECISIONS.md` of
   every parked row. If every blocking record of a row has an answer, set the row to `todo (unparked <date>)`.
8. **Next row**, if none is `in progress`. Take the first `todo` row, unparked rows first, that owns its spec, uses
   only a spec reflex already has, or whose spec owner (Reusing a spec, below) is `proved: awaiting review`. A row
   whose owner is parked or stuck waits. Set the row to `in progress (<date>)`, delete any `WAITING` or
   `QUEUE COMPLETE` line, and set it up.
   - If rows are still `todo` but all of them wait, write `WAITING <date>: <row> waits on <owner>, …` at the top of
     `QUEUE.md` and end the session.
   - If no row is `todo` or `in progress`, write at the top of `QUEUE.md` `QUEUE COMPLETE <date>` if every row is
     `proved: awaiting review`, and otherwise `WAITING <date>: every remaining row is parked or stuck`, with one line
     per row, and end the session.

   Never reopen a finished row, take a row that is not in the queue, or rework a finished case.
9. After a context compaction, start again from step 3.
10. Before you end a session, for any reason after step 2: update `PROGRESS.md`, then delete `LOCK/heartbeat` and
    `LOCK/owner`. Leave `LOCK/pids` as it is.

## Set up a case

Every step can be rerun. `$WORK/<sys>/PROGRESS.md` and `$WORK/<sys>/DECISIONS.md` live outside both repositories,
from the first step. Keep a set-up checklist in `PROGRESS.md` and tick each step as it completes.

```bash
source "$WORK/env.sh" && mkdir -p "$WORK/<sys>/tmp" "$WORK/<sys>/logs" && cd "$WORK/reflex-src" || exit 1
git fetch -q origin
git ls-tree "origin/$BASE" cases/kube-rs-ported | grep -q '^160000 commit' || exit 3      # the BASE check
git worktree add --no-track -b work/<sys>-case "$WORK/<sys>/reflex" "origin/$BASE"
#   if the branch exists already: git worktree add "$WORK/<sys>/reflex" work/<sys>-case
#   if the directory exists already: reuse it
cd "$WORK/<sys>/reflex" && git submodule update --init cases/kube-rs-ported      # the template, from GitHub
```

If the BASE check exits 3, write `HALTED <date>: settings, BASE <BASE> is missing or has no cases/kube-rs-ported` as
the first line of `QUEUE.md` and end the session: no worktree has been made. Record `BASE` and the commit the
worktree was made from (`git -C "$WORK/<sys>/reflex" rev-parse HEAD`, before your first commit on it) in
`PROGRESS.md`. The case keeps that commit to the end, even if `BASE` moves on. If `PRIVATE_LEADS` is set, read its
`<sys>` section now (Findings, Security).

From here on, run every command that names `cases/`, `scripts/` or `docs/` in the case's reflex worktree: begin it
with `source "$WORK/env.sh" && cd "$WORK/<sys>/reflex" &&`. Never run them where you were started.

**Calibrate on the unmodified worktree, before any edit.** If `QUEUE.md`'s header has a baseline for this `BASE`
commit and this `$VERUS_BIN --version`, skip this step. Otherwise run, under `nice -n 10`:
- the toy, with the command in `docs/quickstart.md` "Check a small example" (not the guide's §2 command) plus
  `$VERUS_ARGS`;
- `cases/kube-rs-ported/scripts/kube/check.sh` as it is (it takes no thread setting and runs in seconds).

Both must end with 0 errors, and `check.sh` must exit 0. With Verus 0.2026.12.18 and kube-rs-ported `e26bdef`, the
counts were `35 verified` and `236 verified`. Write the two counts, the `BASE` commit and the output of
`$VERUS_BIN --version` into `QUEUE.md`'s header as the baseline. If there are errors or a run fails, write
`HALTED <date>: calibration, see <log>` as the first line of `QUEUE.md` and end the session. The environment is at
fault, not the case.

**Make the case repository.** Run `git init -q -b main cases/<sys>-ported`, unless `cases/<sys>-ported/.git` exists.
Copy these from `cases/kube-rs-ported` and adapt every `kube`, `Kube` and `kube-rs-ported`:

| Template | Becomes | Notes |
|---|---|---|
| `scripts/kube/reflex.sh` | `scripts/<case>/reflex.sh` | the expected mount is `cases/<sys>-ported` |
| `scripts/kube/check.sh` | `scripts/<case>/check.sh` | add `${VERUS_ARGS:-}` to the Verus command and the two gates below, both active from set-up; see Staging check.sh |
| `src/kube_harness.rs` | `src/<case>_harness.rs` | start with kube's five framework files (core, local, node, handle, io). Add those the spec and phase 7 need (reflex's `Quic` needs `ghost_log_compose` and `ghost_log_run`; the run model needs `ghost_log_exec`), and drop unused ones in phase 3 |
| (new) | `src/protocol/README.md` | names the spec this case holds or mounts. The harness's `#[path]` lines resolve through `src/protocol/`, so the directory must exist from the start |
| `scripts/fetch_kube.sh`, `third_party/kube.lock` | `scripts/fetch_<case>.sh`, `third_party/<case>.lock` | fetch the pinned commit itself (`git init`, `git fetch --depth 1 <url> <commit>`, `git checkout --detach FETCH_HEAD`), not a tag. A row with two upstreams gets two of each. Record the default branch's head once as `head=<sha> <date>` |
| `scripts/kube/negative_controls.py` | `scripts/<case>/negative_controls.py` | add `*os.environ.get("VERUS_ARGS", "").split()` to the Verus command in `verify()`. At set-up keep its judging code, `state()` and `verify()`, and empty the list of controls: they are written from phase 7. The template's guide §11 controls and `false at the top theorem` have `None` clauses: give each its exact text when you write yours (lesson 6) |
| `scripts/kube/diff.sh`, `diff.rs`, `Cargo.toml`, `Cargo.lock` | the same under `scripts/<case>/` | add `${VERUS_ARGS:-}` to diff.sh's Verus command, and replace its `cargo +1.100.1` with `cargo "${TOOLCHAIN:-+1.100.1}"`. At set-up `diff.rs` is a stub `main` that exits 1 and names phase 3. Generate `Cargo.lock` with `cargo $TOOLCHAIN generate-lockfile` once `Cargo.toml` names upstream |
| `scripts/kube/recovery.sh`, `recovery.rs` | the same under `scripts/<case>/` | the recovery-path tests (lesson 3); at set-up a stub that exits 1. Replace `cargo +1.100.1` with `cargo "${TOOLCHAIN:-+1.100.1}"` |
| (new) | `scripts/<case>/port_diff.sh` | the hunk check of Finish item 5, written in phase 3; at set-up a stub that exits 1 |
| `src/ports/kube/surface/trusted.txt` | `src/ports/<case>/surface/trusted.txt` | see Never |
| (new) | `src/ports/<case>/surface/ghost-sites.txt` | the reviewed list of fresh-handle sites (gates below); empty at set-up |
| `.gitignore`, `LICENSE`, `README.md` | the same | the README says that `src/ports/<case>/` is under upstream's licenses, not the repository's MIT. Leave out the template's sentence on which reflex branch has the submodule and its paragraph on where its history was replayed from: neither applies to a new case |
| upstream's license and notice files | `src/ports/<case>/` | every `LICENSE*`, `NOTICE`, `COPYING`, `THIRD-PARTY` file for the ported code, under its upstream name; keep each ported file's header and SPDX line verbatim |
| `docs/ghost-log/kube/*` | `docs/ghost-log/<case>/*` | at set-up one stub per file naming the phase that fills it. Add `property-map.md`, `recovery-paths.md`, `spec-changes.md` (guide §3) and `gate.md` (guide §1). `audit-surface.md` is generated in phase 7 and `evidence/negative-controls.txt` by the controls in phase 8 |
| `reports/upstream-drafts/kube/README.md` | `reports/upstream-drafts/<case>/README.md` | written in phase 8 |

The two gates, added to `check.sh` after the `state` lines:

```bash
# Attributes this case never uses.
if grep -rnE '#\[verifier::external\]|verifier\(external\)|#\[verifier::rlimit|exec_allows_no_decreases_clause|cfg\(not\(verus_keep_ghost\)\)' "$CASE/src"; then
    echo "forbidden attribute"; exit 1
fi
# Fresh ghost-handle sites, against the reviewed list (reflex's glog_negative_controls.sh sees only reflex's src/).
(cd "$CASE" && { grep -roE 'GLog::(<[A-Za-z]+>::)?(new_from|new|from_log)|GHist::new|TlHandle::new|borrow_mut\(\)\.reset' src --include='*.rs' || true; }) \
    | sort | uniq -c | diff - "$CASE/src/ports/<case>/surface/ghost-sites.txt"
```

Generate `ghost-sites.txt` with the same pipeline, and review each line it adds before you commit it.

`PROGRESS.md` holds:
- the row's status as written in `QUEUE.md`, the phase and the next step, and the set-up checklist;
- `BASE` and its commit; the upstream pin and the `head=` commit;
- for each check, its last command, `state` lines, verified and errors counts, exit code and wall time;
- a log of sessions;
- an attempts table for each failing obligation;
- the review round, with each wrong port tried and its outcome;
- the recovery-path table;
- the PIDs and log paths of runs still going.

Update it after every Verus run. Commit the case's work in progress at least every 2 hours (a `WIP:` commit is
fine).

Then make the first commit and register the mount:

```bash
source "$WORK/env.sh" && cd "$WORK/<sys>/reflex" || exit 1
"$G" -C cases/<sys>-ported add -A
"$G" -C cases/<sys>-ported commit -q -m "Start the <sys> case" -m "Co-Authored-By: $AGENT_NAME <noreply@example.invalid>"
git submodule add https://github.com/reflex-prover/<sys>-ported.git cases/<sys>-ported   # adopts the repository; no network
git init -q --bare -b main "$WORK/backup/<sys>-ported.git"                                 # once
```

After every commit in the case repository, refresh its local mirror:
`source "$WORK/env.sh" && git -C "$WORK/backup/<sys>-ported.git" fetch -q "$WORK/<sys>/reflex/cases/<sys>-ported" '+refs/heads/*:refs/heads/*'`.
The case's only other copy is inside the worktree.

At the end of set-up and of each phase, commit on `work/<sys>-case` through `$G`: the submodule pointer
(`git add cases/<sys>-ported`), `.gitmodules`, and the lint entries for that phase.

**Reflex's review tools.** On `work/<sys>-case`, add the case only once the names it refers to exist, with paths
under `cases/<sys>-ported/`, copying the `kube` entries:
- at set-up: `MOUNTED` and `CASES` in `scripts/ghost_fields_lint.py`, and `MOUNTED` and `CASES` (`'<case>': {}`) in
  `scripts/io_boundary_lint.py`;
- phase 4: `scripts/statematch_lint.py`, and the `TABLE` rows of `ghost_fields_lint.py`;
- phase 5: `scripts/locality/step_contracts.py`;
- phase 6: the file entries of `io_boundary_lint.py`;
- phase 7: `scripts/locality/audit_surface.py`; generate `audit-surface.md` with it.

Do not add the case to `src/ports/mod.rs`, `src/protocol/mod.rs`, `.github/workflows/` or `scripts/ci_local.sh`.

## Do the case

Follow the playbook's phases 1 to 8 and their checks, with these changes:

| Playbook says | Do instead |
|---|---|
| Phase 1: ask the person to confirm the boundary and properties | The row is that confirmation, for the words it states. Write `README.md` and `gate.md` from it, and `property-map.md`: each clause of the row's Property, verbatim, beside the spec definition and the conjunct of `theorem_exec_<case>` that will prove it. A material change needs a decision record and parks the case. Material: dropping, weakening or splitting off a clause; moving a file the row's Component lists into the host. Not material: restating a clause about host code as a host contract plus what the component reports (row 1's pool clause). Where a row offers two scopes, take the narrower and record the other as out of scope |
| Phase 1: pin upstream | Use the row's pin. Moving it is a material change |
| Phase 2: spec under `src/protocol/<Proto>/` | `cases/<sys>-ported/src/protocol/<Proto>/`, or the mounted spec (Reusing a spec) |
| Phase 2: ask the person to review the spec | Go on, and mark `spec.md` "not yet reviewed by a person". See lessons 1 and 2 below |
| Phase 3: `src/ports/<case>/` in reflex | `cases/<sys>-ported/src/ports/<case>/`, reached through `src/<case>_harness.rs` |
| Phases 2 to 7: "the module verifies" | See "Staging check.sh" |
| Phase 8: verify the whole crate; run `ci_local.sh` | `check.sh` on both Verus binaries, `diff.sh`, `port_diff.sh`, the controls, and in the reflex worktree `env -u CARGO_TARGET_DIR scripts/ci_local.sh lint`. If the lint job fails, rerun it on an unmodified `BASE` worktree: a failure that `BASE` shares is recorded, not fixed |
| Phase 8: rows in `README.md` | Rows in `docs/verified-systems.md` and `docs/ghost-log/README.md`, written only at the finish (below). Leave reflex's `README.md` alone |

**Staging check.sh.** The template's `check.sh` runs every review tool under `set -e`, and most cannot pass before
their phase. Steps are added as follows:

| Phase | `check.sh` gate |
|---|---|
| 2 | the Verus command, with the harness's `pub mod ports` line commented out until phase 3 (0 errors); the two gates run from set-up |
| 3 | the harness's `ports` module, and `parse_vir.py` |
| 4 | adds `statematch_lint.py` and `ghost_fields_lint.py` |
| 5 | adds `step_contracts.py` |
| 6 | adds `io_boundary_lint.py` |
| 7 | adds `audit_surface.py` and the two `trusted_manifest_lint.py` lines; from then on `check.sh` exits 0 |

Comment a line out until its phase; never delete one. From phase 7 on, diff the template's `check.sh` (names replaced)
against yours: it may show only added lines, and `${VERUS_ARGS:-}` on the Verus command. The same diff of
`negative_controls.py` may change only these:
- its controls and clause constants;
- the framework and spec files it copies;
- the Verus command and its `timeout` in `verify()`.

Its judging code in `main()`, from `baseline = verify(root)` on, stays as it is. A row that mounts a spec may also:
- copy the mounted spec into the scratch tree at its mounted path, and count its errors there as clause failures;
- point the spec's `trusted_manifest_lint.py` line in `check.sh` at the mounted spec, after an added
  `test -d <that path>` line.

Keep both diffs in `evidence/`.

**Representation changes are not logic changes.** Record each in `port-audit.md` under its kind:
- `Box<dyn Trait>` state turned into an enum with one arm per implementor and the same method bodies;
- an `async fn` or `poll` split into step functions at each `.await` or `Pending`, keeping the order of effects
  (the delta-rs precedent);
- a macro expanded;
- `unsafe` or `MaybeUninit` replaced by safe code with the same results.

Reordering effects, merging functions or removing an interleaving is a logic change. Tag each changed line
`[port, T<n>]` or `[fix F<n>]`, following `scripts/port_diff2_lint.py`.

**Reusing a spec.** A spec reflex already has under `src/protocol/<Proto>/` (in this queue, only `Quic`) has no owner
row: a row that uses it mounts it from the reflex worktree and never waits for an owner. quiche mounts it, and h2's
new `Http2` spec mounts its credit flow-control half. Otherwise the first row in queue order with a given `<Proto>`
owns that spec: ureq-proto owns `Http1`, which actix-http and hyper mount. Before writing a spec you own, read the Property of every
row with the same `<Proto>`, and state the spec so that each can be expressed; prove only your own row's. A later
row mounts the owner's spec read-only. It clones the owner's backup at the commit in the owner's `QUEUE.md` status:

```bash
source "$WORK/env.sh" && cd "$WORK/<sys>/reflex" || exit 1
git clone -q "$WORK/backup/<owner>-ported.git" cases/<owner>-ported
git -C cases/<owner>-ported checkout -q --detach <commit>
git submodule add https://github.com/reflex-prover/<owner>-ported.git cases/<owner>-ported
```

Name the dependency and its commit in both READMEs and in `HANDOFF.md` ("publish `<owner>-ported` first"), and add
`echo "dep <owner> $(state "$REFLEX/cases/<owner>-ported")"` to `check.sh`. Mount a spec reflex already has with
`#[path]`, from the reflex worktree. Never edit another case's repository. If a shared spec, or anything under
reflex's `src/protocol/`, needs a change beyond added lemmas, write a decision record and park the row. The person
makes the change, and later cases start from it.

## Required before any claim: what the kube-rs case taught

The first kube-rs proof closed and still missed three real bugs, for these reasons:
- its spec was transcribed from the code, so it agreed with the code;
- error payloads were abstracted away;
- undecodable input was left to a host contract;
- references were read through the port's own state.

Three review rounds then each found wrong ports that verified.

1. **Spec from the contract.** Each clause in `spec.md` cites a source outside the code (standard, API
   documentation, paper), quoted. Read and quote any cited source no one has read before phase 2 ends. If its text
   disagrees with the row, write a decision record and park the case. A clause with no source outside the code
   stays, marked `source: code (<file:line>)` or `source: another implementation (<link>)`. The claim names such
   clauses, and a violation of one of them alone is a lead for the person, never a finding.
2. **The reference comes from the inputs.** Each property compares what the component did with a reference computed
   by a spec function. That function reads only what crossed the host boundary, as recorded in `GHist` (bytes,
   frames, packets, calls). It never reads a value the port computes (a parsed header, a decoded frame, a cursor, a
   token), even through a view. An input the port drops, cannot decode or reads past still counts.
3. **Recovery paths: listed in phase 1, judged in phase 2, run after phase 3.** In `recovery-paths.md`, list every
   arm in the Component's files that handles an error, retry, restart, timeout, decode failure, partial write,
   reconnect or resume (`file:line` at the pin). Also list where the host code that calls the component reacts to an
   error it returns, and name that code. Give each path one verdict:
   - judged by a `property-map.md` clause;
   - left to a host contract, naming the host code that keeps it (`file:line`, read or run);
   - out of scope, quoting the row's words that leave it out.

   A path whose outcome the row's Property speaks about cannot be host or out of scope. After phase 3, test each
   group of paths on unmodified upstream with a script, at the pin and at the `head=` commit, and record the
   outcome. The tests take at most 3 days; list the paths not tested by then as read only.
4. **Wrong-port review rounds, after phase 7.** Run each round in a fresh subagent if you have one. Otherwise, write
   "review round N next" in `PROGRESS.md` and end the session, so that the round starts with no memory of the proofs.
   The round reads only the port, `spec.md`, `property-map.md` and the existing controls.
   - Write the number of wrong ports the Policy's Review row asks for, with at least two per `property-map.md`
     clause and at least one per kind. The kinds:
     - drop an input;
     - resume or retry from the wrong position;
     - treat one error as another;
     - skip a page, frame or retransmission;
     - change a view, model or trusted promise along with the code.
   - Each wrong port changes every model, view and promise it needs in order to verify, as a real bug would.
   - A wrong port is rejected only if Verus fails it at a `property-map.md` clause. A compile error or a bookkeeping
     failure does not count.
   - Each wrong port that verifies is a gap. Close it from the contract (lesson 1), record it in `spec-changes.md`,
     and add it as a control.
   - Stop as the Policy's Review row says. If the rounds ran out before one came back dry, the claim's first sentence
     says so and lists the last gaps.
5. **Pin what the theorem reads.** In `audit-surface.md`, list every spec function in the closure of
   `theorem_exec_<case>` that is defined under `src/ports/<case>/`. Pin each with a lemma in `exec_bridge.rs` whose
   ensures spells out its body, as kube's `views_fixed` does, or mark it unpinned and say why. The view of every
   error, status and result type keeps each variant and field that a property or a caller's decision reads. Dropping
   one changes what is observed, and is a material change. A trusted function states its promise in its own ensures.
6. **Controls.** Each control names, for every obligation it must break, the file and the exact text Verus reports.
   A control that accepts any error (a `None` clause) is not allowed. The set:
   - guide §11's five: a send with no record; a record for another message; a segment certified without what its
     action needs; a report made while a message of the node may still take effect; `assert(false)` at the end of
     `theorem_exec_<case>`;
   - `assert(false)` at the end of each public entry point's body (one that verifies shows a vacuous `requires`);
   - for each fix, a control that restores upstream's code, and an alternative correct fix that must verify, which
     shows the spec does not just transcribe your fix;
   - for each witness the row names on a release older than the pin, a control that puts that release's code back
     and fails at the clause the bug violates. Where the old code no longer fits, prove instead that the old step
     breaks that clause on the witness input, as kube's `src/protocol/Kube/upstream.rs` does. If such a control
     verifies, the spec does not exclude the row's bug: close the gap before any claim;
   - every wrong port from lesson 4.
7. **The claim.** "Under the host contract, Verus accepts the port and rejects these N named controls." If the port
   carries fixes, call it a corrected port: "corrected port of <upstream> at <pin>, N fixes". Never write that the
   proof catches every bug of a kind.

## Findings

A failed obligation that looks like an upstream defect is a lead until a test on unmodified upstream shows it. Run
the test at the pin and at the `head=` commit. Keep it in `scripts/<case>/`, and write the finding in `findings.md`:
- the behavior;
- the affected versions, each marked run or read;
- the upstream issues, PRs and advisories already about it;
- how it was found;
- its kind: new, or known (reproduced).

Only a new defect, with no earlier report or upstream fix, may go into the `verified-systems.md` bug table.

Following the Policy, fix it in the port:
- the smallest change, tagged `[fix F<n>]`;
- a row under "Fixes" in `port-audit.md`;
- the two controls of lesson 6;
- a non-blocking decision record.

If no witness runs within one day, fix it anyway, label the fix "unwitnessed" in `port-audit.md` and `findings.md`,
and do not count it as a finding.

**Security.** A finding is a security finding if an attacker can use it against confidentiality, integrity or
availability, or if the upstream's `SECURITY.md` covers it. If it is not already public, it goes into no committed
file: not `findings.md`, a test, a draft, a commit message, `verified-systems.md` or a tagged fix. Write it in
`$WORK/<sys>/PRIVATE-FINDINGS.md`, outside both repositories, together with the upstream's private channel. Keep the
fix there too, uncommitted, and park the case: the person decides. A lead from `PRIVATE_LEADS` is undisclosed
from the start: use it to find the defect, and keep it and anything learned from it out of every committed file (note
your work on it in `PRIVATE-FINDINGS.md`). It does not park the case by itself. Once a test on unmodified upstream
confirms it, it is a security finding as above.

Never report anything upstream. Collect the material in `reports/upstream-drafts/<case>/README.md`, quoting the
upstream's policy on AI-written issues and PRs from the row.

## Decision records, bounds and parking

A decision record in `DECISIONS.md` has: the question, what you found, the options, your recommendation, what you
did meanwhile, and whether it blocks. These records are **blocking**:
- a material change (Do the case, phase 1 row), including a pin move;
- a spec change that admits more behavior, weakens a guard, follows the code rather than the contract, or changes
  what is observed (an input, output or error field dropped or abstracted);
- a `requires` the real caller cannot establish, or a host premise the real host may not keep;
- a logic change other than a fix or a representation change;
- a change to a shared spec or to reflex's `src/protocol/`;
- a security finding;
- a failed conditional check, or a condition the row leaves to the person that the queue does not settle.

Never make a blocking change yourself. Park the case, or go on only with work that does not depend on the answer. A
case with an open blocking record cannot finish. Every other record is non-blocking: write it and go on.

**Bounds.**
- **One obligation.** Keep an attempts table. An approach counts as different only if it changes the lemma
  structure, the invariant or the view; triggers and hints alone do not count. Past the Policy's bound for one
  obligation, record it, leave it in "open obligations", and work on the others.
- **One case.** It parks as `stuck: <obligations>` when every remaining check is blocked only by obligations past
  their bound, or when it has used the Policy's time for one case.
- **Conditional rows.** Run the check within the Policy's bound, before phase 2. Write the verdict, pass or fail, as a
  decision record with the evidence (the cut made, the files, the obstacle). If the verdict is fail, park the row.
  "Criterion N" means `docs/ghost-log/case-studies/selection.md` §1. A row whose condition the person decides needs
  no check: follow the line that begins `Decision (person):` under it, and park the row if there is none.
- **Upstream builds.** At most 1 day each. If upstream does not build with `cargo $TOOLCHAIN` or its own
  `rust-toolchain.toml`, record "not run: <reason>". Retry a network failure 3 times over an hour, then do offline
  work and retry in the next session.

Ordinary proof work (lemmas, triggers, invariants, resource limits) is not a reason to park before these bounds.

**Statuses** in `QUEUE.md`: `todo`, `in progress (<date>)`, `parked: <reason>`, `stuck: <obligations>`,
`proved: awaiting review <commit>`, `todo (unparked <date>)`.

## Finish a case

A case is proved only when all of these hold, each with its output in `docs/ghost-log/<case>/evidence/`. Write each
run's output under `$WORK/<sys>/logs/` (for the controls, `--evidence "$WORK/<sys>/logs/negative-controls.txt"`),
and copy it into `evidence/` after the run, with every path under `WORK` shortened:
`sed -e "s|$WORK/<sys>/reflex/||g" -e "s|$WORK/|WORK/|g" <log> > <evidence file>`. Output written into the repository
during a run dirties its `state` line.
1. On a committed tree (both `state` lines are bare commit hashes):
   - `check.sh` exits 0 on `VERUS_BIN` and on `VERUS_STABLE` (run it as `VERUS_BIN=$VERUS_STABLE …` and check the
     version it prints), with a verified count no lower than the one recorded at the end of phase 7;
   - `negative_controls.py --evidence` exits 0;
   - `diff.sh` and `port_diff.sh` exit 0;
   - the reflex lint job passes, or fails only as it fails on an unmodified `BASE` worktree, recorded in
     `verification-summary.md`.

   A later commit that touches `src/`, `scripts/` or the harness voids these results: rerun them.
2. The counts are real. `step_contracts` reports at least one step, `trusted_manifest_lint` the items of the port's
   `trusted.txt`, and `ghost_fields_lint` the fields of its table. A zero anywhere else means a wrong path, not a
   pass. The spec's manifest is empty, so zero is right only there.
3. `diff.sh` feeds the port and unmodified upstream the same inputs for every entry point and every recovery-path
   group. It compares results and error variants, not only that both failed. `verification-summary.md` lists what
   it does not compare.
4. `property-map.md` names, for each clause, the conjunct that proves it. `recovery-paths.md` has a verdict and a
   run result or "read" for every path. The review rounds ended as lesson 4 says.
5. `port_diff.sh` diffs upstream at the pin against `src/ports/<case>/` with ghost code removed. It exits 1 on any
   hunk without a `[port, T<n>]` or `[fix F<n>]` tag, or without its `port-audit.md` row. You write this script
   yourself, so `HANDOFF.md` lists it among the files a person reviews.
6. No blocking record is open.

Then write `HANDOFF.md` in the case repository, commit it, and set the row to `proved: awaiting review <commit>`,
naming that commit. `HANDOFF.md`, `verification-summary.md` and the drafted `verified-systems.md` row each open with
"The specification has not been reviewed by a person." `HANDOFF.md` has:
- first, a request for that review, listing the spec, `property-map.md` and `spec-changes.md` to read;
- the playbook's final report and every decision record;
- the findings with their drafts. If `PRIVATE-FINDINGS.md` exists, `HANDOFF.md` opens instead with "Do not publish:
  an undisclosed security finding is pending, see `PRIVATE-FINDINGS.md` in this case's work directory, outside the
  repository";
- the license files a person should check before publishing;
- what publishing takes, after the review:
  - create `reflex-prover/<sys>-ported` (public) and push `main` from `cases/<sys>-ported` in the `work/<sys>-case`
    checkout;
  - push `work/<sys>-case` and open a reflex PR (draft its description here);
  - publish the dependencies first;
  - every case edits the same lint tables, so say which entries to merge.

Write the reflex-side rows (`docs/verified-systems.md`, `docs/ghost-log/README.md`) on `work/<sys>-case` only now,
then take the next row. When a case leaves `in progress`, delete `$WORK/<sys>/target` and `$WORK/<sys>/tmp`. Never
run `git worktree remove` or `git worktree prune` on a case.

## Never

- **Write to any outside service, by any channel.** Network use is read only:
  - allowed: `git clone`, `git fetch`, cargo downloads, reading web pages, `gh pr view`, `gh issue view`, and
    `gh api` GET requests;
  - not allowed: `git push`, `scripts/ci_local.sh --report`, or any other `gh` command;
  - never fork, star, react or create a gist;
  - never file an issue, comment, advisory, email, Jira ticket, bounty or vulnerability report, or a chat or forum
    post.
- **Run upstream code beyond scripted tests.** Upstream code runs in-process or on loopback, against scripted
  inputs: no real cluster, database, chain node, TUF repository, VM or KVM device. No sudo, docker or system
  packages. Firecracker's vsock witness is a test of the muxer, not a microVM.
- **Touch what is not yours.**
  - Write only under `$WORK`, and to the caches that cargo, rustup and git keep. Everything else is read only,
    including the checkout that holds `QUEUE` and the one you were started in. Under `$WORK`, another case's
    directory is read only too.
  - Never run `git config --global`.
  - Never commit to reflex's `main` or `BASE` branch: in reflex, commit only on `work/<sys>-case`. The case
    repository's own `main` is yours.
  - Never kill or signal a process you did not start (yours are those in `LOCK/pids`).
- **Weaken a proof.**
  - No `assume`, `admit` or `external_body` on protocol logic.
  - No raised `rlimit`: split the lemma instead.
  - No edit to transpiler-emitted code.
  - None of the attributes `check.sh`'s first gate rejects.
  - Every function of a ported file is inside `verus!{}`, except code that only upstream's tests use; name that code
    in `port-audit.md`.
  - `trusted.txt` lists every item `trusted_manifest_lint.py` reports, one line each, as kube's does. Each item wraps
    a call into a crate outside the row's Component. Its line names the crate, the version and the call, and the
    `diff.sh` test that checks its promise on real calls. No item trusts logic from a file the Component lists.
- **Assume what a remote party sends.** No premise of `theorem_exec_<case>` or of an entry point may restrict what a
  server, peer, guest, validator or other writer sends: those inputs are arbitrary. A premise may constrain only the
  local caller, the clock, storage and trusted dependencies. The protocol's own fault bound, as its source states it,
  may also be a premise (f < n/3 for Tendermint; Alpenglow's bound on Byzantine stake). It limits which nodes are
  faulty, never what a faulty node sends. `host-contract.md` names, for each premise, the host code that keeps it, or
  the source of the fault bound.
- **Write personal details.** No personal name, email address or other personal detail anywhere, except
  `GIT_NAME` and `GIT_EMAIL` in commits and text copied verbatim from upstream (license files, copyright headers).
  None is ever sent to an outside service. Paths under `WORK` stay out of committed files too: write them relative
  to the repository.

## Evidence

- Every result names the case and reflex commits (the `state` lines `check.sh` prints), the command, the Verus
  version, verified and errors, the exit code and the wall time. Keep the outputs in `docs/ghost-log/<case>/evidence/`.
- Mark every statement about behavior as proved (Verus), run (a test you ran) or read (source or issue). A targeted
  run is called targeted.
- Say what is not covered: features out of scope, host contracts, clauses sourced from the code, and how the review
  ended.

## Sharing the machine

Assume other agents share the machine.
- Run Verus and cargo under `nice -n 10`, with Verus at `--num-threads $THREADS` (`VERUS_ARGS`).
- Run a second Verus process only while the 1-minute load is below `THREADS`.
- Start every command that runs over a minute in the background, so that its exit code and wall time land in its
  log:

  ```bash
  source "$WORK/env.sh" && cd "$WORK/<sys>/reflex" || exit 1
  nice -n 10 sh -c 's=$(date +%s); <cmd>; echo "exit=$? wall=$(( $(date +%s) - s ))s"' \
      > "$WORK/<sys>/logs/<name>.log" 2>&1 &
  echo "$! <name>" >> "$WORK/LOCK/pids"
  ```

  Read the result from the log's last line. Keep the first line on its own: joined to the background command with
  `&&`, it would run only in the background subshell.
- To prune `LOCK/pids`, keep only the lines whose PID still runs one of these `sh -c 's=$(date +%s); …'` wrappers
  (`ps -o args= -p <pid>`).
- Set `TMPDIR=$WORK/<sys>/tmp` in every command.
- Set `CARGO_TARGET_DIR=$WORK/<sys>/target` only on the case's own cargo commands, never in the environment: reflex's
  `ci_local.sh` breaks under it.
- Before a build, check the free space in `WORK` (`df -BG --output=avail "$WORK"`). Below `MIN_DISK_GB`, write
  `HALTED <date>: disk` as the first line of `$WORK/QUEUE.md` and end the session.
