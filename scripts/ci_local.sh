#!/usr/bin/env bash
# Run the CI workflow (.github/workflows/ci.yml) on this machine: the same jobs, the
# same commands, in parallel, with one log per job under ci-local/<timestamp>/.
#
# Usage:
#   scripts/ci_local.sh                 # all jobs
#   scripts/ci_local.sh verify lint     # a subset: format test lint verify rolling drift
#   scripts/ci_local.sh --report        # also post each job's result as a commit status of HEAD
#                                       # (context "ci-local/<job>"), so the PR shows the checks;
#                                       # refuses when the working tree is dirty
#
# Environment (defaults suit the zoo cluster; override elsewhere):
#   VERUS_PINNED    launcher of the pinned release (CI: VERUS_VERSION in ci.yml)
#   VERUS_ROLLING   launcher of the rolling release to check against (CI resolves the
#                   newest prerelease; the script warns when the local one is older)
#   RUST_TOOLCHAIN  bin directory of the Rust toolchain used by cargo/clippy/rustfmt
#   RUST_TOOLCHAIN_ROLLING  bin directory of the rolling release's toolchain (cargo and rustc), for its native build
set -uo pipefail
repo=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)
cd "$repo"

VERUS_PINNED=${VERUS_PINNED:-$HOME/.local/verus-shim/verus}
VERUS_ROLLING=${VERUS_ROLLING:-$(ls -1 "$HOME"/.local/verus-shim/verus-[0-9]* 2>/dev/null | sort | tail -1)}
RUST_TOOLCHAIN=${RUST_TOOLCHAIN:-/tmp/verus-test/rustup/toolchains/1.97.1-x86_64-unknown-linux-gnu/bin}
export PATH="$RUST_TOOLCHAIN:$HOME/.local/bin:$PATH"
export CARGO_TERM_COLOR=never

VERUS_VERSION=$(sed -n 's/^ *VERUS_VERSION: "\(.*\)"/\1/p' .github/workflows/ci.yml | head -1)
out="$repo/ci-local/$(date +%Y%m%d-%H%M%S)"
mkdir -p "$out"
report=0; jobs_wanted=()
for a in "$@"; do case "$a" in --report) report=1;; *) jobs_wanted+=("$a");; esac; done
[ ${#jobs_wanted[@]} -eq 0 ] && jobs_wanted=(format test lint verify rolling drift)
sha=$(git rev-parse HEAD)
# CI_REPO_SLUG names the GitHub repository the statuses go to (default: the origin remote's)
repo_slug=${CI_REPO_SLUG:-$(git remote get-url origin | sed -E 's#.*github.com[:/]##; s#\.git$##')}
if [ $report -eq 1 ] && [ -n "$(git status --porcelain)" ]; then
    echo "--report refused: the working tree is dirty, so the result would not describe $sha" >&2
    exit 2
fi
post_status() {   # job state description
    [ $report -eq 1 ] || return 0
    gh api "repos/$repo_slug/statuses/$sha" -f state="$2" -f context="ci-local/$1" \
        -f description="$3" >/dev/null 2>&1 || echo "WARNING: could not post status ci-local/$1" >&2
}

want() { local j; for j in "${jobs_wanted[@]}"; do [ "$j" = "$1" ] && return 0; done; return 1; }

# --- the six jobs, verbatim from ci.yml -------------------------------------------------
job_format() {
    (cd transpiler && cargo fmt --check)
}

job_test() {
    (cd transpiler && DPOR_based_model_tla_rs_checker/scripts/regenerate_corpus.sh) &&
    (cd transpiler && ../scripts/check_readme_quickstart.sh) &&
    (cd transpiler && cargo test --all-features)
}

job_lint() {
    python3 scripts/port_diff2_lint.py &&
    python3 scripts/ghost_fields_lint.py &&
    python3 scripts/io_boundary_lint.py &&
    python3 scripts/raftrs_node_gen.py --check &&
    python3 scripts/raftrs_surface_lint.py &&
    python3 scripts/raftrs_channel_lint.py &&
    python3 scripts/openraft_channel_lint.py &&
    python3 scripts/trusted_manifest_lint.py &&
    python3 scripts/trusted_manifest_lint.py --port src/ports/kad --manifest src/ports/kad/surface/trusted.txt &&
    python3 scripts/trusted_manifest_lint.py --port cases/kube-rs-ported/src/ports/kube --manifest cases/kube-rs-ported/src/ports/kube/surface/trusted.txt &&
    python3 scripts/trusted_manifest_lint.py --port cases/kube-rs-ported/src/protocol/Kube --manifest /dev/null &&
    python3 scripts/trusted_manifest_lint.py --port src/ports/pqsee --manifest src/ports/pqsee/surface/trusted.txt &&
    python3 scripts/trusted_manifest_lint.py --port src/ports/timely --manifest src/ports/timely/surface/trusted.txt &&
    python3 scripts/trusted_manifest_lint.py --port src/ports/tikv --manifest src/ports/tikv/surface/trusted.txt &&
    python3 scripts/ghost_log_gen.py src/protocol/Raft/ghost_log_schema.json --check &&
    python3 scripts/gate_gen.py src/ports/raftrs/surface/gate_schema.json --check &&
    python3 scripts/views_gen.py src/ports/raftrs/surface/view_schema.json --check &&
    python3 scripts/views_gen.py src/ports/kad/surface/view_schema.json --check &&
    python3 scripts/kad_scope_table.py --check &&
    python3 scripts/gate_gen.py src/ports/timely/surface/gate_schema.json --check &&
    (cd transpiler && cargo clippy --all-targets --all-features -- -D warnings)
}

job_verify() {
    # "Verus Verification": the pinned release, the trigger inventory and its guards, the quickstart
    local log="$out/verus-verify.log"
    scons --verus-path="$VERUS_PINNED" --verus-extra-args="--time-expanded" 2>&1 | tee "$log" || return 1
    # "Exercise native Lion runtime" (from tla-rs, reflex merge 2026-12-12)
    VERUS_PATH="$VERUS_PINNED" scripts/build_lion_runtime.sh --reuse-protocol --test &&
    DURATION=2 WARMUP_SECONDS=1 scripts/integration_test_cluster.sh || return 1
    python3 scripts/trigger_inventory.py parse "$log" \
        --label "${VERUS_VERSION} scons default native (triggers-mode selective)" \
        --verus-version "${VERUS_VERSION}" --root . --allow-empty -o "$out/trigger-inventory.json" &&
    python3 scripts/trigger_inventory.py report "$out/trigger-inventory.json" -o "$out/trigger-inventory.md" &&
    python3 scripts/verus_timing.py parse "$log" \
        --label "${VERUS_VERSION} scons default native" --verus-version "${VERUS_VERSION}" \
        --allow-empty -o "$out/verus-timing.json" &&
    python3 scripts/verus_timing.py report "$out/verus-timing.json" -o "$out/verus-timing.md" || return 1
    local baseline=""
    [ -f reports/triggers/baseline.json ] && baseline="--baseline reports/triggers/baseline.json"
    python3 scripts/trigger_inventory.py guard "$out/trigger-inventory.json" \
        --ceiling reports/triggers/ceiling.json --capture-mode selective $baseline || return 1
    if [ -f reports/triggers/exceptions.md ]; then
        python3 scripts/trigger_exceptions.py "$out/trigger-inventory.json" --check reports/triggers/exceptions.md || return 1
    fi
    if [ -f reports/triggers/timing-baseline.json ]; then
        python3 scripts/verus_timing.py diff reports/triggers/timing-baseline.json "$out/verus-timing.json" \
            --max-regression-pct 20 || return 1
    fi
    VERUS_PATH="$VERUS_PINNED" ./scripts/check_readme_quickstart.sh
}

job_rolling() {
    # "Verus Verification (rolling)": notes are reported, not gated
    local log="$out/verus-rolling.log" v
    v=$(sed -n 's/^V=//p' "$VERUS_ROLLING" 2>/dev/null); v=${v:-unknown}
    local newest
    newest=$(gh api repos/verus-lang/verus/releases --jq '[.[] | select(.prerelease==true)] | .[0].tag_name' 2>/dev/null)
    newest=${newest#release/rolling/}
    if [ -n "$newest" ] && [ "$newest" != "$v" ]; then
        echo "WARNING: local rolling is $v; CI would resolve $newest (see memory: build a shim for it)"
    fi
    # the native runtime links the verified rlib, so its cargo must be the rustc the rolling Verus was built with
    # (CI installs that toolchain for this job); RUST_TOOLCHAIN_ROLLING names its bin directory
    local tc tcbin
    tc=$(sed -n 's/^TC=//p' "$VERUS_ROLLING" 2>/dev/null)
    tcbin=${RUST_TOOLCHAIN_ROLLING:-/tmp/verus-test/rustup-full/toolchains/$tc/bin}
    if [ -x "$tcbin/cargo" ]; then
        PATH="$tcbin:$PATH"
    else
        echo "WARNING: no cargo for the rolling release's toolchain ($tc) at $tcbin; the native runtime may not link"
    fi
    # the launcher here is a wrapper script: name the release directory (vstd) for the native build
    local vdir
    vdir=$(sed -n 's/^D=//p' "$VERUS_ROLLING" 2>/dev/null | sed "s|\$V|$v|")
    if [ -z "${VERUS_LIB_DIR:-}" ] && [ -f "$vdir/libvstd.rlib" ]; then export VERUS_LIB_DIR="$vdir"; fi
    scons --verus-path="$VERUS_ROLLING" 2>&1 | tee "$log" || return 1
    python3 scripts/trigger_inventory.py parse "$log" --label "$v rolling (triggers-mode selective)" \
        --verus-version "$v" --root . --allow-empty -o "$out/trigger-inventory-rolling.json" &&
    python3 scripts/trigger_inventory.py report "$out/trigger-inventory-rolling.json" -o "$out/trigger-inventory-rolling.md" &&
    { echo "### Rolling: $v (notes reported, not gated)"; cat "$out/trigger-inventory-rolling.md"; } &&
    # the audit-surface budget (A16): the surface may not grow without its index being regenerated
    scripts/locality/audit_surface_check.sh "$VERUS_ROLLING" "$out/audit-surface" 2>&1 | tee "$out/audit-surface.log" &&
    # the TiKV slice's regression harness (roadmap §5, acceptance point 3): the drivers on an in-memory engine
    VERUS="$VERUS_ROLLING" scripts/bench/tikv/run.sh 2>&1 | tee "$out/tikv-harness.log" &&
    # "Verify Verita entry point" (from tla-rs, reflex merge 2026-12-12): the dylib entry point Verita builds
    VERUS_PATH="$VERUS_ROLLING" scripts/verify_verita.sh 2>&1 | tee "$out/verus-verita.log"
}

job_drift() {
    # the matrix rebuild rewrites the tracked artifacts (git_rev, timings); CI runs in a
    # throwaway checkout, so restore here whatever was clean before the run
    local before; before=$(git status --porcelain -- reports/model_check | awk '{print $2}')
    ./scripts/run_model_check_matrix.sh &&
    ./scripts/check_model_check_drift.py &&
    ./scripts/verify_model_check_evidence_paths.sh
    local rc=$?
    git status --porcelain -- reports/model_check | awk '{print $2}' | while read -r p; do
        grep -qx "$p" <<< "$before" || git checkout -q -- "$p"
    done
    return $rc
}

# --- run them in parallel, one log each, then summarize -------------------------------
declare -A pid start
for j in format test lint verify rolling drift; do
    want "$j" || continue
    post_status "$j" pending "running on $(hostname)"
    start[$j]=$(date +%s)
    ( "job_$j" > "$out/$j.log" 2>&1; echo "exit=$?" >> "$out/$j.log" ) &
    pid[$j]=$!
done

status=0
printf '%-8s %-7s %7s   %s\n' JOB RESULT TIME LOG
for j in format test lint verify rolling drift; do
    want "$j" || continue
    wait "${pid[$j]}"
    rc=$(sed -n 's/^exit=//p' "$out/$j.log" | tail -1)
    secs=$(( $(date +%s) - start[$j] ))
    if [ "$rc" = "0" ]; then res=pass; else res=FAIL; status=1; fi
    if [ "$rc" = "0" ]; then post_status "$j" success "passed in ${secs}s on $(hostname)"
    else post_status "$j" failure "failed after ${secs}s on $(hostname); log: ci-local/"; fi
    printf '%-8s %-7s %6ss   %s\n' "$j" "$res" "$secs" "$out/$j.log"
done
echo "logs: $out"
[ $status -eq 0 ] && echo "CI (local): all green" || echo "CI (local): FAILED (see the logs above)"
exit $status
