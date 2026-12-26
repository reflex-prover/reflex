#!/usr/bin/env python3
"""Require proof failures in isolated copies of the verified PQSee sources."""
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import time

ROOT = Path(__file__).resolve().parents[2]
CASES = [
    ("unrecorded TCP return", "entries",
     "self.journal.record(Ghost(e),Ghost(State::Tcp(post)));", ""),
    ("wrong QUIC result", "entries",
     "output:Some(Msg::Forward(out@,r is Ok))", "output:Some(Msg::Forward(out@,r is Err))"),
    ("certify without action guard", "record",
     "action(old(self).state(),e,post),", ""),
    ("top theorem baseline", "exec_bridge",
     "local_result(k,v);\n    s", "local_result(k,v);\n    assert(false);\n    s"),
    ("TLS dispatch on wrong side", "capture/tls",
     "let ghost msg = Msg::Dispatch(is_orig,", "let ghost msg = Msg::Dispatch(!is_orig,"),
    ("host receives a different direction", "capture/tls",
     "ctx.handshake_message(side,ty,bytes,", "ctx.handshake_message(!side,ty,bytes,"),
    ("discard incomplete TLS suffix", "capture/tls",
     "drain(&mut self.core.handshake[side], whole);", "self.core.handshake[side] = Vec::new();"),
    ("overwrite an earlier CRYPTO block", "capture/udp",
     "at = upper;", "self.pending.insert(o, copy_bytes(data)); at = upper;"),
    ("replay an already delivered TCP prefix", "capture/tcp",
     "(self.next, &data[(self.next as i64 - offset) as usize..])", "(self.next, data)"),
    ("return a TCP chunk across a gap", "capture/tcp",
     "if offset > self.next {", "if offset > self.next && self.lost {"),
    ("TLS status still owing at return", "capture/tls",
     "self.journal.release_output(Ghost(Msg::End(status)));", ""),
    ("resume after oversized header", "capture/udp",
     "if self.finished || self.length > MAX_CRYPTO_DATA_SIZE {", "if self.finished {"),
    ("later bytes replace held TCP bytes", "capture/tcp",
     "block.extend_from_slice(&data[n..]);", "block = copy_bytes(data);"),
    ("append a whole copy to a held TCP segment", "capture/tcp",
     "block.extend_from_slice(&data[n..]);", "block.extend_from_slice(data);"),
    ("hold a TCP tail without charging it", "capture/tcp",
     "self.pending_bytes += more;", ""),
    ("hold TCP bytes past the budget", "capture/tcp",
     "if self.pending_bytes + more > MAX_PENDING {", "if self.pending_bytes + data.len() > MAX_PENDING {"),
    ("PQ-02: drop the tail of a longer copy", "capture/tcp",
     "} else if more > 0 {", "} else if held.is_none() {"),
    ("PQ-03: a repeated segment ends the stream", "capture/tcp",
     "if self.pending_bytes + more > MAX_PENDING {",
     "if self.pending_bytes + more > MAX_PENDING || data.len() > MAX_PENDING - self.pending_bytes {"),
    ("resume after TCP loss", "capture/tcp",
     "if self.lost || end <= self.next as i64 {", "if end <= self.next as i64 {"),
]


def check(directory, *args):
    start = time.monotonic()
    result = subprocess.run(["scripts/pqsee/check.sh", *args], cwd=directory, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    counts = re.search(r"verification results:: (\d+) verified, (\d+) errors", result.stdout)
    if not counts or re.search(r"resource limit|timed out|internal error|panicked", result.stdout):
        raise RuntimeError(result.stdout)
    print(f"{counts[0]} (exit {result.returncode}, {time.monotonic() - start:.3f}s)")
    return result, int(counts[1]), int(counts[2])


def main(work):
    for sub in ["src/protocol/Pqsee", "src/ports/pqsee"]:
        shutil.copytree(ROOT/sub, work/sub)
    for suffix in "core local node handle io compose run exec".split():
        name = f"src/protocol/ghost_log_{suffix}.rs"
        shutil.copy2(ROOT/name, work/name)
    (work/"scripts/pqsee").mkdir(parents=True)
    shutil.copy2(ROOT/"scripts/pqsee/check.sh", work/"scripts/pqsee")
    print("unmodified", end="  ", flush=True)
    result, verified, errors = check(work)
    if result.returncode or not verified or errors:
        raise RuntimeError(result.stdout)
    for label, module, old, new in CASES:
        print(label, end="  ", flush=True)
        path = work/"src/ports/pqsee"/(module+".rs")
        source = path.read_text()
        if source.count(old) != 1:
            raise ValueError(f"mutation no longer unique in {path}")
        args = ["--verify-only-module", "ports::pqsee::"+module.replace("/", "::")]
        if module == "exec_bridge":
            # Limit quantifier instantiation for this pair. With the default
            # thresholds, searching for a model of the mutated theorem hits
            # the solver limit. Require a clean positive at the same settings.
            args += ["--verify-function", "theorem_exec_pqsee",
                     "--smt-option", "smt.qi.eager_threshold=5.0",
                     "--smt-option", "smt.qi.lazy_threshold=5.0"]
            base, verified, errors = check(work, *args)
            if base.returncode or verified != 1 or errors:
                raise RuntimeError(base.stdout)
            print("with assert(false)", end="  ", flush=True)
        path.write_text(source.replace(old, new))
        # Stop at the first error. The search for more can reach the solver
        # limit in a mutated function that is already rejected.
        result, _, errors = check(work, *args, "--multiple-errors", "0")
        proof_error = re.search(r"error: (assertion failed|(?:pre|post)condition not satisfied|(?:loop )?invariant not satisfied)",
                                result.stdout)
        if module == "exec_bridge" and not ("error: assertion failed" in result.stdout and "assert(false);" in result.stdout):
            raise RuntimeError(result.stdout)
        if result.returncode != 1 or not errors or not proof_error or str(path.relative_to(work)) not in result.stdout:
            raise RuntimeError(f"expected proof rejection for {label}\n{result.stdout}")
        path.write_text(source)
    print(f"rejected {len(CASES)} of {len(CASES)} mutations")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as temp:
        main(Path(temp))
