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
    ("a new connection keeps the old number", "capture/flow",
     "let id = self.created;", "let id = 0;"),
    ("replace a connection without ending it", "capture/flow",
     "        if replaced {\n            if let Some(conn) = self.conn.take() {\n                calls.push(Event::End(conn.id));\n            }\n        }",
     "        if replaced {\n            let _ = self.conn.take();\n        }"),
    ("a new connection keeps the streams of the old one", "capture/flow",
     "        if replaced {\n            if let Some(conn) = self.conn.take() {\n                calls.push(Event::End(conn.id));\n            }\n        }",
     "        if replaced {\n            if let Some(conn) = &self.conn {\n                calls.push(Event::End(conn.id));\n            }\n        }"),
    ("a SYN after the end joins the old connection", "capture/connection",
     "if self.closing {\n            return Opens::New;", "if self.closing {\n            return Opens::Same;"),
    ("a crossing SYN joins after data", "capture/connection",
     "None => self.orig.from_syn && !orig_data && recent,", "None => self.orig.from_syn && recent,"),
    ("chunks reach the parser of the other side", "capture/flow",
     "self.give(&mut calls, id, is_orig, chunks);", "self.give(&mut calls, id, !is_orig, chunks);"),
    ("a SYN's data starts one byte early", "capture/flow",
     "let seq = if seg.syn { seg.seq.wrapping_add(1) } else { seg.seq };", "let seq = seg.seq;"),
    ("end a connection twice", "capture/flow",
     "        let mut calls = Vec::new();\n        if let Some(conn) = self.conn.take() {", "        let mut calls = Vec::new();\n        if let Some(conn) = &self.conn {"),
    ("lose the DNS bytes that waited", "capture/dnsside",
     "            bytes.append(head);\n", ""),
    ("resume a skipped DNS side", "capture/dnsside",
     "Side::Skip => Step::Drop,", "Side::Skip => Step::Feed(chunk),"),
    ("DNS bytes on the wrong side", "capture/dnsside",
     "let side = if client { &mut self.client } else { &mut self.server };", "let side = if client { &mut self.server } else { &mut self.client };"),
    ("skip a DNS side and say nothing", "entries",
     "Step::Feed(bytes) => Some(bytes), _ => None", "_ => None"),
    ("a second IKE record after the first", "capture/negotiation",
     "            *self = Progress::Written;", "            *self = Progress::Open;"),
    ("a refusal is held as an acceptance", "capture/negotiation",
     "(open && accepts) ||", "open ||"),
    ("a waiting IKE response is lost at the end", "capture/negotiation",
     "Event::End => Action { keep: false, write: waiting },", "Event::End => Action { keep: false, write: false },"),
    ("a later IKE response replaces the one that waits", "capture/ike",
     "        if action.keep {\n            self.answer = response;", "        if response.is_some() {\n            self.answer = response;"),
    ("another IKE response passes for a better copy", "capture/ike",
     "message.size > held.size && message.copy_of(held), None => false };\n            let fits", "message.size > held.size, None => false };\n            let fits"),
    ("a cut-off copy of an IKE request replaces the whole one", "capture/ike",
     "if message.size > self.asked[at].size {", "if true {"),
    ("a cut-off IKE response is written at once", "capture/ike",
     "        answer.complete && match self.answered", "        match self.answered"),
    ("a refused IKE request counts as the accepted one", "capture/ike",
     "answer.methods.len() > 0 && answer.methods[0] == method,", "true,"),
    ("a late copy of a refused IKE request counts as a new one", "capture/ike",
     "at < self.asked.len() && !message.copy_of(&self.asked[at])", "at < self.asked.len()"),
    ("the IKE requests have no limit", "capture/ike",
     "                self.asked.remove(0);\n", ""),
    ("an IKE record without its request", "capture/ike",
     "match self.answered(&response) { Some(m) => Some(m.copy()), None => None };", "None;"),
    ("a record shows an earlier IKE request", "capture/ike",
     "            self.asked.push(message);", "            if self.asked.len() == 0 { self.asked.push(message); }"),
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
