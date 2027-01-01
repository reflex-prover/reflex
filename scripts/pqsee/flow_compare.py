#!/usr/bin/env python3
"""Run the erased flow and DNS ports next to PQSee's own tcp.rs on identical packets."""
from pathlib import Path
from subprocess import run
import os, shutil, sys, tempfile

root = Path(__file__).resolve().parents[2]
os.chdir(root)
source = os.environ.get("PQSEE_SOURCE")
if not source:
    run(["scripts/fetch_pqsee.sh"], check=True)
upstream = (Path(source).resolve() if source else root/"third_party/pqsee")/"src/pqsee-rs/src/capture"
if not (upstream/"connection.rs").exists():
    sys.exit("This PQSee tree has no connection.rs: the flow component needs version 1.1.0. Set PQSEE_SOURCE.")
verus = Path(os.environ.get("VERUS_BIN") or shutil.which("verus")).resolve()
SNAPSHOT = """
pub struct Snapshot {
    pub uid: String, pub orig: (IpAddr, u16), pub resp_p: u16, pub last: f64, pub wants: bool, pub dns: bool,
    pub facts: ((Option<u32>, bool, bool, bool), (Option<u32>, bool, bool, bool), bool, bool),
    pub sides: [State; 2],
}
pub struct State { pub next_seq: Option<u32>, pub next: u64, pub size: u64, pub lost: bool, pub pending_bytes: usize, pub pending: BTreeMap<u64, Vec<u8>> }
impl Table {
    pub fn snapshot(&self, k: &Key) -> Option<Snapshot> {
        let c = self.conns.get(k)?;
        let side = |s: &super::connection::Side| (s.first, s.from_syn, s.established, s.fin);
        let state = |e: &Endpoint| State { next_seq: e.next_seq, next: e.next, size: e.size, lost: e.lost, pending_bytes: e.pending_bytes, pending: e.pending.clone() };
        Some(Snapshot { uid: c.info.uid.clone(), orig: (c.info.orig_h, c.info.orig_p), resp_p: c.info.resp_p, last: c.last, wants: c.wants_data(), dns: c.dns.is_some(),
            facts: (side(&c.facts.orig), side(&c.facts.resp), c.facts.partial, c.facts.closing), sides: [state(&c.orig), state(&c.resp)] })
    }
}
/// The line of `Table::packet` that finds a server by its port.
pub fn likely_server(seg: &Segment) -> bool {
    let likely = |p: u16| LIKELY_SERVER_PORTS.contains(&p);
    LIKELY
}
"""
with tempfile.TemporaryDirectory() as temp:
    d = Path(temp)
    run(["scripts/pqsee/check.sh", "--compile", "-o", d/"libcapture.rlib"], check=True)
    capture = root/"src/ports/pqsee/capture"
    (d/"real").mkdir()
    for name in ["connection", "dnsside"]:
        text = (upstream/(name+".rs")).read_text()
        if text.split("\n", 1)[1] != (capture/(name+".rs")).read_text():
            raise RuntimeError(f"{name}.rs differs beyond the crate feature attribute")
        print(f"{name}.rs  verbatim apart from the crate feature attribute", flush=True)
    for name in ["bounded", "connection", "dnsside", "tcp"]:
        shutil.copyfile(upstream/(name+".rs"), d/"real"/(name+".rs"))
    text = (d/"real/tcp.rs").read_text().split("#[cfg(test)]\npub(crate) mod tests")[0]
    line = "(!pure_syn && likely(seg.sport) && (!likely(seg.dport) || seg.sport < seg.dport))"
    if text.count(line) != 1:
        raise RuntimeError("the line that finds a server by its port has changed")
    snapshot = SNAPSHOT.replace("LIKELY\n", line.strip("()").replace("!pure_syn && ", "") + ")\n")
    (d/"real/tcp.rs").write_text(text + snapshot)
    shutil.copyfile(root/"scripts/pqsee/flow_compare.rs", d/"flow_compare.rs")
    run(["rustup", "run", "1.100.1", "rustc", "--edition=2024", "-O", "-C", "overflow-checks=on", "-Awarnings", "flow_compare.rs",
         "--extern", f"vstd={verus.parent}/libvstd.rlib", "--extern", "capture=libcapture.rlib", "-L", f"dependency={verus.parent}"], cwd=d, check=True)
    run([d/"flow_compare"], check=True)
