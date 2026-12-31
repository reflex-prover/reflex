#!/usr/bin/env python3
"""Run the erased IKE port next to PQSee's own ike.rs on identical messages."""
from pathlib import Path
from subprocess import run
import os, shutil, sys, tempfile

root = Path(__file__).resolve().parents[2]
os.chdir(root)
source = os.environ.get("PQSEE_SOURCE")
if not source:
    run(["scripts/fetch_pqsee.sh"], check=True)
upstream = (Path(source).resolve() if source else root/"third_party/pqsee")/"src/pqsee-rs/src/capture"
if not (upstream/"negotiation.rs").exists():
    sys.exit("This PQSee tree has no negotiation.rs: the IKE component needs version 1.1.0. Set PQSEE_SOURCE.")
verus = Path(os.environ.get("VERUS_BIN") or shutil.which("verus")).resolve()
with tempfile.TemporaryDirectory() as temp:
    d = Path(temp)
    run(["scripts/pqsee/check.sh", "--compile", "-o", d/"libcapture.rlib"], check=True)
    if (upstream/"negotiation.rs").read_text() != (root/"src/ports/pqsee/capture/negotiation.rs").read_text():
        raise RuntimeError("negotiation.rs differs")
    print("negotiation.rs  verbatim", flush=True)
    (d/"real").mkdir()
    for name in ["bounded", "ikewire", "negotiation", "ike"]:
        shutil.copyfile(upstream/(name+".rs"), d/"real"/(name+".rs"))
    shutil.copyfile(root/"scripts/pqsee/ike_compare.rs", d/"ike_compare.rs")
    run(["rustup", "run", "1.100.1", "rustc", "--edition=2024", "-O", "-C", "overflow-checks=on", "-Awarnings", "ike_compare.rs",
         "--extern", f"vstd={verus.parent}/libvstd.rlib", "--extern", "capture=libcapture.rlib", "-L", f"dependency={verus.parent}"], cwd=d, check=True)
    run([d/"ike_compare"], check=True)
