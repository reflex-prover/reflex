#!/usr/bin/env python3
"""Run the actual erased Verus port and the pinned source on identical inputs."""
from pathlib import Path
from subprocess import run
import os, shutil, tempfile

root = Path(__file__).resolve().parents[2]
os.chdir(root)
run(["scripts/fetch_pqsee.sh"], check=True)
verus = Path(os.environ.get("VERUS_BIN") or shutil.which("verus")).resolve()
with tempfile.TemporaryDirectory() as temp:
    d = Path(temp)
    run(["scripts/pqsee/check.sh", "--compile", "-o", d/"libcapture.rlib"], check=True)
    cap = Path("src/pqsee-rs/src/capture")
    (d / cap).mkdir(parents=True)
    for name in ["tcp", "udp", "tls", "handshake"]:
        shutil.copyfile(root/"third_party/pqsee"/cap/(name+".rs"), d/cap/(name+".rs"))
    run(["git", "apply", root/"third_party/pqsee-oversize.patch"], cwd=d, check=True)

    def part(name, start, end):
        s = (d/cap/(name+".rs")).read_text()
        i = s.index(start)
        return s[i:s.index(end, i)]

    tcp = part("tcp", "#[derive(Default)]\nstruct Endpoint", "/// Zeek's PIA")
    udp = part("udp", "#[derive(Default)]\nstruct CryptoSink", "/// The QUIC analyzer's per-connection")
    tls = part("tls", "    fn handshake_data(", "    fn check_flipped(")
    body = (root/"scripts/pqsee/differential.rs").read_text()
    for key, value in dict(tcp=tcp, udp=udp, tls=tls,
                           pending=part("tcp","const MAX_PENDING:", "/// Extended mode"),
                           limit=part("udp","const MAX_CRYPTO_DATA_SIZE:", "const MAX_INITIAL_PAYLOAD:")).items():
        assert body.count("// INSERT "+key+"\n") == 1
        body = body.replace("// INSERT "+key+"\n", value+"\n")
    (d/"compare.rs").write_text(body)
    run(["rustup", "run", "1.100.1", "rustc", "--edition=2021", "-Awarnings", "compare.rs",
         "--extern", f"vstd={verus.parent}/libvstd.rlib", "--extern", "capture=libcapture.rlib", "-L", f"dependency={verus.parent}"], cwd=d, check=True)
    run([d/"compare"], check=True)
