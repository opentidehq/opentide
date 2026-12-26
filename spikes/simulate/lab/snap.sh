#!/usr/bin/env bash
# snap.sh save|load N: a snapshot of a running machine, through QEMU's monitor.
set -euo pipefail
python3 - "$1" "${LAB:-/home/user/lab}/vm$2/mon" <<'P'
import socket, sys, time
s = socket.socket(socket.AF_UNIX); s.connect(sys.argv[2])
def until_prompt():
    b = b""
    while not b.endswith(b"(qemu) "): b += s.recv(4096)
    return b.decode(errors="replace")
until_prompt(); s.sendall(f"{sys.argv[1]}vm clean\n".encode()); out = until_prompt()
if "rror" in out: sys.exit(out)
P
