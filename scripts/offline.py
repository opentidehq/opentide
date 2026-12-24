"""Run a command that can reach nothing but its own loopback (Linux).

A test that fails can send what its mock was meant to receive to the vendor's real endpoint. As
Cargo's runner, this starts every test binary without a network, so that cannot happen:

    RUNNER="unshare -rn python3 -I $PWD/scripts/offline.py"
    export CARGO_TARGET_X86_64_UNKNOWN_LINUX_GNU_RUNNER="$RUNNER"

`unshare -rn` gives the command a network of its own; this brings its loopback up, and refuses to
run the command when it still has a route out.
"""

from __future__ import annotations

import fcntl
import os
import socket
import struct
import sys

SIOCGIFFLAGS, SIOCSIFFLAGS, IFF_UP = 0x8913, 0x8914, 1


def main() -> None:
    """Bring loopback up and become the command."""
    # A fresh network namespace may hold down tunnel devices the kernel adds; none has a route.
    with open("/proc/net/route", encoding="ascii") as routes:
        if len(routes.readlines()) > 1:
            sys.exit("offline: this process has a network; start it with `unshare -rn`")
    with socket.socket(socket.AF_INET, socket.SOCK_DGRAM) as sock:
        request = struct.pack("16sh", b"lo", 0)
        flags = struct.unpack("16sh", fcntl.ioctl(sock, SIOCGIFFLAGS, request))[1]
        fcntl.ioctl(sock, SIOCSIFFLAGS, struct.pack("16sh", b"lo", flags | IFF_UP))
    os.execvp(sys.argv[1], sys.argv[1:])


if __name__ == "__main__":
    main()
