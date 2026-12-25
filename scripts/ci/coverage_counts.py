"""The line counts of one test shard, for the crates a pull request changes (#5271).

    python scripts/ci/coverage_counts.py --crates "opentide-kql" --out counts.lcov

`rust-tests` builds them and all above them instrumented (scripts/ci/rustc-wrapper/sccache), and each test
process writes a profile into the folder of LLVM_PROFILE_FILE. This merges the profiles and exports
them as LCOV, for the changed crates' files alone. `cargo xtask coverage new` adds the shards' files
up. A shard whose tests ran none of the crates' code writes an empty file.

It needs the toolchain's `llvm-tools` component, and is run from the checkout. The standard library
only.
"""

from __future__ import annotations

import argparse
import json
import os
import struct
import subprocess
import sys
from collections.abc import Collection, Sequence
from pathlib import Path

#: The section of an object that maps its counters to lines: only an instrumented crate has one.
SECTION = b"__llvm_covmap"


def output(*args: str) -> str:
    return subprocess.run(args, check=True, capture_output=True, text=True).stdout


def llvm_tools() -> Path:
    """The folder of the pinned toolchain's LLVM tools."""
    host = next(
        line.removeprefix("host: ")
        for line in output("rustc", "-vV").splitlines()
        if line.startswith("host: ")
    )
    return Path(output("rustc", "--print", "sysroot").strip()) / "lib/rustlib" / host / "bin"


def folders(crates: Collection[str]) -> list[str]:
    """The folder of each of *crates*."""
    listed = output("cargo", "metadata", "--no-deps", "--format-version", "1", "--offline")
    return sorted(
        str(Path(package["manifest_path"]).parent)
        for package in json.loads(listed)["packages"]
        if package["name"] in crates
    )


def is_instrumented(path: Path) -> bool:
    """Whether *path* is a program or a shared library with a coverage map.

    Only its section names are read: a shard's programs are gigabytes.
    """
    if path.is_symlink() or not path.is_file() or not os.access(path, os.X_OK):
        return False
    with path.open("rb") as file:
        header = file.read(64)
        # A 64-bit little-endian ELF file.
        if len(header) < 64 or header[:6] != b"\x7fELF\x02\x01":
            return False
        (table,) = struct.unpack_from("<Q", header, 40)
        size, _, names = struct.unpack_from("<HHH", header, 58)
        file.seek(table + names * size + 24)
        offset, length = struct.unpack("<QQ", file.read(16))
        file.seek(offset)
        return SECTION in file.read(length).split(b"\0")


def objects(target: Path) -> list[Path]:
    """The instrumented programs of a build, each once: cargo links `deps/x-<hash>` as `x`."""
    found: dict[tuple[int, int], Path] = {}
    for folder in (target / "deps", target):
        for path in sorted(folder.iterdir()):
            if is_instrumented(path):
                stat = path.stat()
                found.setdefault((stat.st_dev, stat.st_ino), path)
    return list(found.values())


def export(profiles: Path, target: Path, sources: Sequence[str]) -> bytes:
    """The counts of *sources* as LCOV; empty when no profile was written."""
    raw = sorted(str(path) for path in profiles.glob("*.profraw"))
    programs = objects(target)
    print(f"{len(raw)} profiles, {len(programs)} instrumented programs", flush=True)
    if not raw or not programs:
        return b""
    tools = llvm_tools()
    merged = profiles / "merged.profdata"
    subprocess.run([tools / "llvm-profdata", "merge", "-sparse", *raw, "-o", merged], check=True)
    first, *rest = map(str, programs)
    command = [str(tools / "llvm-cov"), "export", "--format=lcov", f"--instr-profile={merged}"]
    command += [first, *(f"--object={program}" for program in rest), "--sources", *sources]
    return subprocess.run(command, check=True, stdout=subprocess.PIPE).stdout


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=(__doc__ or "").splitlines()[0])
    parser.add_argument("--crates", required=True, help="the changed crates, separated by spaces")
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--target", type=Path, default=Path("target/debug"))
    args = parser.parse_args(argv)
    profiles = Path(os.environ["LLVM_PROFILE_FILE"]).parent
    counts = export(profiles, args.target, folders(args.crates.split()))
    args.out.write_bytes(counts)
    print(f"{counts.count(b'SF:')} files counted")
    return 0


if __name__ == "__main__":
    sys.exit(main())
