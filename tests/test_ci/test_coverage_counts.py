"""The line counts of a pull request's test shards: scripts/ci/coverage_counts.py and the compiler
wrapper that instruments the changed crates (#5271)."""

from __future__ import annotations

import ast
import importlib.util
import json
import os
import re
import struct
import subprocess
import sys
from pathlib import Path

import pytest
import yaml

ROOT = Path(__file__).resolve().parents[2]
WRAPPER = ROOT / "scripts/ci/rustc-wrapper/sccache"

_spec = importlib.util.spec_from_file_location(
    "coverage_counts", ROOT / "scripts/ci/coverage_counts.py"
)
assert _spec is not None and _spec.loader is not None
coverage_counts = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(coverage_counts)


def elf(*sections: str) -> bytes:
    """A 64-bit ELF file that has only a header, section names and their table's entry."""
    names = b"\0".join([b"", *(name.encode() for name in sections), b""])
    header = bytearray(64)
    header[:6] = b"\x7fELF\x02\x01"
    struct.pack_into("<Q", header, 40, 64 + len(names))
    struct.pack_into("<HHH", header, 58, 64, 2, 1)
    entry = bytearray(64)
    struct.pack_into("<QQ", entry, 24, 64, len(names))
    return bytes(header) + names + bytes(64) + bytes(entry)


def program(path: Path, content: bytes) -> Path:
    path.write_bytes(content)
    path.chmod(0o755)
    return path


def test_only_a_program_with_a_coverage_map_is_read_once(tmp_path: Path) -> None:
    deps = tmp_path / "deps"
    deps.mkdir()
    counted = program(deps / "counted-1", elf(".text", "__llvm_covmap"))
    os.link(counted, tmp_path / "counted")
    program(deps / "plain-1", elf(".text", "__llvm_covmap_of_another_name"))
    program(deps / "script", b"#!/bin/sh\n# __llvm_covmap\n")
    (deps / "library.rlib").write_bytes(elf("__llvm_covmap"))
    assert coverage_counts.objects(tmp_path) == [counted]


def test_a_shard_that_ran_no_counted_code_writes_an_empty_file(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    (tmp_path / "deps").mkdir()
    monkeypatch.setenv("LLVM_PROFILE_FILE", str(tmp_path / "%b-%4m.profraw"))
    monkeypatch.setattr(coverage_counts, "folders", lambda crates: [])
    out = tmp_path / "counts.lcov"
    code = coverage_counts.main(["--crates", "a", "--out", str(out), "--target", str(tmp_path)])
    assert code == 0
    assert out.read_bytes() == b""


@pytest.mark.parametrize(
    ("counted", "package", "crate", "extra"),
    [
        ("a b", "a", ["--crate-name", "a", "--crate-type", "lib"], ["-Cinstrument-coverage"]),
        ("a b", "b", ["--crate-name", "t", "--test"], ["-Cinstrument-coverage"]),
        ("a", "a", ["--crate-name", "build_script_build", "--crate-type", "bin"], []),
        ("a", "c", ["--crate-name", "c", "--crate-type", "lib"], []),
        ("a", "c", ["--crate-name", "c", "--test"], []),
        ("", "a", ["--crate-name", "a", "--test"], []),
    ],
)
@pytest.mark.skipif(sys.platform == "win32", reason="the wrapper runs on CI's Linux")
def test_the_wrapper_instruments_the_named_crates_alone(
    tmp_path: Path, counted: str, package: str, crate: list[str], extra: list[str]
) -> None:
    program(
        tmp_path / "sccache",
        f"#!{sys.executable}\nimport json, sys\nprint(json.dumps(sys.argv[1:]))\n".encode(),
    )
    env = {"PATH": str(tmp_path), "COVERAGE_CRATES": counted, "CARGO_PKG_NAME": package}
    ran = subprocess.run(
        [sys.executable, str(WRAPPER), "rustc", *crate],
        env=env,
        check=True,
        capture_output=True,
        text=True,
    )
    assert json.loads(ran.stdout) == ["rustc", *crate, *extra]


def test_the_check_leaves_out_the_crates_the_plan_does_not_count() -> None:
    workflow = (ROOT / ".github/workflows/ci.yml").read_text(encoding="utf-8")
    left_out = set(re.findall(r"--not-measured (\S+)", workflow))
    source = (ROOT / "scripts/ci/changes.py").read_text(encoding="utf-8")
    planned = re.search(r"^BINDINGS = (\{.*\})$", source, re.MULTILINE)
    assert planned is not None
    assert left_out == ast.literal_eval(planned[1])


@pytest.mark.skipif(sys.platform == "win32", reason="the job runs on Linux")
@pytest.mark.parametrize(
    ("counts", "code", "said"),
    [
        (["", "SF:a", ""], 0, "coverage new --lcov counts/1/counts.lcov --base HEAD^1"),
        (["", ""], 1, "::error::no test shard ran a line of the changed crates: a b"),
    ],
)
def test_the_job_reads_the_shards_that_counted_something(
    tmp_path: Path, counts: list[str], code: int, said: str
) -> None:
    jobs = yaml.safe_load((ROOT / ".github/workflows/ci.yml").read_text(encoding="utf-8"))["jobs"]
    script = jobs["coverage"]["steps"][-1]["run"]
    for index, text in enumerate(counts):
        folder = tmp_path / "counts" / str(index)
        folder.mkdir(parents=True)
        (folder / "counts.lcov").write_text(text, encoding="utf-8")
    (tmp_path / "xtask").mkdir()
    program(tmp_path / "xtask/xtask", b'#!/bin/sh\necho "$@"\n')
    ran = subprocess.run(
        ["bash", "-e", "-c", script],
        env={
            "PATH": os.environ["PATH"],
            "RUNNER_TEMP": str(tmp_path),
            "GITHUB_STEP_SUMMARY": str(tmp_path / "summary"),
            "COUNTED_CRATES": "a b",
        },
        capture_output=True,
        text=True,
        check=False,
    )
    assert ran.returncode == code, ran.stderr
    assert said in ran.stdout.replace(f"{tmp_path}/", "")


def test_each_program_has_its_own_profiles() -> None:
    # Two test programs that link the same counted crates can share LLVM's %m.
    workflow = (ROOT / ".github/workflows/ci.yml").read_text(encoding="utf-8")
    assert "LLVM_PROFILE_FILE=${RUNNER_TEMP}/profiles/%b-%4m.profraw" in workflow
