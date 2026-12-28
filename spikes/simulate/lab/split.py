"""split.py <workspace> <out>: one workspace per test machine, to run tests side by side."""

import pathlib
import shutil
import sys

src, out = sys.argv[1:]
parts = pathlib.Path(f"{src}/simulation.toml").read_text(encoding="utf-8").split("[[machines]]")
for n in range(1, len(parts)):
    shutil.copytree(src, f"{out}/{n}")
    pathlib.Path(f"{out}/{n}/simulation.toml").write_text(
        parts[0] + "[[machines]]" + parts[n], encoding="utf-8"
    )
