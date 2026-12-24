"""split.py <workspace> <out>: one workspace per test machine, so that two tests can run side by side."""
import shutil, sys
src, out = sys.argv[1:]
parts = open(f"{src}/simulation.toml").read().split("[[machines]]")
for n in range(1, len(parts)):
    shutil.copytree(src, f"{out}/{n}")
    open(f"{out}/{n}/simulation.toml", "w").write(parts[0] + "[[machines]]" + parts[n])
