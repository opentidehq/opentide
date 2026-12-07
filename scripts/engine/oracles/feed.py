"""The weekly feed of the vendor oracles (.github/workflows/engine-fuzz-weekly.yml, #2783).

The oracles compare the engine with a vendor's parser on the repository's corpora and
fail on a disagreement nobody listed. The weekly fuzz run asks a different question:
what do the new inputs the fuzzer found make the two say? Those inputs are random
more often than not, so a disagreement is a finding to read and not a red build.

With `OPENTIDE_ORACLE_FEED` set to a folder of `<language>/<entry>.<extension>` files,
each oracle compares the engine and its reference on those entries only (no ledger, no
names, no recorded verdicts), prints the disagreements and, when
`OPENTIDE_ORACLE_FEED_REPORT` names a folder, writes `oracle-feed-<language>.json` there:

    {"language", "reference", "queries", "disagreements": [{"id", "ours", "theirs", "codes"}]}

(`codes`: the diagnostic codes the engine reported on the entry, comma-separated, any severity.)

and exits 0 whatever it found. `scripts/ci/weekly_fuzz.py` reads the reports.
"""

from __future__ import annotations

import json
import os
import pathlib

FEED = "OPENTIDE_ORACLE_FEED"
REPORT = "OPENTIDE_ORACLE_FEED_REPORT"


def feed_dir() -> pathlib.Path | None:
    """The folder of fed entries, or None for an ordinary run."""
    value = os.environ.get(FEED)
    return pathlib.Path(value) if value else None


def entries(language: str, extensions: tuple[str, ...]) -> list[tuple[str, str]]:
    """The fed entries of `language`: (file name, text), by name. None when the feed holds none."""
    folder = feed_dir()
    if folder is None:
        return []
    found = sorted(p for e in extensions for p in (folder / language).glob(f"*.{e}") if p.is_file())
    return [(p.name, p.read_text(encoding="utf-8", errors="replace")) for p in found]


def write_report(
    language: str, reference: str, queries: int, disagreements: list[dict[str, str]]
) -> None:
    """Prints the disagreements and writes the report when a folder is named."""
    print(f"feed: {language}: {queries} entries, {len(disagreements)} disagree with {reference}")
    for row in disagreements[:50]:
        print(f"  {row['id']}: ours {row['ours']}; {reference} {row['theirs']}")
    folder = os.environ.get(REPORT)
    if folder:
        out = pathlib.Path(folder)
        out.mkdir(parents=True, exist_ok=True)
        report = {
            "language": language,
            "reference": reference,
            "queries": queries,
            "disagreements": disagreements,
        }
        (out / f"oracle-feed-{language}.json").write_text(
            json.dumps(report, indent=1) + "\n", encoding="utf-8"
        )
