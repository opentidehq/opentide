"""The fuzz replays of the saved inputs are not killed for being long (#5775).

`session_saved` and `message_session_saved` replay a corpus that grows every night. Under
`cargo llvm-cov` on the nightly's four cores they ran 147 to 298 s, and on the night of run
52406529250 both met the five-minute kill of the default profile, so `Fuzz reach` failed with
"no reach to gate" and the night's reach was lost.
"""

from __future__ import annotations

import tomllib
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]

# The slowest `session_saved` the nightly measured (run 52186476901), the least a replay may take
# before it is killed.
SLOWEST_MEASURED_SECONDS = 298


def overrides() -> list[dict[str, object]]:
    config = tomllib.loads((ROOT / ".config" / "nextest.toml").read_text(encoding="utf-8"))
    return config["profile"]["default"]["overrides"]


def limit_seconds(slow_timeout: dict[str, object]) -> int:
    period = str(slow_timeout["period"])
    assert period.endswith("s"), period
    terminate_after = slow_timeout["terminate-after"]
    assert isinstance(terminate_after, int)
    return int(period.removesuffix("s")) * terminate_after


def test_a_saved_replay_may_run_far_past_the_slowest_the_nightly_measured() -> None:
    rows = [
        row
        for row in overrides()
        if "binary_id(opentide-fuzz::replay)" in str(row["filter"])
        and "_saved" in str(row["filter"])
        and "slow-timeout" in row
    ]
    assert len(rows) == 1, "one override gives the saved replays their time"
    slow_timeout = rows[0]["slow-timeout"]
    assert isinstance(slow_timeout, dict)
    # Twice the slowest, so that the corpus can double before this fails again.
    assert limit_seconds(slow_timeout) >= 2 * SLOWEST_MEASURED_SECONDS
