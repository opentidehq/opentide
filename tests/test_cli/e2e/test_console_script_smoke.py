"""Subprocess smoke tests for console script entry points."""

from __future__ import annotations

import json
import os
import subprocess
import sys
from pathlib import Path

import pytest

# Each test runs the installed console script as a real child process: only
# that makes it `__main__`, which is what surfaces import-time failures such as
# multiprocessing `spawn` re-entering the entry point.
pytestmark = pytest.mark.cli_smoke


def _run(argv: list[str], env: dict[str, str] | None = None) -> subprocess.CompletedProcess[str]:
    """The installed console script (beside this Python) run with *argv*."""
    name, *args = argv
    script = Path(sys.executable).parent / (f"{name}.exe" if sys.platform == "win32" else name)
    assert script.is_file(), f"{script}: the console script is not installed (uv sync)"
    return subprocess.run(
        [str(script), *args],
        env=env,
        capture_output=True,
        text=True,
        encoding="utf-8",
        check=False,
        timeout=120,
    )


def _assert_populated_workspace(counts: dict[str, int]) -> None:
    """Fail if the console script indexed a trivial workspace.

    The smoke layer previously ran against the default empty fixture workspace, so
    object parsing never engaged and startup regressions went unnoticed. Keep the
    corpus above four objects, the count that used to select the parallel path.
    """
    assert sum(counts.values()) > 4, f"smoke workspace is too small to be meaningful: {counts}"


# The full set only: golden compare runs `--help` (case `_root`) through the same console
# script on every pull request, its output byte for byte.
@pytest.mark.full_set
def test_opentide_console_script_help(tide_corpus_repo) -> None:
    result = _run(["opentide", "--help"])
    assert result.returncode == 0, result.stderr
    assert "validate" in result.stdout


def test_opentide_console_script_version() -> None:
    """``--version`` is answered in ``main()`` before Typer loads; check it through the launcher."""
    from opentide import __version__

    result = _run(["opentide", "--json", "--version"])
    assert result.returncode == 0, result.stderr
    assert result.stdout.strip() == f"opentide {__version__}"
    assert result.stderr == ""


# The full set only: golden compare runs `info` in agent mode (`--json`)
# through the same console script on every pull request, its output byte for
# byte.
@pytest.mark.full_set
def test_opentide_console_script_json_is_single_document(tide_corpus_repo) -> None:
    result = _run(["opentide", "--json", "info"])
    assert result.returncode == 0, result.stderr
    payload = json.loads(result.stdout)
    assert payload["ok"] is True
    assert "counts" in payload
    _assert_populated_workspace(payload["counts"])


_COLOUR_ENV = (
    "FORCE_COLOR",
    "NO_COLOR",
    "TTY_COMPATIBLE",
    "CLICOLOR_FORCE",
    "PY_COLORS",
    "GITHUB_ACTIONS",
)


def _terminal_env(colour_env: dict[str, str]) -> dict[str, str]:
    """A user's terminal type, minus inherited colour knobs; ``TERM=dumb`` hides escapes."""
    env = {k: v for k, v in os.environ.items() if k not in _COLOUR_ENV}
    return env | {"TERM": "xterm-256color", **colour_env}


@pytest.mark.parametrize(
    ("flags", "colour_env"),
    [
        pytest.param([], {}, id="default"),
        pytest.param(["--no-color"], {}, id="no-color-flag"),
        pytest.param([], {"FORCE_COLOR": "0"}, id="FORCE_COLOR=0"),
        pytest.param(["--no-color"], {"FORCE_COLOR": "1"}, id="no-color-over-FORCE_COLOR=1"),
    ],
)
def test_opentide_console_script_redirect_has_no_ansi(
    tide_corpus_repo, flags: list[str], colour_env: dict[str, str]
) -> None:
    """Asking for less colour must never put escapes into a pipe.

    Rich forces a terminal for any non-empty ``FORCE_COLOR``, ``"0"`` included,
    so ``--no-color`` (which exported ``FORCE_COLOR=0``) and a user's own
    ``FORCE_COLOR=0`` both wrote bold/italic SGR codes into redirected output.
    ``TERM=dumb`` hides that, so the child gets the terminal type a user has.
    """
    result = _run(["opentide", *flags, "info"], env=_terminal_env(colour_env))
    assert result.returncode == 0, result.stderr
    assert "platforms  " in result.stdout
    assert "\x1b[" not in result.stdout
    assert "\x1b[" not in result.stderr


@pytest.mark.parametrize(
    ("argv", "colour_env"),
    [
        pytest.param(["--help"], {"FORCE_COLOR": "0"}, id="FORCE_COLOR=0"),
        pytest.param(["--help"], {"PY_COLORS": "0", "GITHUB_ACTIONS": "true"}, id="PY_COLORS=0"),
        pytest.param(["--no-color", "--help"], {"GITHUB_ACTIONS": "true"}, id="root-help"),
        pytest.param(
            ["--no-color", "setup", "--help"], {"GITHUB_ACTIONS": "true"}, id="subcommand-help"
        ),
        pytest.param(
            ["setup", "--help"], {"NO_COLOR": "1", "GITHUB_ACTIONS": "true"}, id="NO_COLOR"
        ),
    ],
)
def test_typer_help_in_a_pipe_honours_less_colour(
    tide_corpus_repo, argv: list[str], colour_env: dict[str, str]
) -> None:
    """Typer renders help itself and fixes ``FORCE_TERMINAL`` at import.

    It forces a terminal for any non-empty ``FORCE_COLOR`` or under
    ``GITHUB_ACTIONS``, and root ``--help`` exits before any callback runs, so
    every documented ``--help`` sample in CI came back full of escapes.
    """
    result = _run(["opentide", *argv], env=_terminal_env(colour_env))
    assert result.returncode == 0, result.stderr
    assert "Usage" in result.stdout
    assert "\x1b[" not in result.stdout


@pytest.mark.parametrize(
    ("argv", "returncode"),
    [
        pytest.param(["--help", "--no-color"], 0, id="flag-after-help"),
        pytest.param(["--no-color", "--bogus"], 2, id="unknown-root-option"),
        pytest.param(["--no-color", "--repo"], 2, id="root-option-missing-value"),
    ],
)
def test_no_color_holds_wherever_the_root_parser_stops(
    tide_corpus_repo, argv: list[str], returncode: int
) -> None:
    """Click parses the root options, and exits on a bad one, before any callback.

    The eager ``--no-color`` callback therefore missed a ``--help`` typed before
    it and every root-level usage error, even with ``FORCE_COLOR=1`` overridden.
    """
    env = _terminal_env({"GITHUB_ACTIONS": "true", "FORCE_COLOR": "1"})
    result = _run(["opentide", *argv], env=env)
    assert result.returncode == returncode, result.stderr
    assert "\x1b[" not in result.stdout
    assert "\x1b[" not in result.stderr


def test_ci_help_has_no_colour_unless_forced(tide_corpus_repo) -> None:
    """CI is plain mode: Typer used to force a terminal for any ``GITHUB_ACTIONS``."""
    env = _terminal_env({"GITHUB_ACTIONS": "true"})
    result = _run(["opentide", "validate", "--help"], env=env)
    assert result.returncode == 0, result.stderr
    assert "\x1b[" not in result.stdout


# The full set only: golden compare runs `validate` in agent mode on its
# fixtures through the same console script on every pull request, its output
# byte for byte.
@pytest.mark.full_set
def test_opentide_console_script_validates_corpus(tide_corpus_repo) -> None:
    result = _run(["opentide", "--json", "validate", "--strict"])
    assert result.returncode == 0, result.stderr
    payload = json.loads(result.stdout)
    assert payload["ok"] is True
    assert payload["report"]["stats"]["objects_checked"] > 4
