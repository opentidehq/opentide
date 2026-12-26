"""scripts/ci/download.py: a server that is busy once does not fail a night (#5464)."""

from __future__ import annotations

import http.client
import importlib.util
import io
import sys
import urllib.error
from email.message import Message
from pathlib import Path
from types import ModuleType

import pytest

ROOT = Path(__file__).resolve().parents[2]
URL = "https://example.org/pinned"


def load() -> ModuleType:
    path = ROOT / "scripts" / "ci" / "download.py"
    spec = importlib.util.spec_from_file_location("download", path)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    sys.modules["download"] = module
    spec.loader.exec_module(module)
    return module


dl = load()


def status(code: int) -> urllib.error.HTTPError:
    return urllib.error.HTTPError(URL, code, "no", Message(), None)


@pytest.fixture
def waits(monkeypatch: pytest.MonkeyPatch) -> list[int]:
    waited: list[int] = []
    monkeypatch.setattr(dl.time, "sleep", waited.append)
    return waited


def answers(monkeypatch: pytest.MonkeyPatch, *given: bytes | Exception) -> list[str]:
    left, asked = list(given), []

    def urlopen(url: str, timeout: int) -> io.BytesIO:
        assert timeout > 0
        asked.append(url)
        answer = left.pop(0)
        if isinstance(answer, Exception):
            raise answer
        return io.BytesIO(answer)

    monkeypatch.setattr(dl.urllib.request, "urlopen", urlopen)
    return asked


@pytest.mark.parametrize(
    "busy",
    [
        status(503),
        status(500),
        TimeoutError(),
        ConnectionResetError(),
        http.client.IncompleteRead(b"te"),
    ],
)
def test_a_busy_server_is_asked_again(
    monkeypatch: pytest.MonkeyPatch, waits: list[int], busy: Exception
) -> None:
    asked = answers(monkeypatch, busy, b"text")
    assert dl.download(URL) == b"text"
    assert asked == [URL] * 2 and waits == [5]


def test_a_server_that_stays_busy_fails_the_check(
    monkeypatch: pytest.MonkeyPatch, waits: list[int]
) -> None:
    asked = answers(monkeypatch, status(503), status(503), status(503))
    with pytest.raises(urllib.error.HTTPError, match="503"):
        dl.download(URL)
    assert len(asked) == 3 and waits == [5, 30]


def test_a_file_that_is_not_there_is_not_asked_for_again(
    monkeypatch: pytest.MonkeyPatch, waits: list[int]
) -> None:
    asked = answers(monkeypatch, status(404))
    with pytest.raises(urllib.error.HTTPError, match="404"):
        dl.download(URL)
    assert len(asked) == 1 and waits == []
