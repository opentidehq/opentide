"""A small JSON-over-HTTP helper for the vendor modules (stdlib only)."""

from __future__ import annotations

import json
import ssl
import urllib.error
import urllib.request
from collections.abc import Mapping
from typing import Any

TIMEOUT = 60.0


class VendorError(RuntimeError):
    """A vendor API answered with an error status (or did not answer)."""

    def __init__(self, method: str, url: str, status: int, body: str) -> None:
        super().__init__(f"{method} {url} -> HTTP {status}: {body[:500]}")
        self.method = method
        self.url = url
        self.status = status
        self.body = body


def context(verify: bool, cafile: str | None = None) -> ssl.SSLContext | None:
    """The TLS context for an https URL: verified by default, with the CA file
    when one is named, unverified only when `verify` is false."""
    if cafile:
        return ssl.create_default_context(cafile=cafile)
    if not verify:
        unverified = ssl.create_default_context()
        unverified.check_hostname = False
        unverified.verify_mode = ssl.CERT_NONE
        return unverified
    return None


def call(
    method: str,
    url: str,
    *,
    headers: Mapping[str, str],
    body: bytes | None = None,
    ctx: ssl.SSLContext | None = None,
    ok: tuple[int, ...] = (),
) -> tuple[int, bytes]:
    """Send one request; return (status, body). A status of 400 or more raises
    VendorError, except the statuses in `ok` (a 404 a caller expects)."""
    req = urllib.request.Request(url, data=body, method=method, headers=dict(headers))  # noqa: S310 -- http(s) URLs of the harness's own containers
    try:
        with urllib.request.urlopen(req, timeout=TIMEOUT, context=ctx) as response:  # noqa: S310 -- same
            return response.status, response.read()
    except urllib.error.HTTPError as error:
        data = error.read()
        if error.code in ok:
            return error.code, data
        raise VendorError(method, url, error.code, data.decode("utf-8", "replace")) from None
    except urllib.error.URLError as error:
        raise VendorError(method, url, 0, str(error.reason)) from None


def loads(data: bytes) -> Any:
    return json.loads(data) if data else None
