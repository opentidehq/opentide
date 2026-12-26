"""Download a pinned file for a check of the nightly.

One busy answer of a server is not a finding: a night failed on a single 503 of
raw.githubusercontent.com (#5464). The caller checks the file's hash.
"""

from __future__ import annotations

import http.client
import sys
import time
import urllib.error
import urllib.request


def download(url: str) -> bytes:
    """What `url` holds. A server that is busy (503) or a cut connection is asked again."""
    for wait in (5, 30, None):
        try:
            with urllib.request.urlopen(url, timeout=120) as response:
                return response.read()
        # A refusal (URLError), a time-out or a cut connection; or one cut within the answer.
        except (OSError, http.client.IncompleteRead) as err:
            refused = isinstance(err, urllib.error.HTTPError) and err.code < 500
            if refused or wait is None:
                raise
            print(f"{url}: {err}; asked again in {wait} s", file=sys.stderr)
            time.sleep(wait)
    raise AssertionError("the last attempt returns or raises")
