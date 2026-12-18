"""TLS for the Graylog steps: a throwaway CA, server certificates it signs, and a TLS-terminating
reverse proxy in front of the container's plain HTTP API (stdlib only, ``openssl`` for the keys).

Graylog's own HTTPS needs a Java keystore and a restart of the server; a proxy in front of the
unchanged server exercises the same thing from opentide's side: the tenant's ``url`` is ``https``,
``ssl`` says whether the certificate is checked, and the trust comes from the CA bundles the
process names (opentide has no per-tenant CA setting; ``SSL_CERT_FILE``, ``REQUESTS_CA_BUNDLE`` and
``CURL_CA_BUNDLE`` carry it).
"""

from __future__ import annotations

import contextlib
import http.server
import socket
import socketserver
import ssl
import subprocess
import threading
from collections.abc import Callable, Iterator
from dataclasses import dataclass
from pathlib import Path
from urllib.parse import urlsplit

#: Hop by hop headers a proxy does not forward.
HOP = frozenset(
    {"connection", "keep-alive", "proxy-authenticate", "proxy-authorization", "te", "trailers"}
    | {"transfer-encoding", "upgrade", "host", "content-length"}
)


@dataclass(frozen=True)
class Pki:
    """A CA and two server certificates it signed."""

    ca: Path
    cert: Path
    key: Path
    wrong_cert: Path
    wrong_key: Path
    other_ca: Path


def _openssl(*args: str, cwd: Path) -> None:
    subprocess.run(["openssl", *args], cwd=cwd, check=True, capture_output=True)


def make_pki(folder: Path) -> Pki:
    """A CA, a server certificate for ``127.0.0.1`` and ``localhost``, one for ``other.invalid``
    (right CA, wrong name) and a second CA that signed nothing."""
    folder.mkdir(parents=True, exist_ok=True)

    def ca(name: str) -> None:
        _openssl("genrsa", "-out", f"{name}.key", "2048", cwd=folder)
        _openssl(
            "req", "-x509", "-new", "-key", f"{name}.key", "-sha256", "-days", "2",
            "-subj", f"/CN=opentide e2e {name}", "-out", f"{name}.pem",
            cwd=folder,
        )  # fmt: skip

    def leaf(name: str, san: str) -> None:
        _openssl("genrsa", "-out", f"{name}.key", "2048", cwd=folder)
        _openssl(
            "req", "-new", "-key", f"{name}.key", "-subj", "/CN=graylog", "-out", f"{name}.csr",
            cwd=folder,
        )  # fmt: skip
        (folder / f"{name}.ext").write_text(
            f"subjectAltName={san}\nbasicConstraints=CA:FALSE\nextendedKeyUsage=serverAuth\n"
        )
        _openssl(
            "x509", "-req", "-in", f"{name}.csr", "-CA", "ca.pem", "-CAkey", "ca.key",
            "-CAcreateserial", "-days", "2", "-sha256", "-extfile", f"{name}.ext",
            "-out", f"{name}.pem",
            cwd=folder,
        )  # fmt: skip

    ca("ca")
    ca("other")
    leaf("server", "IP:127.0.0.1,DNS:localhost")
    leaf("wrong", "DNS:other.invalid")
    return Pki(
        folder / "ca.pem",
        folder / "server.pem",
        folder / "server.key",
        folder / "wrong.pem",
        folder / "wrong.key",
        folder / "other.pem",
    )


class _Server(socketserver.ThreadingMixIn, http.server.HTTPServer):
    daemon_threads = True
    allow_reuse_address = True

    def handle_error(self, request: object, client_address: object) -> None:
        """A client that refused the certificate is no event worth a traceback."""


@contextlib.contextmanager
def tls_proxy(
    target: str,
    cert: Path | None,
    key: Path | None,
    *,
    drop: Callable[[str, str], bool] | None = None,
) -> Iterator[str]:
    """Serve ``https://127.0.0.1:<port>`` with *cert* (plain ``http://`` when there is none) and
    forward each request to *target* (``http://host:port``); yields the URL. A request for which
    ``drop(method, path)`` is true is forwarded and executed, and its answer is never sent: the
    connection closes, as a network that loses the reply does."""
    parts = urlsplit(target)
    host, port = parts.hostname or "127.0.0.1", parts.port or 80

    class Handler(http.server.BaseHTTPRequestHandler):
        protocol_version = "HTTP/1.1"

        def _forward(self) -> None:
            # The request is relayed as bytes over a socket to the fixed *target*, and the
            # answer is relayed back as bytes: nothing from the request picks the host, and no
            # header is rebuilt from what the upstream sent.
            length = int(self.headers.get("Content-Length") or 0)
            body = self.rfile.read(length) if length else b""
            lines = [f"{self.command} {self.path} HTTP/1.1", f"Host: {host}:{port}"]
            lines += [f"{k}: {v}" for k, v in self.headers.items() if k.lower() not in HOP]
            if body:
                lines.append(f"Content-Length: {len(body)}")
            lines.append("Connection: close")
            raw = ("\r\n".join(lines) + "\r\n\r\n").encode("latin-1") + body
            chunks: list[bytes] = []
            try:
                with socket.create_connection((host, port), timeout=120) as upstream:
                    upstream.sendall(raw)
                    while chunk := upstream.recv(65536):
                        chunks.append(chunk)
            except OSError:
                self.send_error(502)
                return
            self.close_connection = True
            if drop is not None and drop(self.command, self.path):
                return
            self.wfile.write(b"".join(chunks))

        do_GET = do_POST = do_PUT = do_DELETE = do_PATCH = do_HEAD = _forward

        def log_message(self, format: str, *args: object) -> None:
            """Quiet."""

    server = _Server(("127.0.0.1", 0), Handler)
    if cert is not None and key is not None:
        context = ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER)
        context.minimum_version = ssl.TLSVersion.TLSv1_2
        context.load_cert_chain(str(cert), str(key))
        server.socket = context.wrap_socket(server.socket, server_side=True)
    thread = threading.Thread(target=server.serve_forever, daemon=True)
    thread.start()
    try:
        scheme = "https" if cert is not None else "http"
        yield f"{scheme}://127.0.0.1:{server.server_address[1]}"
    finally:
        server.shutdown()
        server.server_close()
        thread.join(timeout=5)
