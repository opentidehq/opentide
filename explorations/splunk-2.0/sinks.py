"""A mail server and a webhook receiver for the lab: every message is one JSON line in the file given."""
import email, email.policy, http.server, json, socketserver, sys, threading, time

OUT = sys.argv[1]
LOCK = threading.Lock()


def save(kind, **data):
    with LOCK, open(OUT, "a") as out:
        out.write(json.dumps({"kind": kind, "at": time.time(), **data}) + "\n")


class Smtp(socketserver.StreamRequestHandler):
    def handle(self):
        say = lambda line: self.wfile.write(line.encode() + b"\r\n")
        say("220 lab")
        to = []
        while line := self.rfile.readline():
            verb = line.strip().upper()
            if verb.startswith(b"DATA"):
                say("354 go")
                body = b""
                while (part := self.rfile.readline()) not in (b".\r\n", b""):
                    body += part
                mail = email.message_from_bytes(body, policy=email.policy.default)
                text = mail.get_body(("plain", "html"))
                save("mail", subject=mail["subject"], to=mail["to"], cc=mail["cc"], rcpt=to, priority=mail["X-Priority"],
                     attachments=[a.get_filename() for a in mail.iter_attachments()], body=text.get_content() if text else "")
                to = []
                say("250 ok")
            elif verb.startswith(b"QUIT"):
                say("221 bye")
                return
            else:
                if verb.startswith(b"RCPT"):
                    to.append(line.split(b":", 1)[1].strip().decode())
                say("250 ok")


class Hook(http.server.BaseHTTPRequestHandler):
    def do_POST(self):
        body = self.rfile.read(int(self.headers["Content-Length"])).decode()
        save("webhook", path=self.path, agent=self.headers["User-Agent"], body=json.loads(body))
        self.send_response(200)
        self.end_headers()

    def log_message(self, *args):
        pass


class Threaded(socketserver.ThreadingTCPServer):
    allow_reuse_address = True


threading.Thread(target=Threaded((sys.argv[2], 2525), Smtp).serve_forever, daemon=True).start()
http.server.ThreadingHTTPServer((sys.argv[2], 8900), Hook).serve_forever()
