---
title: opentide serve
description: Run many commands in one warm process from an editor, over JSON-RPC on stdin and stdout.
---

# opentide serve

You only need this if you build an editor integration. The VS Code extension uses it for the commands it runs on every save and click.

```bash
opentide serve
```

Each `run` request answers like `opentide --json <command>`, without starting a new process. The workspace stays loaded between read-only runs.

The editor owns the process. It ends on `exit` or when stdin closes, cancelling the running command. stdout carries only the protocol, and logs go to stderr. `--repo`, `--data`, `--proxy` and `--debug` given to `serve` are the defaults of every run.

## The protocol

JSON-RPC 2.0, one message per line.

| Message | Kind | Params | Result |
|---------|------|--------|--------|
| `initialize` | Request | `{}` | `{protocol: 1, version, commands_digest}` |
| `run` | Request | `{argv: string[], cwd?: string, env?: {name: string}}` | `{document: object, exit_code: number}` |
| `invalidate` | Notification | `{paths: string[]}`, absolute | None |
| `progress` | Notification to the client | `{id, event}` | None |
| `$/cancelRequest` | Notification | `{id}` | The cancelled `run` answers with exit code `130` |
| `shutdown` | Request | None | `null` |
| `exit` | Notification | None | Running and queued runs answer `130`, then the process exits `0` |
| `opentide/fetch` | Request to the client, [if asked for](#tenant-requests-the-client-makes-opentidefetch) | One tenant request | The tenant's answer, or an error |

```json illustrative
{"jsonrpc":"2.0","id":1,"method":"initialize","params":{}}
{"jsonrpc":"2.0","id":1,"result":{"protocol":1,"version":"<version>","commands_digest":"4fe0…"}}
{"jsonrpc":"2.0","id":2,"method":"run","params":{"argv":["validate","--file","objects/rules/lsass.yaml"],"cwd":"/work/detections"}}
{"jsonrpc":"2.0","method":"progress","params":{"id":2,"event":{"event":"progress","step":"objects","done":1,"total":1}}}
{"jsonrpc":"2.0","id":2,"result":{"document":{"ok":true,"command":"validate","exit_code":0,"…":"…"},"exit_code":0}}
```

`commands_digest` changes when the command tree does, so you can cache `opentide --json commands`. It is the SHA-256 of that document without `duration_ms`, with sorted keys and no spaces.

## Run a command

`argv` is what follows `opentide`, without `--json`: `["validate", "--file", "objects/rules/x.yaml"]`.

- `document` is the [envelope](./json-output.md#the-envelope) and keys the command would print. Only timings differ.
- A command that prints text, such as `--help`, returns it under `text`.
- A failed command is still a result, with its document and non-zero `exit_code`.
- A command that would prompt exits `2` with `usage_needs_input`.
- `serve`, `mcp start`, `lsp start` and `tui` cannot run here. They exit `2` with `usage_error`.
- A crash answers `failure.code` [`internal`](./diagnostics.md#internal) with `failure.crash_log`, and the server keeps serving.
- A run reads an empty stdin. Pass a query in `argv` or `--query-file`, since `query -` exits `2`.

### Protocol errors

| Code | When |
|------|------|
| `-32700` | A line is not JSON |
| `-32600` | A message has no `method` |
| `-32601` | Unknown method |
| `-32602` | `run` has no `argv`, or `cwd` or `env` has the wrong type |

`NaN`, a lone surrogate or nesting deeper than 128 levels is a parse error. Request ids are compared as written, so `1.0` is not `1`.

### Which workspace a run uses

The first of these wins:

1. `--repo` in `argv`.
2. `cwd`.
3. `OPENTIDE_REPO_ROOT` in `env`.
4. The server's own `--repo`, `OPENTIDE_REPO_ROOT` or working directory.

So one server serves every folder of a multi-root window. Each run gets the server's environment plus its `env`.

## Order, caching and invalidate

Requests run one at a time, in order. `$/cancelRequest` acts at once, even during a run.

`validate`, `lint`, `info`, `explain` and `commands` (without `--fix`) keep the workspace loaded. Before reusing it, a run re-reads files that changed in the object, schema, template and configuration folders. Any command that may write drops what was kept.

Send `invalidate` after changing a file outside those folders, such as one a configuration points to. It takes effect before the next run.

## Cancel

`$/cancelRequest {id}` stops the run as Ctrl-C would. Its cleanup runs, and it answers exit code `130` with `failure.code` [`interrupted`](./diagnostics.md#interrupted). A run waiting on a tenant stops when that call returns.

Cancelling a queued run answers `130` without running it. Cancelling a finished or unknown id does nothing.

`SIGTERM` and `SIGHUP` cancel everything and exit with 128 plus the signal number (`143` for `SIGTERM`). A second signal ends the process at once. They stop the server even if it was started ignoring them.

## Progress

A run's [progress events](./json-output.md#progress-events) arrive as `progress` notifications with the run's `id`. They are not written to stderr. A run that reuses a loaded workspace sends them when it answers.

## Tenant requests the client makes: opentide/fetch

Your client can send the tenant requests itself, so its proxy settings and certificate store apply. The WASI build of opentide, used in VS Code's WASI host, can only work this way.

Ask at `initialize` with `{"capabilities": {"fetch": true}}`. The answer confirms it, and each tenant request then arrives as a request from the server.

```json illustrative
{"jsonrpc":"2.0","id":"h1","method":"opentide/fetch","params":{"run":"2","platform":"microsoft_defender","tenant":"lab","method":"POST","url":"https://login.microsoftonline.com/<tenant>/oauth2/v2.0/token","headers":[["content-type","application/x-www-form-urlencoded"]],"body":"Y2xpZW50X2lkPS4uLg==","connect_timeout_ms":30000,"read_timeout_ms":30000,"tls":{"verify":true,"ca_bundles":[]},"proxy":null}}
{"jsonrpc":"2.0","id":"h1","result":{"status":200,"headers":[["content-type","application/json"]],"url":"https://login.microsoftonline.com/<tenant>/oauth2/v2.0/token","body":"eyJhY2Nlc3NfdG9rZW4iOi4uLn0=","elapsed_ms":182}}
```

The package [`@opentide/wasi-host`](https://github.com/opentidehq/opentide/tree/development/packages/wasi-host) does this with Node's HTTP stack.

| Request field | Meaning |
|---------------|---------|
| `id` | A string (`"h1"`, `"h2"`), so it never collides with yours |
| `run` | The `run` request this belongs to |
| `headers` | In order. A name may repeat |
| `body` | Base64, or `null` |
| `connect_timeout_ms` | Limit to open the connection, TLS and proxy tunnel included |
| `read_timeout_ms` | Limit for each wait for the answer |
| `tls` | `verify` is the tenant's `ssl`. `ca_bundles` holds PEM text of its CA bundle and of `SSL_CERT_FILE`, `REQUESTS_CA_BUNDLE`, `CURL_CA_BUNDLE` |
| `proxy` | The proxy URL to use, or `null` to go direct |

Reply with `status`, `headers`, the final `url` after redirects, `body` in base64 and optionally `elapsed_ms`.

### When you have no answer

Reply with a JSON-RPC error whose `data.kind` says why:

| `data.kind` | When | What the run reports |
|-------------|------|----------------------|
| `connect` | Refused, DNS, TLS, proxy or connect timeout | The tenant cannot be reached. Retried by the platform's retry policy |
| `timeout` | Connected, but no answer in time | The tenant did not answer in time |
| `aborted` | The server withdrew the request | The run is interrupted |
| `unreachable` | The request could not be sent, such as a bad URL or header | The tenant cannot be reached |
| `answer` | The answer could not be read | The answer could not be read |

A cancelled run withdraws its pending request with `$/cancelRequest`. With no reply, the server times out after both limits plus 5 seconds.

### What goes through your client

In the WASI build, every HTTP request goes through `opentide/fetch`:

- Tenant calls of `query`, `validate query --live`, `deploy`, `share` and `generate extract`.
- CVE lookups, `doctor`'s check for a newer release, and `setup skills` downloads.

Without the capability, the WASI build fails such commands with `this command needs the network; run the opentide CLI`.

The WASI build also skips `doctor`'s proxy check, and cannot run platforms from Python plugins.

## Related

- [JSON output](./json-output.md)
- [Language server](./lsp.md)
- [MCP server](../mcp/index.md)
