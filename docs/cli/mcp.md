---
title: opentide mcp
description: Start the MCP server that lets an agent in your editor work on your detection repository.
---

# opentide mcp

`opentide mcp start` serves the [Model Context Protocol](https://modelcontextprotocol.io/) on stdin and stdout. An agent can then search your catalogue, validate objects and preview deployments.

```bash
opentide mcp start
```

You do not run this yourself: the editor or agent host starts it. To write that host configuration, run [`opentide setup mcp`](../mcp/configuration.md). The tools are listed in the [MCP reference](../mcp/tools.md).

## mcp start

The server runs until the host closes stdin. To reload it, the host starts the command again. There is no `stop` or `reload` subcommand.

- It takes no options of its own. `--repo`, `--data`, `--proxy` and `--debug` apply.
- If the host does not start it in your workspace, set `OPENTIDE_REPO_ROOT` in the host configuration ([how the root is found](./global-options.md#repository-root-resolution)).
- stdout carries only JSON-RPC, and logs go to stderr.
- `validate_query` and `run_query` with `live: true`, and `deploy_rule` with `dry_run: false`, reach your tenants.

`opentide doctor` checks that a host configuration runs the server (`mcp_config`).

## mcp

`opentide mcp` alone does not start the server. It exits `2` and names `start`.

```bash
opentide mcp
```

A terminal shows the group's help. A coding agent gets one line:

```text illustrative
error: missing command: choose from start
```

## Exit codes

| Code | When |
|------|------|
| `0` | The host closed stdin |
| `2` | `opentide mcp` without `start`, or an unknown subcommand or option |

## Protocol reference

The rest of this page is for people who write MCP clients or bridges.

### Protocol versions

The server speaks `2024-11-05`, `2025-03-26`, `2025-06-18`, `2025-11-25` and `2026-07-28`.

- `initialize` answers the version you ask for if it knows it, else `2025-11-25`.
- `2026-07-28` has no `initialize`. Call `server/discover`, and put the protocol version and client capabilities in each request's `_meta`.

<details>
<summary>Details of the 2026-07-28 revision</summary>

- The `_meta` keys are `io.modelcontextprotocol/protocolVersion` and `io.modelcontextprotocol/clientCapabilities`. A request without both, `server/discover` included, gets `-32602` naming the missing keys.
- `server/discover` answers `supportedVersions`.
- Every result carries `resultType: "complete"`. Lists and reads also carry `ttlMs` and `cacheScope`.
- A session that began with `initialize` gets none of these keys.
- `ping` is still answered with an empty result.

</details>

### Protocol errors

The server reads one JSON-RPC message per line.

| Message | Answer |
|---------|--------|
| A line that is not JSON | Nothing. The line is skipped |
| JSON that is not a JSON-RPC message, a batch included | `-32600` Invalid request, with no `id` |
| `tools/call` or `resources/read` with missing or unreadable `params` | `-32602`, with the method as `data` |
| An unknown method | `-32601`, with the method as `data` |
| A request before `initialize`, without the `_meta` keys | `-32602`. Send `initialize` first |

### Tenant requests over stdio: OPENTIDE_FETCH

The WASI build, which the VS Code extension runs, has no network sockets. There, tools that reach a tenant fail with `network_unavailable`.

Set `OPENTIDE_FETCH=stdio` and the server asks its client to make each tenant request instead.

| `OPENTIDE_FETCH` | Build | Effect |
|------------------|-------|--------|
| `stdio` | WASI (`wasm32-wasip1`) | Tenant requests are written to stdout as `opentide/fetch` requests, and answers read from stdin |
| Other or unset | WASI | Tenant tools fail with `network_unavailable` |
| Any | Native | Ignored. opentide makes the requests itself |

<Callout type="warn" title="This stream carries tenant credentials">
With `OPENTIDE_FETCH=stdio`, stdout holds `Authorization` and API-key headers, request bodies and CA bundles. Only a bridge may read it. These lines must never reach an agent, a log or an MCP client.
</Callout>

Use an existing bridge: `McpFetchBridge` in [`@opentide/wasi-host`](https://github.com/opentidehq/opentide/tree/development/packages/wasi-host). Under this setting stdout is a private stream, not an MCP transport.

<details>
<summary>What a bridge must do</summary>

- Take `opentide/fetch` lines, and the `notifications/cancelled` that withdraws one, out before anything reaches an MCP client.
- Drop a line that mentions `opentide/fetch` and cannot be read. Never forward it.
- Drop any client line that answers an id starting with `opentide-fetch-`. Otherwise an agent could answer for the tenant, and invent a deploy or query result.
- Decide on the parsed JSON, never on the text, since characters can be written as `\uXXXX`.
- Treat a message with such an id as an answer unless its `method` is a string.
- Check every element of a batch, nested ones included, and drop the whole batch if one is forged.
- Drop the response to a `tools/call` the client cancelled, which the server may still send.
- Enforce `connect_timeout_ms` and `read_timeout_ms`. The WASI build has no clock to time out a wait.

</details>

<details>
<summary>Message format, ids, waiting and cancellation</summary>

Each request is a JSON-RPC line with method `opentide/fetch` and the [params `opentide serve` sends](./serve.md#tenant-requests-the-client-makes-opentidefetch). `run` is the `tools/call` request id as text. Answer with a line carrying the same `id`, in the form `serve` accepts.

```json illustrative
{"jsonrpc":"2.0","id":"opentide-fetch-0123456789abcdef0123456789abcdef-1","method":"opentide/fetch","params":{"run":"2","platform":"elastic","tenant":"soc","method":"POST","url":"https://es.example.com/_query","headers":[["content-type","application/json"]],"body":"eyJxdWVyeSI6Ii4uLiJ9","connect_timeout_ms":120000,"read_timeout_ms":120000,"tls":{"verify":true,"ca_bundles":[]},"proxy":null}}
{"jsonrpc":"2.0","id":"opentide-fetch-0123456789abcdef0123456789abcdef-1","result":{"status":200,"headers":[["content-type","application/json"]],"body":"eyJ2YWx1ZXMiOltdfQ==","elapsed_ms":120}}
```

- **Ids** are `opentide-fetch-<token>-N`. The token is 128 random bits per process and appears only on stdout. An answer to an id the server did not ask is dropped.
- **While a call waits**, other messages from the client (`ping` included) are answered after the call returns.
- **Cancellation:** `notifications/cancelled` for the running `tools/call` withdraws its pending request and ends the call. A call that is computing runs to its end.
- **Withdrawal:** the server sends `notifications/cancelled` with `requestId` set to its request's id. A late answer is dropped.
- **No answer:** if you close stdin with a request open, the call fails and the server exits.

</details>

## Related

- [MCP server](../mcp/index.md)
- [MCP tools](../mcp/tools.md)
- [MCP configuration](../mcp/configuration.md)
