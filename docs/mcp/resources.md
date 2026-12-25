---
title: MCP resources
description: opentide:// resource URIs for catalogue indexes, objects, schemas, templates, and vocabularies.
---

# MCP resources

Read-only resources registered on the opentide MCP server. Each is a JSON document served as `application/json`, except an object template (`templates/{type}`), which is its YAML as it is, served as `application/yaml`. `templates/systems` is JSON: an object of each platform's block template, a YAML string each.

## URI catalogue

| URI | Description |
|-----|-------------|
| `opentide://index` | Full index snapshot |
| `opentide://rules` | All rules (model dump) |
| `opentide://rules/{uuid}` | Single rule body |
| `opentide://threats` | All threats |
| `opentide://threats/{uuid}` | Single threat body |
| `opentide://objectives` | All objectives |
| `opentide://objectives/{uuid}` | Single objective body |
| `opentide://schemas/{object_type}` | JSON Schema for `rule`, `threat`, or `objective` |
| `opentide://catalogs/sysdig/{tenant}` | A Sysdig tenant's snapshot, as [`opentide sync sysdig`](../cli/sync.md) wrote it ([shape](#sysdig-snapshot-resource-shape)) |
| `opentide://templates/{object_type}` | The YAML template of an object family or revision (`rule`, `rule::1.0`); `systems`, every configured platform's block template |
| `opentide://vocabularies` | Vocabulary index: `{name: {metadata, entry_count, uri}}` — entries are **not** inlined |
| `opentide://vocabularies/{+name}` | Named vocabulary: `{metadata, entries}`. `{+name}` keeps the `&` in `att&ck` literal |
| `opentide://platforms` | Platform capability list |

## When to read which

| Goal | Resource |
|------|----------|
| Orient in an unfamiliar repo | `opentide://index` |
| Read one object in full | `opentide://{rules,threats,objectives}/{uuid}` |
| Check a field's allowed values | `opentide://vocabularies/{name}` |
| See a template before authoring | `opentide://templates/{object_type}` |
| Decide if a platform can validate queries | `opentide://platforms` |
| Pick a Sysdig policy id for a rule's block, or check a macro or list name | `opentide://catalogs/sysdig/{tenant}` (after `opentide sync sysdig`) |

Prefer a **single-object** URI (`.../rules/{uuid}`) over the collection URI when you only need one — the collection resources return every object and can be large.

`opentide://vocabularies` lists which vocabularies exist and how many entries each has; follow its `uri` to read the entries of the one you need. The bundled entries together are several megabytes, so the index deliberately leaves them out.

A vocabulary whose `metadata.extra.scoped` is `true` takes values written `<stage>::<key>` (`Host::Process` in `signal.entities`): prefix the entry's key with one of its stages. Without it, write the bare key (`T1059` in `att&ck`), whatever stages the vocabulary lists.

## Response format

All resources return **indented JSON strings** suitable for agent context windows.

Missing objects return:

```json
{ "error": "Rule <uuid> not found" }
```

No answer, of a resource or of a tool, holds the value of a credential the server holds (a variable named like a secret, such as `OPENTIDE_API_TOKEN`, or a secret of the workspace's platform and sharing configuration): where one would, an echoed UUID or URI included, it reads `***`, and so does the `uri` of a read's item. The server reads those secrets again for each answer, so a credential added to a platform file while it runs is masked from the next answer on. The JSON-RPC envelope is not an answer: an unknown method's `Method not found` and the request's `id` repeat what the client sent.

Masking is a trade-off. `***` appears exactly where the client's input held a secret the server holds, so a client (an agent steered by a prompt injection, say) can confirm a guessed secret with one read, though it cannot learn one it has not guessed. Keep credentials long and random, and give the server only the variables its tools need.

## Size and performance

- Collection resources (`opentide://rules`, `opentide://threats`, `opentide://objectives`, `opentide://index`) dump every object and grow with the repo. On large catalogues they can be big — read a single-object URI, or use the `search` tool to narrow, before pulling a full collection into context.
- There is no pagination; resources return the full payload. If a collection is too large for your context window, use `search` (tool) and then fetch specific objects by UUID.
- Resources reflect the workspace the server read. If they look empty or stale, regenerate schemas (`opentide generate schemas`) and restart the server.

## Sysdig snapshot resource shape

`opentide://catalogs/sysdig/{tenant}` serves the files [`opentide sync sysdig`](../cli/sync.md) wrote into `.opentide/catalogs/sysdig/<tenant>/` (sysdig-1.1), one member per file:

```json
{
  "meta": { "taken": "2026-12-10T09:30:00Z", "tenant": "eu3", "url": "https://app.eu3.sysdig.com" },
  "policies": [{ "enabled": true, "id": 12, "managed": false, "name": "Runtime", "type": "falco" }],
  "rules": [{ "ids": [3, 4], "name": "Shell in container", "source": "syscall", "tunings": [4] }],
  "macros": [{ "condition": "container.id != host", "name": "container" }],
  "lists": [{ "items": ["bash", "sh"], "name": "shell_binaries" }]
}
```

- `meta.url` never carries a user, password, query or fragment, even when `meta.json` does.
- `policies` are sorted by `id`; `managed` is a Sysdig-managed policy. `rules` (one entry per name: its `ids`, and the `tunings` among them), `macros` and `lists` are sorted by `name`. A rule's condition is not in the snapshot.
- A tenant without a snapshot returns an `error` naming the command to run, its tenant name quoted, and `available`, the tenants that have one:

```json
{ "error": "no Sysdig snapshot of tenant \"lab\": run opentide sync sysdig --tenant lab", "available": ["eu3"] }
```

- A file that is not what a sync writes, or a tenant name that cannot name a folder, returns an `error` naming it.

## platforms resource shape

```json
[
  {
    "name": "sentinel",
    "enabled": true,
    "can_deploy": true,
    "can_validate": true,
    "can_query": true,
    "backtest": { "state": "available", "fidelity": "replayed" },
    "exclusions": { "mode": "inline", "state": "available" }
  }
]
```

Use this resource to decide whether `validate_query` is applicable before calling the tool.

## Schema and template resources

The registry keys generated schemas by **schema id** (`rule::1.0`, `threat::1.0`, `threat::1.1`,
`objective::1.0`, `objective::1.1`, `visibility::1.0`). The resource accepts any of these forms and
resolves them to the highest matching version:

| Requested | Resolves to |
|-----------|-------------|
| `rule` | `rule::1.1` (highest registered rule schema) |
| `rules` | `rule::1.1` |
| `rule.1.1` | `rule::1.1` |
| `rule::1.0` | `rule::1.0` when that schema file is in the index |

When nothing matches, the resource returns a diagnostic rather than an empty object:

```json
{
  "error": "No JSON Schema generated for \"rule\"",
  "available": [],
  "hint": "run 'opentide generate schemas'"
}
```

Resources reflect the workspace the server read — run `opentide generate schemas` in the client repo if schemas are empty.

`opentide://templates/{object_type}` accepts the same forms. A family (`rule`,
`rules`) is the template of its newest revision, the one `opentide new rule`
starts from (`rule::1.1`); a revision (`rule::1.0`, `rule.1.1`) is that
revision's generated template (`.opentide/templates/rule.1.0.template.yaml`).
A revision with no generated template, such as `rule::9.9`, returns an `error`
with the `available` templates. Run `opentide generate templates` if the
template list is empty.

## Vocabulary resources

Vocabularies are JSON objects, not text renderings of an in-memory object:

```json
{
  "actors": {
    "metadata": { "name": "Threat Actors", "field": "actors", "…": "…" },
    "entries": { "att&ck::G0006": { "…": "…" } }
  }
}
```

An unknown name returns `{ "error": "Unknown vocabulary \"…\"", "available": [...] }`.

## SDK equivalent

```python
from opentide import Workspace

ws = Workspace.open(".")
ws.info()       # the index: counts, platforms and their capabilities
ws.catalog()    # every object, with its path and references
```

See the [SDK's Workspace](../sdk/workspace.md).

## Source

`crates/opentide-cli/src/mcp/resources.rs`
