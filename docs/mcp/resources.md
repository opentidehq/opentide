---
title: MCP resources
description: Look up the opentide:// addresses an agent can read, and what each returns.
---

# MCP resources

Resources are read-only documents that your agent reads by address. They give it whole objects, schemas, templates and vocabularies.

## Addresses

| Address | What it returns |
|---------|-----------------|
| `opentide://index` | A snapshot of the whole index. Start here in a new repository |
| `opentide://rules`, `opentide://rules/{uuid}` | All rules, or one |
| `opentide://threats`, `opentide://threats/{uuid}` | All threats, or one |
| `opentide://objectives`, `opentide://objectives/{uuid}` | All objectives, or one |
| `opentide://schemas/{object_type}` | The JSON Schema of `rule`, `threat` or `objective` |
| `opentide://templates/{object_type}` | The YAML template to start a new object from |
| `opentide://vocabularies` | The list of vocabularies |
| `opentide://vocabularies/{+name}` | One vocabulary: the allowed values of a field |
| `opentide://platforms` | What each platform can do |
| `opentide://catalogs/sysdig/{tenant}` | A Sysdig tenant's snapshot, after `opentide sync sysdig` |

Every answer is indented JSON, except an object template, which is its YAML (`application/yaml`).

## Keep answers small

Collections return every object, and there are no pages. In a large repository, use the [`search`](./tools.md#search) tool, then read one object by UUID.

## Schemas and templates

These forms work for both:

| You ask for | You get |
|-------------|---------|
| `rule` or `rules` | The newest rule revision (`rule::1.1`) |
| `rule::1.0` or `rule.1.0` | That revision |
| `systems` (templates only) | A JSON object with each configured platform's block template |

If nothing matches, the answer says what is available:

```json
{
  "error": "No JSON Schema generated for \"rule\"",
  "available": [],
  "hint": "run 'opentide generate schemas'"
}
```

Run `opentide generate schemas` or `opentide generate templates` in your repository when a list is empty. A template for an unknown revision, such as `rule::9.9`, returns an `error` with the `available` ones.

## Vocabularies

`opentide://vocabularies` lists `{name: {metadata, entry_count, uri}}`, without the entries, which are several megabytes together. Read the `uri` of the one you need:

```json
{
  "actors": {
    "metadata": { "name": "Threat Actors", "field": "actors", "…": "…" },
    "entries": { "att&ck::G0006": { "…": "…" } }
  }
}
```

- When `metadata.extra.scoped` is `true`, write values as `<stage>::<key>`, such as `Host::Process`, using one of the entry's stages.
- Otherwise write the bare key, such as `T1059` in `att&ck`.
- An unknown name returns `{ "error": "Unknown vocabulary …", "available": [...] }`.

## Platforms

`opentide://platforms` lists each platform and what it supports. Read it before calling `validate_query`:

```json
[
  {
    "name": "sentinel",
    "enabled": true,
    "can_deploy": true,
    "can_validate": true,
    "can_query": true,
    "backtest": { "state": "available", "fidelity": "replayed" },
    "exclusions": { "mode": "inline", "state": "available" },
    "maturity": "stable"
  }
]
```

## Sysdig snapshot resource shape

`opentide://catalogs/sysdig/{tenant}` returns what [`opentide sync sysdig`](../cli/sync.md) saved. Use it to pick a policy id, or check a macro or list name:

```json
{
  "meta": { "taken": "2026-12-10T09:30:00Z", "tenant": "eu3", "url": "https://app.eu3.sysdig.com" },
  "policies": [{ "enabled": true, "id": 12, "managed": false, "name": "Runtime", "type": "falco" }],
  "rules": [{ "ids": [3, 4], "name": "Shell in container", "source": "syscall", "tunings": [4] }],
  "macros": [{ "condition": "container.id != host", "name": "container" }],
  "lists": [{ "items": ["bash", "sh"], "name": "shell_binaries" }]
}
```

- `meta.url` never carries a user, password, query or fragment.
- `policies` are sorted by `id`. `managed` means Sysdig manages the policy.
- `rules`, `macros` and `lists` are sorted by `name`. A rule entry lists its `ids` and which are `tunings`, not its condition.

A tenant without a snapshot returns the command to run, and the tenants that have one:

```json
{ "error": "no Sysdig snapshot of tenant \"lab\": run opentide sync sysdig --tenant lab", "available": ["eu3"] }
```

A file the sync did not write, or a tenant name that cannot name a folder, also returns an `error`.

## Errors and masked secrets

A missing object returns `{ "error": "Rule <uuid> not found" }`.

No answer, from a resource or a tool, holds a credential the server holds. It reads `***` instead, even inside an echoed UUID or URI.

<Callout type="warn" title="Give the server only the secrets it needs">
Because a masked value appears where a secret matched, an agent steered by a prompt injection could confirm a guessed secret. It cannot learn one it has not guessed. Use long random credentials, and set only the variables the tools need.
</Callout>

<details>
<summary>What counts as a secret</summary>

A variable named like a secret, such as `OPENTIDE_API_TOKEN`, or a secret in the workspace's platform or sharing configuration. The server reads them again for each answer.

The JSON-RPC envelope is not masked: an unknown method's `Method not found` and the request's `id` repeat what the client sent.

</details>

## The same data from Python

```python
from opentide import Workspace

ws = Workspace.open(".")
ws.info()
ws.catalog()
```

`info()` gives the index, and `catalog()` every object with its path and references. See the [SDK](../sdk/workspace.md#read-the-catalogue-and-coverage).

## Related

- [Tools](./tools.md)
- [Configuration](./configuration.md)
