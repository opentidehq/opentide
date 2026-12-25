---
title: Indirect coverage
description: Understand why a rule can partly cover objectives it does not name, and where opentide shows it.
---

# Indirect coverage

A rule names one objective, or one signal, in `detection_model`. Since a signal can be [reused](object-model.md#reusing-a-signal-objective11) by other objectives, the rule partly covers those too.

## An example

Credential Access defines a logon signal:

```yaml title="objectives/credential-access.yaml"
objective:
  signals:
    - name: Suspicious logon
      uuid: 00000000-0000-4000-8099-000000000001
      # ...
```

Exfiltration reuses it:

```yaml title="objectives/exfiltration.yaml"
objective:
  signals:
    - reuse: 00000000-0000-4000-8099-000000000001
```

| The rule's `detection_model` | Covers directly | Covers indirectly |
|------------------------------|-----------------|-------------------|
| Credential Access | Credential Access | Exfiltration, reason `shares` |
| Exfiltration | Exfiltration | Credential Access, reason `owns` |

## Direct and indirect

**Direct** coverage is the objective the rule names, or the objective that defines the signal it names.

**Indirect** coverage is every other objective that includes one of the signals the rule implements:

- A rule that names a signal implements that signal alone.
- A rule that names an objective implements all of its signals, its own and reused.

Each indirect objective has one reason:

| Reason | The objective |
|--------|---------------|
| `owns` | Defines one of the rule's signals |
| `shares` | Only reuses some of them |

Indirect coverage is **partial**: it covers the shared signals, not the whole objective.

- It goes one step only. If A reuses a signal of B, and B one of C, a rule on A covers B indirectly and not C.
- It adds no ATT&CK techniques. A rule's inherited techniques come from its direct objective and that objective's threats.
- It is never a second `detection_model`.

## Where you see it

| Place | What it shows |
|-------|---------------|
| [`opentide info coverage`](../../cli/info.md#indirect-coverage), MCP [`coverage`](../../mcp/tools.md#coverage) | `rule_coverage`: each rule's direct objective, `scope` and indirect objectives |
| MCP [`graph`](../../mcp/tools.md#graph) | `objectives_indirectly_covered` and `threats_indirectly_covered` |
| Objective pages from `generate docs` | **Indirect coverage** (the rules) and **Reused signals** sections |
| Rule pages | **Indirect coverage**: other objectives, the signals and their threats |
| A signal's section | **Implemented by**: every rule that implements it |
| Coverage diagrams | Reused signals, with edges labelled `reuse` or `partial` |

`rule_coverage` entries for indirect objectives carry the reason, `partial: true`, the shared signals (`via`) and the threats. Which rules cover a technique does not change.

<details>
<summary>Exact matching rules</summary>

An objective's effective signals are the signals its `objective.signals` list names, each once, in list order.

- A definition counts when it is the first one with its UUID in the workspace.
- A reuse counts when its UUID names such a definition.
- A reuse that names nothing, one on `objective::1.0`, or an entry mixing `reuse` with definition fields, is left out.
- UUIDs compare without regard to case and are never trimmed, as in `opentide validate`.

Indirect objectives and their `via` signals are listed in ascending UUID order. A signal's rules are listed by name, then UUID.

The explorer counts each covered objective once, and each objective counts the rule once.

</details>

<details>
<summary>How sharing to MISP treats reused signals</summary>

An objective's `opentide-relation` values are its threats and the objectives that define the signals it reuses. They are never itself, and are listed once each, ascending.

A reuse does not change the objective's `content_hash`, the SHA-256 of its document. The ledger also keeps a `relations_hash` of the owners, so the objective is pushed again when a reused signal moves.

Every relation value is sent in lower case. A value that is not a UUID fails the object.

</details>

## Related

- [Object model](object-model.md)
- [`opentide info`](../../cli/info.md)
- [MCP tools](../../mcp/tools.md#coverage)
