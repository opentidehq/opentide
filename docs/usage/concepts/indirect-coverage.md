---
title: Indirect coverage
description: How a rule that implements a reused signal also covers the other objectives that include it, why that coverage is partial, and where it shows.
---

# Indirect coverage

A rule names one thing in `detection_model`: an objective, or one signal defined under an objective. Since `objective::1.1` an objective may also [reuse a signal](object-model.md) another objective defines, so the same signal can sit in several objectives. A rule that implements the signal then covers more than the one objective it names.

## Terms

- **Effective signals** of an objective: the signals its `objective.signals` entries name, in list order, each once. A definition counts when it is the workspace's definition of its UUID (the first one met; a later duplicate does not). A binding counts when its UUID names such a definition. A binding that names nothing, a binding on `objective::1.0` and an entry that mixes `reuse` with definition fields are left out. A UUID compares without regard to case (ASCII letters) and is never trimmed, as `opentide validate` compares it: a value with blanks around a UUID names no signal, an objective or a threat.
- **Direct** coverage: the objective the rule's `detection_model` names, or the objective that owns the signal it names.
- **S**, the signals the rule implements: the one signal it names, or every effective signal of the objective it names.
- **Indirect** coverage: every other objective whose effective signals include a signal of S.

## Direct and indirect

| The rule's `detection_model` | Direct | S |
|------------------------------|--------|---|
| An objective | that objective | its effective signals |
| A signal | the objective that defines it, scoped to that signal | that signal alone |

An indirect objective has exactly one **reason**:

| Reason | When |
|--------|------|
| `owns` | the objective defines a signal of S |
| `shares` | it defines none, and only includes (reuses) some |

If it owns one signal of S and only reuses another, the reason is `owns`. The **via-signals** of an indirect objective are every signal of S that it includes, in ascending UUID order. Indirect objectives are listed in ascending UUID order. The rules of a signal, on the pages and in the diagrams, are listed by rule name, ties by UUID.

Indirect coverage is **partial**: it is the shared signals, not the other objective's whole composition. It is never a second `detection_model`, and the walk stops at S: if A reuses a signal that B defines, and B reuses one that C defines, a rule on A covers A directly and B indirectly, and does not cover C.

ATT&CK techniques are not part of it. A rule's inherited techniques (`opentide info coverage`, the ATT&CK layer) still come from its direct objective and that objective's threats only, so a technique is never counted twice.

## Where it shows

- **`opentide info coverage`** and the MCP **`coverage`** tool: a `rule_coverage` list gives, for each rule that covers the technique, its direct objective, its `scope` and its indirect objectives with the reason, `partial: true`, the via-signals and the threats ([CLI](../../cli/info.md#indirect-coverage), [MCP](../../mcp/tools.md#coverage)). Which rules cover a technique does not change. The MCP **`graph`** tool lists the gaps these objectives and their threats are in as `objectives_indirectly_covered` and `threats_indirectly_covered`.
- **Objective pages** (`opentide generate docs`): an **Indirect coverage** section lists the rules that cover the objective this way, with the reason and the signals, and says the coverage is partial. A **Reused signals** section names the signals the objective includes and the objective that defines each.
- **Rule pages**: an **Indirect coverage** section lists the other objectives the rule covers, with the reason, the signals it covers each through and each one's threats, which are covered in part only. The rule's own objective and threats stay the direct coverage.
- **A signal's section**: *Implemented by* lists every rule that implements the signal: the rules that name it, and the rules that name an objective that includes it, the owner's and those that reuse it.
- **The coverage diagrams** draw a signal an objective reuses beside its own, its edge labelled `reuse`; a rule's diagram draws the signals it implements and, for each indirect objective, the signals it is covered through and its threats, their edges labelled `partial`.
- **The explorer** counts each covered objective once. Two objectives that reuse each other's signals are one relation each, however many signals are reused. A rule counts the objectives it covers without naming them (those that include a signal it implements, and the objective that owns the signal it names), and each of those objectives counts the rule, once.
- **MISP sharing**: an objective's `opentide-relation` values are its threats and the objectives that define the signals it reuses, never itself, each once, ascending. A binding does not change the objective's `content_hash`, which stays the SHA-256 of its document; the ledger line also keeps a fingerprint of those owners (`relations_hash`, only when there are any), so an objective is pushed again when a signal it reuses moves to another owner. Every relation value, a rule's `detection_model` and an objective's threats included, is emitted in lower case; a value that is not a UUID still fails the object.

## An example

Credential Access defines the logon signal:

```yaml
# objectives/credential-access.yaml
objective:
  signals:
    - name: Suspicious logon
      uuid: 00000000-0000-4000-8099-000000000001
      # ...
```

Exfiltration reuses it:

```yaml
# objectives/exfiltration.yaml
objective:
  signals:
    - reuse: 00000000-0000-4000-8099-000000000001
```

A rule whose `detection_model` is Credential Access covers it directly, and Exfiltration indirectly with the reason `shares`, through the logon signal. A rule on Exfiltration covers Exfiltration directly and Credential Access indirectly with the reason `owns`.
