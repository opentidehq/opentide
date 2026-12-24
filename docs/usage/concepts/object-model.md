---
title: Object model
description: Threat vectors, detection objectives, and MDR rules — what each is for, how they chain, and how to author them.
---

# Object model

opentide organises detection content into three object families under `objects/`. Together they answer three questions: **what do we defend against?** (threat), **what are we trying to detect?** (objective), and **how do we detect it?** (rule).

| Object | Answers | Directory | Schema | Acronym |
|--------|---------|-----------|--------|---------|
| **Threat** | What do we defend against? | `objects/threats/` | `threat::1.1` | TVM — Threat Vector Model |
| **Objective** | What are we trying to detect? | `objects/objectives/` | `objective::1.0`, `objective::1.1` | DOM — Detection Objective Model |
| **Rule** | How do we detect it, on which platform? | `objects/rules/` | `rule::1.0` | MDR — Managed Detection Rule |

Every object is a YAML file with a top-level `name` and a shared `metadata` block. The normative field lists live in the [specifications](/docs/specifications/); this page is the working author's tour.

## The shared metadata block

```yaml
metadata:
  uuid: 00000000-0000-4000-8003-000000000001  # stable identity — references use this
  schema: rule::1.0                            # structural revision (selects the model)
  version: 1                                   # instance content version (semver-ish)
  created: 2026-01-01
  modified: 2026-01-02
  tlp: clear                                   # sharing sensitivity
```

`uuid` is the identity that never changes — cross-object links use it, so you can rename or move files freely. `schema` vs `version` trips people up; see [Schema revision](./schema-revision.md).

## A worked example: one chain

The clearest way to understand the model is to read one full chain — a threat, an objective that covers it, and a rule that implements that objective. These mirror the conformance [fixtures](https://github.com/opentidehq/specifications/blob/main/fixtures/valid).

### 1. Threat — what we defend against

```yaml
name: Simulated Actor
criticality: High
metadata:
  uuid: 00000000-0000-4000-8001-000000000001
  schema: threat::1.1
  version: 1
  created: 2026-01-01
  modified: 2026-01-02
  tlp: clear
threat:
  description: Simulated threat actor for credential access
  severity: Substantial incident
  impact:
    - Data Breach
  leverage:
    - Information Gathering
  viability: Likely
  terrain: Endpoint workstations and user devices.
  surface:
    - OS::Windows::Desktop
  mitre_attack:
    - T1059
  actors:
    - name: att&ck::G0006
  # cve:                    # optional; CIRCL Vulnerability-Lookup (CVE, GHSA, GCVE)
  #   - CVE-2024-3094
```

`threat.impact` and `threat.leverage` are non-empty lists of vocabulary names, one name per item. A scalar string or a `;`-joined string is invalid.

Optional `threat.actors` entries are objects. `name` is a scoped key from the bundled actors vocabulary (`att&ck::G0006`, or a MISP cluster ID). Optional `sighting` and `references` sit on the same object — not a bare string list.

Optional `threat.chaining` entries link this threat to another with a `vector` (its UUID), a `relation` and an optional `description`. A relation is written `<stage>::<relation>`, as every staged vocabulary is: `sequence::precedes` (the other threat follows this one) or `sequence::succeeds` (it comes before), `atomicity::implemented` / `atomicity::implements`, `support::enabled` / `support::enabling`, `support::synergize`. The bare relation (`precedes`) is accepted as a shorthand, and `validate` suggests the scoped one. A link written at either end is one link in the [Chains view](../../cli/tui.md#chains) and in the diagrams.

```yaml
threat:
  chaining:
    - vector: 00000000-0000-4000-8001-000000000002
      relation: sequence::precedes
      description: Credential access comes before lateral movement
```

`preceeds`, the spelling of `sequence::precedes` that `threat::1.0` writes, was a misspelling. `threat::1.0` still accepts it, with a [deprecation warning](../../cli/diagnostics.md#chaining_relation_deprecated); `threat::1.1` does not ([`chaining_relation_unknown`](../../cli/diagnostics.md#chaining_relation_unknown)). See [Schema revision](./schema-revision.md).

### 2. Objective — what we want to detect

The objective references the threat by UUID under `objective.threats`, and declares the **signals** that satisfy the goal.

```yaml
name: Credential Access Objective
metadata:
  uuid: 00000000-0000-4000-8002-000000000001
  schema: objective::1.0
  version: 1
  created: 2026-01-01
  modified: 2026-01-02
  tlp: clear
objective:
  priority: High
  type: Threat
  description: Detect credential access techniques
  composition:
    strategy: Combined
    description: Compose signals for credential access detection
  threats:
    - 00000000-0000-4000-8001-000000000001   # ← the threat above
  signals:
    - name: Suspicious logon signal
      uuid: 00000000-0000-4000-8099-000000000001
      description: Suspicious authentication activity
      severity: Medium
      methodology: Statistical
      entities: [Host::Hostname]
      data:
        availability: Complete
        requirements: Security event logs
```

#### Reusing a signal: `objective::1.1`

`objective::1.1` is `objective::1.0` plus one shape of signal entry. Each entry of `objective.signals` is either a **definition** (the signal above, unchanged) or a **binding**, which reuses a signal that another objective defines:

```yaml
name: Lateral Movement Objective
metadata:
  uuid: 00000000-0000-4000-8002-000000000002
  schema: objective::1.1
  version: 1
  created: 2026-01-01
  modified: 2026-01-02
  tlp: amber
objective:
  priority: High
  type: Threat
  description: Detect lateral movement that reuses credential-access evidence
  composition:
    strategy: Combined
    description: Compose movement signals with the shared logon signal
  signals:
    - reuse: 00000000-0000-4000-8099-000000000001   # defined on the objective above
    - name: Remote service logon
      uuid: 00000000-0000-4000-8099-000000000002
      description: A new service logon on a second host
      severity: High
      methodology: Statistical
      entities: [Host::Hostname]
      data:
        availability: Complete
        requirements: Security event logs
```

- A binding is `reuse` alone: the UUID of a signal definition (a UUID v4). It has no name, description, severity or data of its own; they are the definition's.
- An entry is one or the other. `reuse` together with any definition field (`name`, `uuid`, `description`, `severity`, `methodology`, `entities`, `data`, `effort`, `detectors`, `examples`, `parent`) is [`signal_entry_mixed`](../../cli/diagnostics.md), and so is an entry with neither `reuse` nor a definition field. A `reuse` that is not a UUID v4 is [`invalid_uuid`](../../cli/diagnostics.md).
- A binding is valid only on `objective::1.1`. On an `objective::1.0` document it is [`binding_requires_1_1`](../../cli/diagnostics.md); set `metadata.schema` to `objective::1.1`, or write the signal out as a definition.
- Definitions and bindings may interleave, and the list order is the composition order. A list of bindings alone is valid.
- Moving a definition-only objective to `objective::1.1` changes `metadata.schema` and nothing else. A definition whose `uuid` is not a UUID v4, which `objective::1.0` never checked, is then [`invalid_uuid`](../../cli/diagnostics.md). `objective::1.0` is not deprecated.

`opentide validate` resolves a binding against every signal definition in the workspace, in every scope: a run narrowed with `--file`, `--uuid` or `--type` still sees the whole workspace, and the codes are reported on the objective that binds. The signal library is the first definition of each UUID, in the order threats, objectives, rules, then file paths. Every UUID compares without regard to case (RFC 0011; ASCII letters, so `x-É` and `x-é` are two UUIDs) and none is ever trimmed, so a quoted value with blanks around a UUID names nothing: a `reuse` finds its definition, and a `detection_model`, an `objective.threats` entry or a `threat.chaining[].vector` finds its object, in any case; reports, links and the documentation use the object's own UUID, and the UUIDs a finding reports are lower case. A binding gets at most one code, the first that applies:

- [`binding_requires_1_1`](../../cli/diagnostics.md), [`signal_entry_mixed`](../../cli/diagnostics.md) and [`invalid_uuid`](../../cli/diagnostics.md), above.
- [`invalid_ref`](../../cli/diagnostics.md): the UUID is not a signal definition in the workspace. It is found nowhere, or its first use is an objective, a rule, a threat or an earlier definition. A definition's `parent` on `objective::1.1` must be a definition too.
- [`self_signal`](../../cli/diagnostics.md): the objective defines the UUID itself.
- [`duplicate_signal`](../../cli/diagnostics.md): an earlier binding of the objective names it.
- [`signal_tlp`](../../cli/diagnostics.md): the objective's `metadata.tlp` is less restrictive than the owner's (`clear < green < amber < amber+strict < red`). A binding may not widen distribution.

A signal definition's `uuid` is an identifier like `metadata.uuid`: a second use of it is [`duplicate_id`](../../cli/diagnostics.md) on the later one, and only the first is in the library. A binding that resolves counts toward the one-signal minimum and toward the objective's effective signals, whatever code it gets. One that does not resolve does not count and is still an error. Raising an owner's TLP, or deleting a definition, can make an objective that binds it invalid without touching that objective: a full `opentide validate` reports it there. Coverage, the generated pages and the explorer read bindings too: a rule that implements a reused signal also covers the objectives that include it ([Indirect coverage](indirect-coverage.md)).

### 3. Rule — how we detect it

The rule references what it implements by UUID via `detection_model`: the whole objective, or one signal defined under it. It carries one configuration block per platform it deploys to.

```yaml
name: Sentinel KQL Rule
metadata:
  uuid: 00000000-0000-4000-8003-000000000001
  schema: rule::1.0
  version: 1
  created: 2026-01-01
  modified: 2026-01-02
  tlp: clear
description: Detects credential access via suspicious process creation
status: STAGING
severity: High
techniques: [T1059]
detection_model: 00000000-0000-4000-8002-000000000001   # ← the objective above
response:
  alert_severity: High
configurations:
  sentinel:
    enabled: true
    name: Sentinel KQL Rule
    status: STAGING
    query: |
      SecurityEvent
      | where EventID == 4688
      | take 1
    scheduling:
      frequency: PT1H
      lookback: PT2H
    alert:
      title: Sentinel KQL Rule
      suppression: false
    grouping:
      event: SingleAlert
      alert:
        enabled: false
```

## Chaining

Objects reference each other by UUID. References point **rule → objective → threat**; detection **coverage** flows the other way.

```mermaid
flowchart LR
  subgraph refs [References point this way]
    direction LR
    Rule -->|detection_model| Objective
    Objective -->|objective.threats| Threat
  end
  Threat -. "is covered by" .-> Objective
  Objective -. "is implemented by" .-> Rule
```

Inspect the graph without reading YAML by hand:

```bash
opentide info                      # summary of objects and their links
opentide --json info --technique T1059 coverage   # coverage for one ATT&CK technique
```

```python
# MCP equivalent
get_chaining(uuid="00000000-0000-4000-8002-000000000001")
```

Cross-object reference and chaining checks run as part of full [validation](../../cli/validate.md).

### Anti-patterns to avoid

<Callout type="warn">
The validator catches these, but designing against them keeps your graph healthy.
</Callout>

- **Orphan rule** — a rule whose `detection_model` points at no existing objective (or omits it when your policy requires one). It deploys, but nobody can say what threat it addresses.
- **Dangling reference** — an `objective.threats` UUID that no threat file defines. Usually a typo or a deleted object.
- **Duplicate UUID** — two objects sharing a UUID. Uniqueness is enforced; regenerate UUIDs, never hand-copy them.
- **Circular chain** — a threat whose `chaining` links to itself, which `validate` refuses. A link holds `vector`, `relation` and an optional `description`: `validate` refuses a key one or two letters away from `vector` or `relation` (`vectr`) and suggests the right one, and warns about a link missing `vector` or `relation` and about any other key, which opentide does not read. Keep the references a DAG: threat ← objective ← rule.
- **Coverage island** — a threat that no objective covers. Valid, but it is a visible gap in your coverage report — often intentional, sometimes a to-do.

## Typed Python access

The same objects are available programmatically through a [`Workspace`](../../sdk/workspace.md), each as its row of the catalogue (UUID, name, path, techniques, platforms):

```python
from opentide import Workspace

ws = Workspace.open(".")
rules = {row["uuid"]: row for row in ws.rules()}
rule = rules["00000000-0000-4000-8003-000000000001"]
objectives = ws.objectives()
threats = ws.threats()
```

Rules loaded through the registry expose delegation methods: `validate()`, `validate_query(platform)`, `deploy()`, and `document()`. See [SDK models](../../sdk/models.md).

## Generated artifacts

After `opentide generate`:

| Artifact | Location |
|----------|----------|
| JSON Schema | `.opentide/schemas/{family}.{major}.{minor}.schema.json` |
| Template | `.opentide/templates/{family}.{major}.{minor}.template.yaml` |
| IDE router | `.opentide/schemas/opentide.schema.json` |

## Further reading

- [Schema revision](./schema-revision.md) — `metadata.schema` vs `metadata.version`.
- [Platform block schemas](./platforms.md#platform-block-schemas) — links to the field specs, which list every required and optional key.
- [Tutorial](../tutorial.md) — author this exact chain yourself, end to end.
- Normative specs: [Threat](/docs/specifications/specs/objects/threat-1.0/) · [Objective](/docs/specifications/specs/objects/objective-1.0/) · [Rule](/docs/specifications/specs/objects/rule-1.0/) · [Metadata](/docs/specifications/specs/metadata/).
