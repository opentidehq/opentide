---
title: Object model
description: What a threat, an objective and a rule hold, and how they point at each other.
moved:
  reusing-a-signal-objective11: /docs/usage/concepts/reusing-signals/
  typed-python-access: /docs/sdk/workspace/
  generated-artifacts: /docs/cli/generate/
---

# Object model

Your detections are three kinds of YAML file, called objects. Each one answers a question.

| Object | The question | Folder |
|--------|--------------|--------|
| **Threat** | What do we defend against? | `objects/threats/` |
| **Objective** | What do we want to see? | `objects/objectives/` |
| **Rule** | How do we see it, on which platform? | `objects/rules/` |

## How they connect

Objects point at each other by UUID. A rule names its objective, and an objective names its threats.

```mermaid
flowchart LR
  Rule -->|detection_model| Objective
  Objective -->|objective.threats| Threat
```

Follow the arrows back and you get coverage: which rules answer this threat, and which threats have none.

```bash
opentide info
opentide info --technique T1555.006 coverage
```

A rule works without an objective, so you can start with rules and add the rest later. What you lose is the reason the rule exists.

## What every object has

```yaml
name: CI key used outside CI
metadata:
  uuid: 00000000-0000-4000-8003-000000000001
  schema: rule::1.0
  version: 1
  created: 2026-01-01
  modified: 2026-01-02
  tlp: clear
```

| Field | What it means |
|-------|---------------|
| `uuid` | The object's identity. It never changes, so you can rename or move the file |
| `schema` | The format the file follows. It decides which fields are allowed |
| `version` | The version of your content. Raise it when the meaning changes |
| `tlp` | Who you may share it with: `clear`, `green`, `amber`, `amber+strict` or `red` |

`schema` and `version` are easy to mix up: [Schema revision](./schema-revision.md) explains the difference.

## Threat

```yaml title="objects/threats/secrets-read-with-a-stolen-cloud-key.yaml"
name: Secrets read with a stolen cloud key
criticality: High
metadata:
  # as above, with schema: threat::1.1
threat:
  description: |
    Someone holding a leaked access key asks AWS Secrets Manager
    for every secret that key can read.
  severity: Significant incident
  impact:
    - Data Breach
  leverage:
    - Information Disclosure
  viability: Very Likely
  terrain: A long-lived key that can read secrets
  surface:
    - Cloud::AWS::Security::Secrets Manager
  mitre_attack:
    - T1555.006
```

- `impact`, `leverage`, `surface` and `mitre_attack` are lists: one value a line.
- `terrain` is what the attacker needs to find in place.
- `actors` is optional. Each entry has a `name` such as `att&ck::G0006`, and can have a `sighting` and `references`.
- `cve` is optional: a list of vulnerability ids.

### Link one threat to the next

Attacks come in steps. `chaining` links a threat to another one:

```yaml
threat:
  chaining:
    - vector: 00000000-0000-4000-8001-000000000002
      relation: sequence::precedes
      description: The stolen secrets open the database
```

| Relation | Meaning |
|----------|---------|
| `sequence::precedes`, `sequence::succeeds` | The other threat comes after this one, or before it |
| `atomicity::implemented`, `atomicity::implements` | One is a concrete form of the other |
| `support::enabled`, `support::enabling` | One makes the other possible |
| `support::synergize` | They are stronger together |

Write the link in one of the two files. The [Chains view](../../cli/tui.md#chains) and the diagrams show it from both ends.

`threat::1.0` spelled the first relation `preceeds`. Use `threat::1.1` and `precedes`.

## Objective

```yaml title="objects/objectives/stolen-ci-key-in-use.yaml"
name: Stolen CI key in use
metadata:
  # as above, with schema: objective::1.0
objective:
  priority: High
  type: Threat
  description: See a build key used by someone who is not the build.
  composition:
    strategy: Independent
    description: One signal is enough. Build keys are only used from the build network.
  threats:
    - 00000000-0000-4000-8001-000000000001
  signals:
    - name: Secrets read from outside CI
      uuid: 00000000-0000-4000-8099-000000000001
      description: A build key reads secrets from an address the build never uses.
      severity: High
      methodology: Behavioural
      entities:
        - Cloud::Account
        - Network::IP Address
      data:
        availability: Complete
        requirements: CloudTrail management events
```

A **signal** is one piece of evidence. `composition` says how the signals work together. Each signal has its own UUID, so a rule can point at one signal instead of the whole objective.

Two objectives can share a signal: see [Reusing signals](./reusing-signals.md).

## Rule

```yaml title="objects/rules/ci-key-used-outside-ci.yaml"
name: CI key used outside CI
metadata:
  # as above, with schema: rule::1.0
description: A key that belongs to the build reads secrets from outside the build network.
status: STAGING
severity: High
techniques: [T1555.006]
detection_model: 00000000-0000-4000-8002-000000000001
response:
  alert_severity: High
configurations:
  sentinel:
    enabled: true
    status: STAGING
    query: |
      AWSCloudTrail
      | where EventName == "GetSecretValue"
      # the rest of the query, and the Sentinel settings
```

- `detection_model` is the UUID of the objective, or of one of its signals.
- `configurations` has one block for each platform the rule deploys to. Each [platform's page](./platforms.md) shows its fields.
- `status` in a block decides which run deploys it, and where: see [Statuses, strategies and tenants](./statuses-and-strategies.md).

The [tutorial](../tutorial.md) has all three files in full.

## Anti-patterns to avoid

| Mistake | What happens |
|---------|--------------|
| A UUID copied from another file | `duplicate_id`. Let [`opentide new`](../../cli/new.md) write it |
| A reference to an object that was deleted or mistyped | `invalid_ref` |
| A threat chained to itself | `validate` refuses it |
| A rule with no objective | It deploys, but nobody can say which threat it answers |
| A threat that no objective names | It is valid, and a gap in your coverage |

## Related

- [Your first detection](../tutorial.md)
- [Schema revision](./schema-revision.md)
- [Glossary](./glossary.md)
- The full field lists: [threat](/docs/specifications/specs/objects/threat-1.0/), [objective](/docs/specifications/specs/objects/objective-1.0/), [rule](/docs/specifications/specs/objects/rule-1.0/), [metadata](/docs/specifications/specs/metadata/)
