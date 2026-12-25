---
title: Your first detection
description: Write a threat, an objective and a rule for one real attack, link them, and see what a deploy would do.
moved:
  7-break-it-on-purpose: /docs/usage/tutorial/#6-break-a-link-on-purpose
---

# Your first detection

The [quickstart](./quickstart.md) wrote one rule. Here you write the same rule with the reason it exists: the attack it answers, and what you want to see when that attack happens. It takes about 15 minutes, and needs no Sentinel tenant.

The attack is real and common. A build pipeline holds a cloud key. Someone steals the key and uses it from their own machine to read every secret it can reach.

```mermaid
flowchart LR
  Threat["Threat<br/>Secrets read with a stolen cloud key"] --> Objective["Objective<br/>Stolen CI key in use"]
  Objective --> Rule["Rule<br/>CI key used outside CI"]
```

## 1. Create a repository

You need opentide [installed](./installation.md).

```bash
opentide setup --yes \
  --name "Tutorial Detections" \
  --org "Example Corp" \
  --platform sentinel \
  --path ./tutorial-detections

cd tutorial-detections
```

You now have three empty folders under `objects/`, one for each kind of object, and the settings under `.opentide/`.

## 2. Write the threat

A threat says what you defend against. Create `objects/threats/secrets-read-with-a-stolen-cloud-key.yaml`:

```yaml title="objects/threats/secrets-read-with-a-stolen-cloud-key.yaml"
name: Secrets read with a stolen cloud key
criticality: High
metadata:
  uuid: 00000000-0000-4000-8001-000000000001
  schema: threat::1.1
  version: 1
  created: 2026-01-01
  modified: 2026-01-02
  tlp: clear
  author: Tutorial Author
  organisation:
    uuid: 00000000-0000-4000-8000-000000000099
    name: Example Corp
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

Three fields to notice:

- `metadata.uuid` is the object's identity. The other files point at it, so you can rename this one freely.
- `mitre_attack` ties the threat to MITRE ATT&CK. T1555.006 is "Cloud Secrets Management Stores".
- `severity`, `impact`, `viability` and others take fixed values. Your editor offers them, and `opentide validate` suggests the right one when you mistype.

<Callout type="warn">
These UUIDs are easy to read on purpose. For your own objects, [`opentide new`](../cli/new.md) writes a file with a fresh one.
</Callout>

## 3. Write the objective

An objective says what you want to see when the threat happens. It lists the threats it answers, and one or more **signals**: the evidence that would show it. Create `objects/objectives/stolen-ci-key-in-use.yaml`:

```yaml title="objects/objectives/stolen-ci-key-in-use.yaml"
name: Stolen CI key in use
metadata:
  uuid: 00000000-0000-4000-8002-000000000001
  schema: objective::1.0
  version: 1
  created: 2026-01-01
  modified: 2026-01-02
  tlp: clear
  author: Tutorial Author
  organisation:
    uuid: 00000000-0000-4000-8000-000000000099
    name: Example Corp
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

Build servers use known addresses. A build key used from anywhere else is the evidence, whichever platform holds the logs.

## 4. Write the rule

A rule is what you deploy: a query, for one platform or several. Its `detection_model` names the objective it serves. Create `objects/rules/ci-key-used-outside-ci.yaml`:

```yaml title="objects/rules/ci-key-used-outside-ci.yaml"
name: CI key used outside CI
metadata:
  uuid: 00000000-0000-4000-8003-000000000001
  schema: rule::1.0
  version: 1
  created: 2026-01-01
  modified: 2026-01-02
  tlp: clear
  author: Tutorial Author
  organisation:
    uuid: 00000000-0000-4000-8000-000000000099
    name: Example Corp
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
    name: CI key used outside CI
    status: STAGING
    query: |
      AWSCloudTrail
      | where EventName == "GetSecretValue"
      | where UserIdentityUserName startswith "ci-"
      | where not(ipv4_is_in_range(SourceIpAddress, "198.51.100.0/24"))
      | summarize Reads = count() by UserIdentityUserName, SourceIpAddress
      | where Reads > 3
    scheduling:
      frequency: PT15M
      lookback: PT1H
    alert:
      title: Build key used outside the build network
    grouping:
      event: AlertPerResult
      alert:
        enabled: false
```

The query keeps reads of secrets by build users, drops those from the build network, and alerts on more than three reads from one address.

## 5. Check everything

```bash
opentide validate --strict
```

```text output-of="opentide validate --strict"
✓ 3 objects valid · 1 query · 0.1s
```

opentide checked each file, the links between them, and the KQL query. All of it ran on your machine. `--strict` also fails on warnings, as your pipeline will.

`opentide lint --strict` checks the conventions too, such as file names and missing authors.

## 6. Break a link on purpose

Change the last characters of the rule's `detection_model`, so that it names an objective that does not exist:

```yaml
detection_model: 00000000-0000-4000-8002-DEADBEEF0000
```

```bash
opentide validate
```

```text output-of="opentide validate" exit=1 state=dangling-reference
error[invalid_ref]: Unknown objective or signal reference "00000000-0000-4000-8002-DEADBEEF0000"
   ╭─▶ objects/rules/ci-key-used-outside-ci.yaml:17:18
   │
16 │ techniques: [T1555.006]
17 │ detection_model: 00000000-0000-4000-8002-DEADBEEF0000
   │                  ━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━ no object has this id
   │
   ╰─ help: opentide info objectives lists the ones that exist
```

The command exits `1`, which is what stops a broken rule in your pipeline. `opentide explain invalid_ref` tells you more about any code you meet. Put the UUID back before you go on.

## 7. See what you cover

```bash
opentide info --technique T1555.006 coverage
```

```text output-of="opentide info --technique T1555.006 coverage"
Coverage for T1555.006: 1 rule (1 own, 0 inherited)
Rules (1)
UUID                                  Name                    Platforms
------------------------------------  ----------------------  ---------
00000000-0000-4000-8003-000000000001  CI key used outside CI  sentinel
```

`own` counts the rules that list the technique themselves. `inherited` counts those that get it from their objective or threat.

## 8. See what a deploy would do

```bash
opentide deploy --platform sentinel --dry-run --strategy PREVIEW --all
```

```text output-of="opentide deploy --platform sentinel --dry-run --strategy PREVIEW --all"
Deploy plan · strategy PREVIEW · 1 platform, 0 tenants · dry run, nothing is sent

sentinel · 0 tenants
  + create or update  CI key used outside CI  …000000000001  status STAGING

Plan: 0 to create, 0 to update, 1 to create or update, 0 to disable, 0 to delete
  help: add (or uncomment) a [[tenants]] entry in .opentide/configurations/platforms/sentinel.toml
warning: sentinel has no tenants configured in .opentide/configurations/platforms/sentinel.toml, so a real deploy would stop
dry run, nothing sent
```

The rule's status is `STAGING`, so a `PREVIEW` run takes it: that is the run your pipeline makes on a pull request. The warning is right, because you have not connected a tenant yet. [Microsoft Sentinel](./platforms/sentinel.md#connect-a-tenant) shows how, and each other platform has a page like it.

## 9. Write the documentation

```bash
opentide generate docs
```

Open `docs/rules/ci-key-used-outside-ci.md`. opentide wrote a page for each object, with the query, the technique, and a diagram of the chain you built.

## Next steps

- [Everyday workflow](./workflows/detection-as-code.md): change a rule, review it, ship it.
- [Run it in CI](./workflows/ci-cd.md): the same checks on every pull request, and the deploy after the merge.
- [Object model](./concepts/object-model.md): everything a threat, an objective and a rule can say.
- [Troubleshooting](./troubleshooting.md): when a step above does not do what it says.
