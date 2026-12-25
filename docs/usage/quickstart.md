---
title: Quickstart
description: Install opentide, write one detection rule, check it, and see what a deploy would do, in five minutes.
---

# Quickstart

You need Python 3.11 or later. You do not need a SIEM account: everything here runs on your machine.

<Steps>

<Step>

### Install opentide

```bash
pip install opentide
```

[Installation](./installation.md) has the other ways, such as uv, npm and Windows.

</Step>

<Step>

### Create a repository

Your detections are files in a folder, usually a Git repository.

```bash
opentide setup --yes \
  --name "My detections" \
  --platform sentinel \
  --path my-detections
cd my-detections
```

This example uses Microsoft Sentinel. Any [platform](./concepts/platforms.md) works the same way.

</Step>

<Step>

### Write a rule

A cloud key that belongs to your build should only be used by your build. This rule alerts when someone reads secrets with it from another address. Save it as `objects/rules/ci-key-used-outside-ci.yaml`:

```yaml title="objects/rules/ci-key-used-outside-ci.yaml"
name: CI key used outside CI
metadata:
  uuid: 00000000-0000-4000-8003-000000000001
  schema: rule::1.0
  version: 1
  created: 2026-01-01
  modified: 2026-01-02
  tlp: clear
description: A key that belongs to the build reads secrets from outside the build network.
status: STAGING
severity: High
techniques: [T1555.006]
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

The top describes the detection. The `sentinel` block is what Sentinel gets. A rule can hold a block for each platform you use.

</Step>

<Step>

### Check it

```bash
opentide validate
```

```text output-of="opentide validate" state=quickstart
✓ 1 object valid · 1 query · 0.1s
```

Now misspell something. Change `startswith` to `startwith` and run it again:

```text output-of="opentide validate" state=quickstart-typo exit=1
error[kql_parse_error]: KQL syntax error: unexpected input after the query; expected `|`, `+`, `-`, `*`, `/`, `%`, `and`, or `or`
   ╭─▶ objects/rules/ci-key-used-outside-ci.yaml:23:36
   │
22 │       | where EventName == "GetSecretValue"
23 │       | where UserIdentityUserName startwith "ci-"
   │                                    ━━━━━━━━━
   │
   ╰─ help: the KQL reference: https://learn.microsoft.com/kusto/query/
```

opentide reads the query language itself, so it finds the mistake before Sentinel does. The command exits `1`, which stops a pipeline. Change it back.

</Step>

<Step>

### See what a deploy would do

```bash
opentide deploy --platform sentinel --dry-run --strategy PREVIEW --all
```

```text output-of="opentide deploy --platform sentinel --dry-run --strategy PREVIEW --all" state=quickstart
Deploy plan · strategy PREVIEW · 1 platform, 0 tenants · dry run, nothing is sent

sentinel · 0 tenants
  + create or update  CI key used outside CI  …000000000001  status STAGING
```

It also warns that you have no tenant yet. A tenant is one instance of a platform, such as your Sentinel workspace. [Connect a tenant](./platforms/sentinel.md#connect-a-tenant) when you want to deploy for real.

</Step>

</Steps>

## Next steps

<Cards>
  <Card title="Your first detection" href="./tutorial.md" description="Add the threat and the objective behind this rule, in 15 minutes." />
  <Card title="How opentide works" href="./how-it-works.md" description="What happens between a file in your repository and an alert." />
  <Card title="Set up your repository" href="./repository-setup.md" description="Your platforms, your pipeline, your editor and your agent." />
  <Card title="Your platform" href="./concepts/platforms.md" description="How to connect it and write rules for it." />
</Cards>
