---
title: How opentide works
description: From a file in your repository to an alert on your platform, step by step.
---

# How opentide works

Your detections are YAML files in a Git repository. opentide checks them, sends them to your security platforms, and tells you when a platform no longer holds what the repository says.

```mermaid
flowchart LR
  write["Write"] --> check["Check"]
  check --> review["Review"]
  review --> deploy["Deploy"]
  deploy --> watch["Watch"]
  watch --> write
```

## Three kinds of file

| File | The question it answers | Example |
|------|-------------------------|---------|
| **Threat** | What do we defend against? | Secrets read with a stolen cloud key |
| **Objective** | What do we want to see? | A build key used by someone who is not the build |
| **Rule** | How do we see it, on which platform? | A KQL query for Microsoft Sentinel |

A rule names its objective, and an objective names its threats. That is how opentide can tell you which threats have no rule, and why a rule exists. You can start with rules alone and add the rest later. See the [object model](./concepts/object-model.md).

## The steps

### Write

[`opentide new`](../cli/new.md) starts a file for you. Your editor completes field names and shows mistakes as you type, in the YAML and in the query inside it. An agent can write the file too: it gets the same checks through the [CLI or the MCP server](./workflows/agentic-setup.md).

### Check

[`opentide validate`](../cli/validate.md) reads every file, the links between them and every query. It understands each platform's query language, so a typo in a KQL or SPL query fails on your machine, before a tenant sees it. With credentials, it can also ask the tenant itself.

[`opentide backtest`](../cli/backtest.md) goes further: it runs a rule over past data and counts the alerts it would have raised.

### Review

A change is a pull request. The [pipeline](./workflows/ci-cd.md) that `opentide setup ci` writes runs the checks, and deploys the rule to a staging tenant. A person reads the result and merges.

### Deploy

After the merge, the pipeline runs [`opentide deploy`](../cli/deploy.md) for production. A rule's **status** decides where it goes: with the default settings, a `STAGING` rule deploys from pull requests, and a merge promotes it to `PRODUCTION`. See [statuses, strategies and tenants](./concepts/statuses-and-strategies.md).

### Watch

[`opentide drift`](../cli/drift.md) compares each tenant with the repository, every night if you want. It reports a rule that someone edited or deleted in the console.

## What opentide does not do

- It does not store or search your logs. Your platforms do.
- It does not need a server. It runs on your machine and in your CI.
- It never merges a change.

## Next steps

- [Quickstart](./quickstart.md): try it in five minutes.
- [Your first detection](./tutorial.md): write all three files for one attack.
- [Why opentide](./why-opentide.md): the problems it is made for.
