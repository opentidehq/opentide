---
title: Glossary
description: Each opentide word, in a line or two.
---

# Glossary

## Objects

**Object**
: One YAML file under `objects/`: a threat, an objective or a rule. See [Object model](./object-model.md).

**Threat**
: What you defend against. Also called a threat vector model, or TVM.

**Objective**
: What you want to see when a threat happens. Also called a detection objective model, or DOM.

**Rule**
: A detection you can deploy, with one block for each platform. Also called a managed detection rule, or MDR.

**Platform block**
: The part of a rule under `configurations.<platform>`: its query and settings for that platform.

**Signal**
: One piece of evidence inside an objective, such as "secrets read from outside CI".

**Chaining**
: The links between objects. A rule names its objective, an objective names its threats, and a threat can name the next one.

**Coverage**
: The rules that answer a threat or an ATT&CK technique. `opentide info` shows it.

**Vocabulary**
: The fixed list of values a field accepts, such as severities or techniques. See the [catalogue](/docs/specifications/specs/vocabularies/catalog/).

**TLP (Traffic Light Protocol)**
: Who an object may be shared with, on `metadata.tlp`.

**Schema revision (`metadata.schema`)**
: The format a file follows, such as `rule::1.0`. See [Schema revision](./schema-revision.md).

**Instance version (`metadata.version`)**
: The version of an object's content. You raise it.

## Deploying

**Platform**
: A security product opentide deploys to, such as Splunk or CrowdStrike. See [Platforms](./platforms.md).

**Tenant**
: One instance of a platform: a workspace, an organisation or a console. You list them in `.opentide/configurations/platforms/`.

**Status**
: The `status` of a platform block, such as `STAGING`. Your settings map each status to a strategy.

**Strategy**
: What a deploy does with a rule: `PREVIEW` (staging), `RELEASE` (production), `UNIVERSAL` (both), `INERT` (nothing), `DISABLEMENT` or `DELETION`. See [Statuses, strategies and tenants](./statuses-and-strategies.md).

**Promotion**
: The change of a rule's status when it merges, from staging to `PRODUCTION`.

**Dry run**
: A deploy that shows its plan and sends nothing.

**Marker**
: A line with the rule's UUID that opentide writes into what it deploys, to find the rule again.

**Deployment state**
: The files that remember which id each platform gave to each rule. See [Deployment state](./deployment-state.md).

**Drift**
: A difference between a tenant and the repository, usually an edit in the console. See [`opentide drift`](../../cli/drift.md).

**Exclusion**
: Expected matches that a rule leaves out, with a reason, an owner and an end date. See [Exclusions](./exclusions.md).

**Backtest**
: A run of a rule over past data, to count the alerts it would have raised. See [Alert budgets](./alert-budgets.md).

**Alert budget**
: The number of alerts a rule may raise a day.

## Checking

**Offline check**
: opentide reads the query itself, on your machine.

**Live check**
: opentide asks the tenant whether the query is right.

**Diagnostic code**
: The name of a finding, such as `invalid_ref`. `opentide explain <code>` describes it.

**Visibility**
: `visibility.toml`: the logs you have, and the detectors that already cover parts of your environment. See [the datasets a log source fills](../configuration.md#the-datasets-a-log-source-fills).

**Log source**
: One dataset in `visibility.toml`: a KQL table, a Splunk sourcetype or an Elastic index pattern.

## Tools

**Generate**
: `opentide generate` writes the schemas, templates, snippets, exports and documentation pages.

**Workspace**
: A detection repository. In the [SDK](../../sdk/index.md), the object that opens one.

**MCP (Model Context Protocol)**
: How AI agents call opentide's tools. See [MCP](../../mcp/index.md).

**Language server**
: The part of opentide that checks files in your editor as you type. See [`opentide lsp`](../../cli/lsp.md).
