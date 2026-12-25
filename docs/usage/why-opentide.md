---
title: Why opentide
description: The problems opentide solves for a detection team, and when you do not need it.
---

# Why opentide

A few rules on one platform are easy to look after in its console. Hundreds of rules on several platforms are not.

| What goes wrong | What opentide does |
|-----------------|--------------------|
| Nobody knows why a rule exists | A rule names its [objective, and the objective its threats](./concepts/object-model.md) |
| Nobody knows what is missing | [`opentide info`](../cli/info.md) shows the rules behind each ATT&CK technique, and the gaps |
| The same idea is written again for each platform | One file holds the rule, with a block for each platform |
| A broken query is found in production | [`opentide validate`](../cli/validate.md) reads the query before the merge |
| A new rule floods the SOC | [`opentide backtest`](./concepts/alert-budgets.md) counts its alerts over past data first |
| Someone edits a rule in the console | [`opentide drift`](../cli/drift.md) can report it every night |
| An exception stays for ever | An [exclusion](./concepts/exclusions.md) has a reason, an owner and an end date |
| An agent writes rules nobody can trust | An agent gets the same checks as a person, through the [CLI](../cli/index.md) or [MCP](../mcp/index.md) |

## Where people stand

Attackers automate, so detection has to move at machine speed. It cannot when every step waits for a person. opentide is built to take people out of the path of a change without taking them out of charge of it.

| | Who moves a change along | What a person does |
|---|---|---|
| **In the loop** | A person, at every step | Approves each draft, check and deploy. Work waits until they get to it |
| **opentide today** | Agents, checks and the pipeline, up to the merge and after it | Reviews and merges the pull request |
| **Above the loop**, where opentide is going | Agents, checks and the pipeline, end to end | Sets the limits a change has to stay within, and decides on the exceptions |

**What runs without a person today**, with the pipeline [`opentide setup ci`](./workflows/ci-cd.md) writes:

- On every pull request: `validate --strict`, `lint --strict`, the live query check, a [backtest against the alert budget](./concepts/alert-budgets.md) and the staging deploy, each on the platforms and tenants that support it.
- After the merge: the production deploy, which [reads each rule back](../cli/deploy-results.md#verification) and reports a tenant that does not hold what was sent.
- Every night, with `--drift`: a [comparison of the tenants with the repository](./workflows/ci-cd-nightly.md#nightly-drift), which reports the rules someone changed in the console.

**What waits for a person today** is the merge. Your repository's branch protection and environments decide who approves it.

**What has to come first.** A person can step out of a decision only when a check can make it. [Exclusions](./concepts/exclusions.md) carry an owner and an end date, so a tuning expires instead of staying for ever. [Query contracts](/docs/specifications/rfcs/0040-query-contracts/), which prove what a rule's query catches, have not shipped yet. Until then opentide never merges a change by itself.

## What you can count on

- **The format is public.** The [specifications](/docs/specifications/) say what each field means. opentide implements them.
- **A check that does not exist says so.** When a platform cannot check a query, you read `supported: false`, never a pass.
- **The same input gives the same files.** `opentide generate` is safe to run again, and its output is safe to commit.
- **Git holds the history.** opentide needs no server and no database.

## When you do not need it

- You have a handful of rules on one platform, and its console works for you.
- You want a hosted product with ready-made detections. opentide is a tool you run on your own content.

## Next steps

- [Quickstart](./quickstart.md): try it in five minutes.
- [How opentide works](./how-it-works.md): the steps from a file to an alert.
