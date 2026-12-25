---
title: Detection-as-code
description: The everyday loop for writing, checking, reviewing and shipping a detection rule.
---

# Detection-as-code

This is what you do each time you add or change a detection. If you have never built a rule, do the [tutorial](../tutorial.md) first.

## The loop

```mermaid
flowchart LR
  edit["Write"] --> check["Check"]
  check --> preview["Preview"]
  preview --> pr["Pull request"]
  pr --> merge["Merge and release"]
```

<Steps>

<Step>

### Start from a template

```bash
opentide new rule --name "CI key used outside CI" --platform sentinel --objective <objective-uuid>
```

This writes `objects/rules/ci-key-used-outside-ci.yaml` with a fresh UUID. Never copy a UUID from another object.

The new rule's status is `DESIGN`, which a pull request run does not deploy. Change it to `STAGING` when you want it previewed.

</Step>

<Step>

### Fill it in

Replace each line marked `# opentide:placeholder`. `opentide lint` lists the ones you miss.

- **`description`:** what the rule catches and why, so a reviewer can judge it.
- **`response.alert_severity`** and **`techniques`:** values from the [vocabularies](/docs/specifications/specs/vocabularies/catalog/). Techniques drive coverage reports.
- **`detection_model`:** the objective, or signal, this rule implements. A rule without one is an [orphan](../concepts/object-model.md#anti-patterns-to-avoid).

The objective should list the threat it covers under `objective.threats`.

</Step>

<Step>

### Check it

While you edit one file, check only that file:

```bash
opentide validate --file objects/rules/ci-key-used-outside-ci.yaml
```

Before you push, check everything:

```bash
opentide validate --strict
opentide lint --strict
```

`validate` also checks your queries offline. To run them against your tenant (one instance of a platform), add:

```bash
opentide validate query --platform sentinel --live
```

This needs [credentials](../configuration.md#credentials). Some platforms have no live check: see [Platforms](../concepts/platforms.md). `--uuid` and `--type` also narrow a check.

</Step>

<Step>

### Preview the deploy

```bash
opentide deploy --platform sentinel --dry-run --strategy PREVIEW --all
```

A dry run sends nothing.

</Step>

<Step>

### Open a pull request

Bump `metadata.version` if the detection logic changed. The pull request job then deploys your changed preview rules to the tenants that accept them ([CI/CD](./ci-cd.md)).

</Step>

<Step>

### Merge and release

After the merge, the default-branch job deploys your release rules. [Promotion](../concepts/statuses-and-strategies.md#promotion-on-merge) is on by default: that job first sets changed, unreleased rules to `PRODUCTION`.

<Callout type="warn">
With promotion on, merging a `DESIGN` or `STAGING` rule releases it. Turn promotion off, or keep the change out of the default branch, if it is not ready.
</Callout>

With promotion off, set `status: PRODUCTION` yourself. To retire a rule, set it to `DISABLED` or `REMOVED`.

</Step>

</Steps>

Status names come from your `deployment.toml`, so yours may differ. opentide only checks that a status exists, in any order. See [Statuses, strategies and tenants](../concepts/statuses-and-strategies.md).

## Review a pull request

1. Does `validate --strict` pass? CI enforces it.
2. Does the rule point to an objective, and the objective to a threat?
3. Do the severity and techniques make sense?
4. Is the `status` intended, and not `PRODUCTION` by accident?
5. Does the query pass the live check, where the platform has one?
6. Was `metadata.version` bumped for a logic change?

## See your coverage

```bash
opentide info coverage --technique T1555.006
opentide generate docs
opentide generate exports navigator
```

`generate docs` refreshes the wiki pages, and `navigator` writes an ATT&CK Navigator layer. After you upgrade opentide, run `opentide generate` to refresh schemas and templates.

## Work with an agent

An agent can run the same loop. Set it up once:

```bash
opentide setup mcp --cursor --yes
opentide setup skills --yes --generic
```

See [Agentic setup](./agentic-setup.md) for what it may do on its own.

## Related

- [CI/CD](./ci-cd.md)
- [Object model](../concepts/object-model.md)
- [`opentide deploy`](../../cli/deploy.md)
