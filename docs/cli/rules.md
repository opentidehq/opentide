---
title: opentide rules
description: Find detection rules that have no review date, or an old one.
---

# opentide rules

`opentide rules unreviewed` lists the rules that need a review. It only reads: it does not validate, deploy or change them.

## List rules to review

```bash
opentide rules unreviewed
opentide rules unreviewed --older-than 90d
opentide --json rules unreviewed --older-than 12h
```

A rule is listed for one of these reasons:

| `reason` | The rule |
|----------|----------|
| `schema` | Is `rule::1.0`, which cannot record a review |
| `absent` | Is `rule::1.1` with no `metadata.reviewed` |
| `stale` | Is `rule::1.1` with a review older than the window |

The command reads every `.yaml` and `.yml` file under `objects/rules/`, subfolders included.

## Set the window

`--older-than` defaults to `90d`. It also takes hours (`12h`), minutes (`30m`) or a bare number of days.

A review exactly one window old is still fresh. A date without a time means midnight UTC.

A window that is not positive, or not recognised, exits `2` with `usage_invalid_value`. Otherwise the command exits `0`, even when it lists rules.

With `--json`, you get `evaluated_at`, `window`, `count` and `rules`, each with `path`, `schema`, `reason` and `reviewed`.

## Record a review

Set `metadata.reviewed` on the rule when a person reviews it. No command fills it in.

A `rule::1.0` rule cannot hold the field. Change its `metadata.schema` to `rule::1.1` first. See [Schema revision](../usage/concepts/schema-revision.md).

## Related

- [`opentide validate`](./validate.md)
- [Schema revision](../usage/concepts/schema-revision.md)
