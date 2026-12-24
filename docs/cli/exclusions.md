---
title: opentide exclusions
description: Deploy again what an expiry changed, warn the owners before an exclusion ends, and remove the expired ones.
---

# opentide exclusions

[Exclusions](../usage/concepts/platforms.md#exclusions) end by date, and a date changes no file. `opentide exclusions hygiene` compares what each tenant holds with the entries that apply today, and the nightly job [`setup ci --exclusions`](../usage/workflows/ci-cd.md#nightly-exclusions) writes runs it.

```bash
opentide exclusions hygiene
opentide exclusions hygiene --rearm
opentide exclusions hygiene --remove-expired
opentide --json exclusions hygiene --rearm --format markdown --output opentide-reports/exclusions.md
```

A (rule, platform, tenant) is **stale** when the record in `.opentide/states/exclusions/` differs from the entries that apply today: a recorded name that no longer applies, an applicable name not recorded, or an entry whose `match`, `raw` or `let` changed. Only rules a `RELEASE` deploy reaches, on tenants that accept `RELEASE`, are deployed again.

| Option | Purpose |
|--------|---------|
| `--rearm` | Deploy every stale target, as the next `RELEASE` deploy would: a narrowed deploy from the checkout's tip. It never creates, deletes or promotes a rule. A rule or tenant it cannot bring up to date is `left` or `failed` |
| `--allow-bulk` | With `--rearm`, deploy more rules than [`max_changed_rules`](../usage/configuration.md) allows. For the first run after an upgrade, when no record exists yet. Without `--rearm` it is a usage error |
| `--remove-expired` | Delete the expired entries from the rule files and from `exclusions.toml`, leaving the rest of each file as written. It commits nothing |
| `--format` | `text` (the default), `markdown` or `json`, as `drift` |
| `--output` | Write the report to a file |

Without `--rearm` and `--remove-expired` the command only reports, and reads no tenant.

## The report

`targets` lists each stale (rule, platform, tenant) with its `differences` (`added`, `removed`, `changed`) and its `result`: `stale` (not deployed, without `--rearm`), `rearmed`, `failed` (with the `error`) or `left`. `expiring` (entries within `warn_before`), `over_lifetime` (further away than `max_lifetime` allows) and `expired` are grouped by `owner`. `open_issue` says whether anything needs a person. `removed` lists the entries `--remove-expired` took out, by file.

## The clean-up branch

The nightly job writes the branch `opentide/exclusions-expired` again each run, from the default branch's tip. It marks its commits with the trailer `Opentide-Exclusions-Hygiene: clean-up` and its own committer. When the branch holds any other commit (a renewal you made on it, a merge of the default branch, an amended or rebased clean-up commit), the job does not push to it and does not close its pull request: it warns in its log and comments on the pull request, or, with none open, on the exclusions issue (GitHub and GitLab). Merge the branch, or delete it to have the job write it again. A branch kept after a squash merge of your commits counts too: delete it.

## Exit codes

| Exit | Status | When |
|------|--------|------|
| `0` | `passed` | No target is stale, or every one was deployed again |
| `1` | `stale` | Without `--rearm`: at least one target is stale (`exclusions_stale`) |
| `1` | `rearm_failed` | At least one target is `failed` or `left` (`exclusions_rearm_failed`). The report is written |
| `2` | `error` | Usage, configuration, or an unreadable record (`exclusions_record_unreadable`). Nothing is deployed |

A rule deployed before opentide 1.6 has no record, so its exclusions are stale until its next deploy. The first `--rearm` deploys them all, and `max_changed_rules` may refuse it: run `opentide exclusions hygiene --rearm --allow-bulk` once by hand.
