---
title: "Design: opentide hygiene"
description: How opentide hygiene compares each tenant with the repository, why it is safe and correct, what each platform's read-back returns, and the rollout.
---

# Design: `opentide hygiene`

**Conclusion.** `opentide hygiene` reports drift between the repository and each tenant, read-only,
on a nightly schedule. A rule is **in sync exactly when the next `opentide deploy` would send it
nothing**. That definition is not new: every deploy already reads a rule before writing it and skips
the write when the tenant holds what it would send (#1711). Hygiene reuses that comparison. It does
not invent a second one, so hygiene and deploy cannot disagree about whether a rule drifted.

This release ships the command, the JSON and Markdown reports, the nightly CI on GitHub, GitLab and
Azure, and read-backs for Sentinel, Elastic and Datadog. The other eleven platforms report
`unsupported`, never a pass. Their read endpoints, field mappings and pitfalls are below, so each one
is a scoped follow-up.

## 1. The problem: what we send is not what we read back

The dry run compiles the exact body a deploy sends. A naive drift check would `GET` the rule and
compare the two bodies as JSON. That check reports drift on every rule of every tenant, because
the platform's answer differs from the request in predictable ways:

| Difference | Example | Treatment |
|---|---|---|
| Fields the server writes | ARM `etag`, `systemData`, `lastModifiedUtc`; Kibana `id`, `revision`, `updated_at`, `created_by`; Datadog `creationAuthorId`, `version` | ignored (`Profile.server`) |
| Defaults filled in | Sentinel `triggerThreshold: 0`, `groupByEntities: []`; Kibana `exceptions_list: []`, `max_signals: 100`; Datadog `hasExtendedTitle: false` | a missing expected field equals the platform's default (`Profile.default`) |
| Durations in another form | ARM answers `PT1H` for `PT01H00M00S`, and `P1D` or `PT24H` for one day; Kibana `interval: 5m` | compared in seconds (`Profile.durations`) |
| Numbers | `5` and `5.0` | compared by value |
| Lists the platform sorts | Datadog `tags` | compared as sets (`Profile.sets`) |
| Whitespace | trailing newline on a query edited in a console | trimmed at the end (`Profile.trim_end`) |
| Fields we do not own | Datadog `filters`, `thirdPartyCases` | only the owned top-level keys are compared (`Profile.owned`) |
| Fields we send but never read back the same way | Kibana `PRESERVED_FIELDS` (`exceptions_list`, `actions`) | taken from the remote before comparing, as the deploy does (`elastic::replaced`) |
| Values known only when sending | `<send-time:…>`, `<tenant-read:…>`, `<tenant:…>` in a dry run | never compared |

Each platform's profile is a constant beside its deploy (`sentinel::DRIFT`, `elastic::DRIFT`,
`datadog::DRIFT`), and each has a **parity test** with that deploy's own unchanged check.
For every held variant (unchanged, a field changed, a stale value, a raised threshold, a missing
field, an extra field), `deploy_says_unchanged(held) == drift::diff(expected, held).is_empty()`.
If the two ever disagree the test fails, so a change to the deploy's comparison cannot leave hygiene
behind.

## 2. Architecture

```
repository ──► opentide_compile::dry_run::run (PREVIEW + RELEASE, all, keep deprecated)
                 │ changes[]: uuid, name, platform, tenant, status, action
                 │ payloads[platform][]: bodies[tenant] / api_request.body
                 ▼
             Expected { platform, tenant, uuid, action, body }
                 │ remote id: plan::state_id (tenant-assigned ids) or the uuid
                 ▼
  per (platform, tenant):  deploy_connection(..., Resolve::Required) ──► Auditor::audit
                 │ GET the rule (read-only)                       (Sentinel, Elastic, Datadog)
                 ▼
             Audit::of(expect, expected, held, profile) ─► drift::diff
                 ▼
             Finding { state, differences[], reason } ─► summary · JSON · Markdown · exit code
```

| Piece | Where |
|---|---|
| Diff engine: `Profile`, `Difference { path, kind, expected, observed }`, `diff()` | `crates/opentide-connectors/src/drift.rs` |
| `Auditor` trait, `AuditRequest { rule_id, expect, disabled, body }`, `Audit`, `AuditState`; `Platform::auditor()` defaults to `None` | `crates/opentide-connectors/src/connector.rs` |
| Read-backs | `sentinel.rs`, `elastic.rs`, `datadog.rs` (`impl Auditor`) |
| Command | `crates/opentide-cli/src/commands/hygiene.rs`, `hygiene/markdown.rs` |
| CI | `crates/opentide-compile/src/ci/templates/hygiene-{github,azure}.yml.j2`, the `hygiene` job in `gitlab-ci.yml.j2`; `setup ci --hygiene` |

Tenant access reuses `deploy_connection` and the runtime that `doctor --live` uses: each read is
cancellable with Ctrl-C, and the connectors' retry, proxy and TLS settings apply unchanged.

## 3. States and exit codes

| State | Meaning | Counts as drift |
|---|---|:-:|
| `in_sync` | The next deploy would send nothing | |
| `drifted` | Present, but a compared field differs (including `enabled`) | ✅ |
| `missing` | Expected present, absent on the tenant | ✅ |
| `lingering` | Status `REMOVED` (expected absent), still present | ✅ |
| `not_deployed` | A tenant-assigned-id platform with no recorded id | ✅ |
| `unreadable` | The tenant answered but refused the read, or sent something unreadable | |
| `not_reached` | Credential unset, network failure | |
| `unsupported` | No read-back for the platform | |

Exit `1` with `drift_found` on drift (`--allow-drift`: `0`, status `issues`); exit `1` with
`hygiene_incomplete` when nothing drifted but some rules could not be read; `0` `skipped` when
nothing could be compared; `0` `passed` otherwise; `2` on usage errors. An unread rule is never
reported as in sync, and the Markdown title says "N rules could not be read".

## 4. Safety

- **Read-only by construction.** The `Auditor` trait has one method, `audit`, and every implementation
  calls only the connector's `GET`. The CI job holds `contents: read` and `issues: write`, nothing
  else, and never runs `deploy`.
- **Production credentials, narrow use.** The GitHub job uses `environment: production`, so the
  environment's protection rules and secrets apply; it maps only the enabled platforms' variables,
  as the deploy jobs do.
- **No secrets in reports.** `Profile.secrets` lists fields that are never printed. Values are cut
  at 240 characters. Hygiene reports differences, not whole bodies.
- **Issues are public to the repository.** A private repository's issue is as visible as its code.
  Rule names and queries already live there, so the report adds no new exposure. Still to do:
  redact the ARM resource id (it carries the subscription id) and PII fields such as Kibana
  `created_by` and Datadog `creator` before they can appear (Phase 2).
- **GitLab schedules.** Before this change, a schedule on the default branch ran the whole pipeline,
  `deploy_production` included, because `workflow:rules` admits every default-branch pipeline.
  With `--hygiene` every job except `hygiene` starts with a schedule `never` rule. **Recommendation:
  emit that guard always, not only with `--hygiene`.**
- **One issue, not one a night.** The Markdown starts with `<!-- opentide-hygiene -->`, and the
  GitHub job finds the open issue labelled `opentide-hygiene`. It edits that issue and comments
  when drift persists, and closes it on a clean run. Bodies above 60 000 characters are cut, under
  GitHub's 65 536 limit.

## 5. Per-platform read-back research

| Platform | Read endpoint | Ownership marker | Notes for its auditor |
|---|---|---|---|
| `sentinel` ✅ | ARM `GET …/alertRules/{uuid}` | none (the uuid is the name) | durations in seconds; `arm_default`; ordered lists |
| `microsoft_defender` | Graph beta `GET /security/rules/detectionRules/{id}` | `opentide-` id prefix | `status: autoDisabled` is a drift of its own; the update never clears `recommendedActions` (a deploy bug); tactics as sets |
| `splunk` | `GET saved/searches/<name>` (Atom) | description line `opentide rule <uuid>` | booleans `1/true`; **`holds` ignores a hand-disabled search** (a deploy bug): check `disabled` even when not sent |
| `sentinel_one` | `GET /web/api/v2.1/cloud-detection/rules?ids=` | none | ids about 1.9e18: never parse them as floats |
| `crowdstrike` | `GET /correlation-rules/entities/rules/v1?ids=` | `comment` prefix | PATCH strips nulls, so stale tactics and techniques stay (a deploy bug) |
| `harfanglab` | `SigmaRule/{uuid}/`; YARA by name | none | YARA is created without an id but deleted by uuid; `yara()` ignores status |
| `carbon_black_cloud` | watchlist, report, IOC (three objects) | report title | N+1 reads; cache per run; IOC order is not drift |
| `elastic` ✅ | `GET /api/detection_engine/rules?rule_id=` | tags | per space; `revision`, `updated_by` as evidence; `required_fields` may gain `ecs` (unverified) |
| `sysdig` | `get_rule` + policies | none | disabled means in no enabled policy; never write (version lock) |
| `bitdefender` | `getCustomRulesList` `type: 1`, paged | `opentide:<uuid>` tag | `type` defaults to 2 (exclusions); 50 YARA rules a tenant |
| `graylog` | `GET /api/events/definitions/{id}` | `opentide.<uuid>` tag (7.2+) | notification aliases resolve per tenant: compile with the tenant |
| `exabeam` | `GET /correlation-rules/v2/rules/{id}` | description line | `autoDisabled`; 100 req/min: use the shared pacer, prefer the list |
| `google_secops` | rule + RuleDeployment | none | compare the latest revision only; never `revisionId` |
| `datadog` ✅ | `GET /api/v2/security_monitoring/rules/{id}` | `opentide_uuid:` tag | only `OWNED` keys; tags as a set; 429 with `X-RateLimit-Reset` |

The Python plugin API would gain an optional `PlatformPlugin.inspect(rule_id)` and `list_managed()`
behind the same `Auditor` trait. A plugin platform without them reports `unsupported`.

## 6. Rollout

| Phase | Scope |
|---|---|
| 1 (this change) | Command, JSON and Markdown; CI templates; Sentinel, Elastic, Datadog read-backs; parity tests |
| 2 | Compile with tenant reads, so Graylog aliases and `<tenant-read:…>` compare instead of being skipped; redact ARM ids and PII; cassettes recorded for the read-backs |
| 3 | Read-backs for the remaining eleven platforms, one PR each, each with a parity test against its deploy's unchanged check |
| 4 | `unmanaged` discovery: list rules carrying the platform's ownership marker that the repository no longer has |
| 5 | Deploy calls `drift::diff` directly, so one comparison serves both commands |

## 7. Deploy bugs found on the way

These are separate issues to open. Each is a case where a redeploy does not repair drift, so hygiene
would report the same drift every night:

1. Splunk `holds` ignores `disabled`, so a search disabled by hand counts as unchanged.
2. Defender's update never clears `recommendedActions`.
3. CrowdStrike's PATCH strips nulls, so removed tactics and techniques stay.
4. Sentinel and Elastic keep fields the repository no longer sends.
5. HarfangLab YARA: created by POST without an id, deleted at `YaraFile/{uuid}/`.
6. A GitLab schedule on the default branch deploys to production (section 4).
7. `src/opentide/plugins.py` `BUILTIN_PLATFORMS` lists 9 of the 14 built-in platforms.

## 8. Before merge

- `cargo mutants --in-diff` counts in the PR body.
- A companion PR on opentidehq/skills: the new command and the `--hygiene` flag.
- An issue number for the changelog fragment (`changelog.d/hygiene-drift-report.added.md`).
