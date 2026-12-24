---
title: "Design: opentide drift"
description: How opentide drift compares each tenant with the repository, why its verdict is the platform's unchanged check, what each platform's read-back returns, how an object kind joins, and the rollout.
---

# Design: `opentide drift`

**Conclusion.** `opentide drift` reports drift between the repository and each tenant, read-only,
on a nightly schedule. A rule is **in sync exactly when the next `opentide deploy` would send it
nothing**, and **the verdict is the platform's unchanged check**: a pure `unchanged(expected, held)` beside the
deploy that models the deploy's write. A deploy that reads first calls it before it writes (#1711),
and drift calls the same function, never a second implementation of it. The
platform's profile only *explains* a verdict that is not `in_sync`, by listing the fields that differ.
The normative text is [RFC 0024](https://github.com/opentidehq/specifications/blob/main/rfcs/0024-drift-detection.md)
sections 4 to 11.

This release ships the command, the JSON and Markdown reports, the nightly CI on GitHub, GitLab and
Azure, and read-backs for Sentinel, Elastic, Datadog and Splunk, and for CrowdStrike, Graylog, Google SecOps,
Exabeam, Microsoft Defender, HarfangLab and Carbon Black Cloud that are not yet qualified. The other three
platforms report
`unsupported`, never a pass. Inflight reconciliation (section 3.1) has landed; the drift
policy and `drift fix` are follow-ups that build on the extension point in section 3.

## 1. The problem: what we send is not what we read back

The dry run compiles the exact body a deploy sends. A naive drift check would `GET` the rule and
compare the two bodies as JSON. That check reports drift on every rule of every tenant, because
the platform's answer differs from the request in predictable ways:

| Difference | Example | Treatment in the profile |
|---|---|---|
| Fields the server writes | ARM `etag`, `systemData`, `lastModifiedUtc`; Kibana `id`, `revision`, `updated_at`, `created_by` | ignored (`Profile.server`) |
| Defaults filled in | Sentinel `triggerThreshold: 0`; Kibana `max_signals: 100` | a member only the tenant has equals the default (`Profile.default`) |
| Zero values a tenant may leave out | Datadog `0`, `false`, `[]` | `Profile.omitted` |
| Members the tenant always answers | ARM `enabled` | a sent member the tenant lacks is a difference even when empty (`Profile.required`) |
| `null` and empty values | Datadog: a held `null` is a member left out; Sentinel: two empty values are equal; Elastic: neither | `Profile.null_is_absent`, `Profile.empties_equal` |
| Durations in another form | ARM `PT1H` for `PT01H00M00S`; `P1D` or `PT24H` | compared in seconds (`Profile.durations`) |
| Lists the platform sorts | Datadog `tags`, compared as a set (repeats ignored, as the deploy's `tag_set`) | `Profile.sets` |
| Whitespace | trailing newline on a query | `Profile.trim_end` |
| Fields we do not own | Datadog `filters` | only the owned top-level keys are compared (`Profile.owned`) |
| Fields a replace keeps from the tenant | Kibana `PRESERVED_FIELDS` (`actions`, `exceptions_list`) | copied before comparing, as the deploy does (`elastic::replaced`) |
| Values known only when sending | `<send-time:…>`, `<tenant-read:…>`, `<tenant:…>` | never compared |

The first prototype compared with the profile alone and kept it in step with each deploy by parity
tests. Its review (#3523) found it had already diverged: every disabled Datadog rule reported as
drifted (the deploy checks `isEnabled == false` and sends nothing), Datadog's anomaly and
third-party rules reported as drifted, and a profile default that accepted a member the deploy
would replace (false `in_sync`). All three had one cause: a second implementation of the check.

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
                 │ GET the rule (read-only)                       (Sentinel, Elastic, Datadog, Splunk, Defender)
                 ▼
   Audit::of(expect, held, would_write, explain)
        in_sync = !would_write(held)             # the platform's unchanged check, called
        differences = explain(held)              # drift::diff under the profile, only when it writes
                 ▼
             Finding { kind, state, differences[], reason } ─► summary · JSON · Markdown · exit code
```

| Piece | Where |
|---|---|
| Diff engine: `Profile`, `Difference { path, kind, expected, observed }`, `diff()`, `resolve_placeholders()`, the masker and cut (`mask`, `masked`, `shorten`) | `crates/opentide-connectors/src/drift.rs` |
| Paths: `Segment`, `PatSeg`, `join` (injective, with `\` escapes), `split` (its inverse), `parse_pattern`, `matches`, `covers`; plain Rust over text, no JSON, the module a proof is written against (#2587) | `crates/opentide-connectors/src/drift/path.rs` |
| `Auditor` trait, `AuditRequest { rule_id, expect, disabled, body }`, `Audit::of`, `AuditState`, `AuditError`; `Platform::auditor()` defaults to `None` | `crates/opentide-connectors/src/connector.rs` |
| The deploy's checks drift calls | `sentinel::holds`, `elastic::unchanged`, `datadog::unchanged_check` |
| Read-backs | `sentinel.rs`, `elastic.rs`, `datadog.rs`, `splunk.rs`: `impl Auditor` and `audit_held` |
| Command | `crates/opentide-cli/src/commands/drift.rs`, `drift/markdown.rs` |
| CI | `crates/opentide-compile/src/ci/templates/drift-{github,azure}.yml.j2`, the `drift` job in `gitlab-ci.yml.j2`; `setup ci --drift` |

The deploy and drift call the same function in each connector. Splunk's deploy calls `SavedSearch::unchanged` on the dry run's body (`DeployRequest::dry_body`), where a `current` schedule's minute is a `<send-time:minute>` that matches any field; drift calls it on the same body, over the saved search `GET saved/searches/<name>` answers as texts. Elastic's deploy calls
`unchanged(remote, payload, disabled, block)` (`holds` of `update_body` of `replaced`), the body it then sends; Datadog's calls
`unchanged_check(body, disable, stored)`, the disablement case included (a rule whose status is
`DISABLED` compares `isEnabled` alone); Sentinel's calls `holds(held, sent)`.

A **placeholder** (`<send-time:…>`, `<tenant-read:…>`, `<tenant:…>`) in the expected body is replaced by the held value at the same path, or removed when the tenant holds none, before the deploy's check is called (`resolve_placeholders`, in each `audit_held`), so it never makes the check reject.

### Parity fixtures

`crates/opentide-connectors/tests/fixtures/drift/<platform>/` holds the specifications'
conformance fixtures (`fixtures/drift/` in opentidehq/specifications, drift 1.6). The spec's copy is
canonical: opentide copies it and does not edit these files on its own, so a change to a case or an
expected answer is made in the specifications first and copied here. (`compiled`, `held`, `cases` and
`expected` are the spec's; a platform's `README.md` may be newer here until the spec takes it.)

```text
<platform>/compiled.json              the body a deploy sends
<platform>/compiled/<name>.json       another body a case can name
<platform>/held/<case>.json           what the tenant holds
<platform>/expected/<case>.json       {"state": "in_sync"|"drifted"|..., "differences": [{path, kind, expected, observed}]}
<platform>/cases.json                 per case: "compiled": "<name>", "disabled": true
```

`tests/drift_parity.rs` runs every case through the read-back's own comparison and the deploy's
own check, and holds that the verdict is the check's, that the differences are exactly the fixture's,
and that they are **non-empty exactly when the check says the deploy would write**. Each difference
class of RFC 0024 section 4.3 has a case, and so does every case the #3523 review names (Datadog
disablement, an anomaly rule's `evaluationWindow`, a third-party rule's `queries` and `cases`,
duplicate tags, Elastic's missing `max_signals` and `interval`, a held `null`, Sentinel's missing
`enabled` and `triggerOperator`, Elastic's `replaced` path). `tests/drift_readback.rs` runs the real
Datadog and Elastic read-backs over a stand-in tenant for the same bodies.

## 3. The extension point: an object kind

An object kind is **a key, an expectation, a read and a predicate** (RFC 0024 section 12). Rules are
the first kind, and `opentide drift --kind` names kinds (`KINDS` in the command module; `rule`, and
Sysdig's three kinds, are registered). The trait and the profile are general, so a follow-up adds a kind without changing
the report's shape:

| Part | Where it lives today | What a new kind adds |
|---|---|---|
| Key | `Expected` (platform, tenant, uuid); `Finding.kind` | its own key (a Falco entry's `{kind, name, append}`; a membership's rule and policy) |
| Expectation | `dry_run`'s changes and payloads, `expectations()` | the dry run's entries of the kind |
| Read | an `Auditor` implementation: `audit(cx, request)`, one read, no writer | its own `Auditor` (or an `Auditor` per kind on `Platform`), reading by the remote id deployment state records |
| Predicate | `Audit::of`'s `would_write`: the platform's unchanged check for the kind | the kind's `unchanged`, which its deploy calls where it reads first; a platform whose deploy writes blind still gets one |
| Explanation | `Profile` and `drift::diff` | its profile, or none: a `drifted` object may list no difference |

A kind is reported for a platform only once its read, its parity fixtures and the extension of
`KINDS` land; until then its objects are `unsupported`, never `in_sync`.

Sysdig's three kinds are the first to join. `Platform::kind_auditor()` gives a `KindAuditor`
(`audit_kind(cx, KindRequest) -> Vec<KindFinding>`: one request can answer several objects, a rule's
memberships one per policy); `sysdig::kinds` builds each kind's request and holds its pure verdict, which
the parity fixtures call (`fixtures/drift/<kind>/`). The command gives an object that is not a rule an
`Expected` with its `kind` and `key`, and a `Finding` may carry information notes (`info`:
`sysdig_policy_unrecorded`), which the report lists even when the object is `in_sync`. The file's Falco
entries are the plan of a full deploy (`deploy_definitions::plan`), not a second reading of the file; a
membership's desired policies are the block's `policies`, else the tenant's policies of the type its source
joins, and what it records is deployment state's binding.

### 3.1 Inflight reconciliation

Specified in [`specs/drift.md`](https://github.com/opentidehq/specifications/blob/main/specs/drift.md),
"Inflight". `drift/inflight.rs` plans the rule a second time and `drift.rs` reads each rule against
both plans.

- **One shard reader.** The shards come from `generate::inflight::load` and `previews` (the reader
  `generate inflight` and the explorer use), so the overlay rule (a higher `metadata.version`, or an
  equal one in a wrapped shard) and the model check are theirs, not a copy. Shards are applied only to
  rule objects; a shard the model check leaves out is a warning, as in `generate`.
- **The second plan.** The shard's object is served from memory, at the committed rule's file (or, for a
  rule only a shard holds, at `<rules folder>/<uuid>.yaml`), to a second workspace opened over
  `promotion_preview::Overlay`. The dry run of the committed plan runs again on it; nothing is written.
  A plan that fails with the shards is a warning, and every rule is then compared with its committed
  object.
- **Which tenants.** A tenant takes a shard when its `strategies` list exactly `PREVIEW`
  (`plan::Tenant::from_config`), and neither the committed nor the shard's status maps to `UNIVERSAL`.
- **Reads.** The committed expectation is read first, by the unchanged check, as before. Only a rule it
  rejects is read against the shard's expectation: `in_sync` there is `inflight`, anything else leaves
  `drifted` with the shard's differences in `inflight.differences` (the spec names no field for them).
  The read-back is called a second time rather than split into a read and a verdict, because the
  `Auditor` trait offers one call per expectation; a platform that caches its listing for the run
  (Bitdefender, Carbon Black Cloud) answers the second call from it.
- **Which verdicts read the shard.** A rule the committed expectation rejects as `drifted`, `missing` or
  `lingering` is read against the shard's expectation too; `unreadable` and `not_reached` are not. A
  shard whose status is a deletion or a disablement is not planned for a tenant that accepts `PREVIEW`
  alone (only a `RELEASE` run retires), so it has no expectation there, and a committed deletion has
  none either; a restoring shard is then the only expectation, as for a new rule.
- **Two choices the spec is silent on.** A rule only a shard holds, found absent, is dropped: read as "not
  drift of the repository", since the pull request's rule was never deployed. A `written_at` in the
  future counts as fresh (the golden fixture uses 2999 for that).
- **Stale shards.** `written_at` older than `inflight_max_age` whole days, or one that does not read, is
  stale: not applied, and the note `stale_inflight` on the rule's findings on the tenants that would
  have taken it. The value is `Args::inflight_max_age` when set, else `drift.toml`'s `inflight_max_age`
  (`Policy::inflight_max_age`, 14 without one), narrowed to `u32` by saturating.

## 4. States and exit codes

| State | Meaning | Counts as drift |
|---|---|:-:|
| `in_sync` | The next deploy would send nothing | |
| `drifted` | The deploy would write the rule; the fields that differ are listed (possibly none) | ✅ |
| `missing` | Expected present, absent on the tenant | ✅ |
| `lingering` | Status `REMOVED` (expected absent), still present | ✅ |
| `not_deployed` | A tenant-assigned-id platform with no recorded id | ✅ |
| `unreadable` | The tenant answered but refused the read, or sent something unreadable | |
| `not_reached` | Credential unset, network failure | |
| `unsupported` | No read-back for the platform | |

| Exit | `status` | `failure.code` |
|---:|---|---|
| 0 | `passed` | |
| 0 | `skipped` (every expectation `unsupported`) | |
| 1 | `issues` | `drift_found` (`--allow-drift`: exit 0) |
| 1 | `failed` | `drift_incomplete` |
| 2 | `failed` | `usage_*`, and every cause that is not drift: the configuration does not load, the plan fails for a reason other than rules that do not compile, a rule that does not compile where no finding can carry it (no tenant, or left out by `--tenant` or `--kind`), `output_not_written` |

Exit 1 always means a finished comparison with its report. An unread rule is never reported as in
sync, and the Markdown title says "N objects could not be read". The CI templates read this: the
issue step runs for exit 1 with the report written, and closes the issue only on status `passed`.

## 5. Safety

- **Read-only by construction.** The `Auditor` trait has one method, `audit`, and every implementation
  calls only the connector's read. `tests/drift_read_only.rs` greps each read-back's source for the
  platform's write calls, and the `drift` command's module for any writer, and fails if one appears.
  The CI job holds `contents: read` and `issues: write`, nothing else, and never runs `deploy`.
- **Production credentials, narrow use.** The GitHub job uses `environment: production`, so the
  environment's protection rules and secrets apply; the GitLab job uses `environment: production`
  with `action: access` (the scoped variables reach it, no deployment is recorded) and the deploy's
  `resource_group`. Each maps only the enabled platforms' variables, as the deploy jobs do.
- **Redaction.** A report becomes a public issue in a public repository. A `reason` is the error's class
  and HTTP status with a fixed message (`AuditError::reason`: `credentials refused (HTTP 403)`), never
  the vendor's text or a URL, which carry subscription, workspace and principal ids. Every printed value and path passes through the
  proved masker `opentide_core::mask` with the tenant's own settings as identifiers
  (`drift::mask`), is cut at 240 characters on a character boundary by the proved
  `opentide_core::text::cut` (`drift::shorten`), and a path in `Profile.secrets` (matched as a
  pattern of `drift::path`: `[]` any index, `*` any key, `\*` the literal; a `server` or `secrets` pattern covers every path below it, `default`, `durations` and `sets` apply to the path they match) prints `<redacted>`: Elastic
  `actions[].params` and `response_actions[].params`, Datadog `message`. Drift reports differences,
  not whole bodies. Still to do: person identifiers in fields the profile does not ignore.
- **Verus.** The functions changed here, against the five rules of `.agents/skills/verus/SKILL.md`
  section 1: `drift::shorten` and `drift::mask` call the proved kernels (`text::cut`,
  `mask::mask_identifiers`) and add nothing to prove; `Audit::of` fails rule 3, a five-arm table the
  unit test takes arm by arm; `drift::matches` fails rule 1, because its spec (each key of the
  pattern is the key of the path, or `*`) restates the code; `drift::diff` and the profiles fail
  rule 5, since they mirror each vendor's answers. No proof issue is opened.
- **GitLab schedules.** A schedule on the default branch ran the whole pipeline, `deploy_production`
  included, because `workflow:rules` admits every default-branch pipeline. With `--drift` every job
  except `drift` starts with a schedule `never` rule. **Recommendation: emit that guard always, not
  only with `--drift`.**
- **Waiting on deploys.** The production deploy is in no concurrency group, so the GitHub drift job
  asks the Actions API for a queued or running run of the generated deploy workflow on the default
  branch, for up to 30 minutes, before it reads a tenant. A timeout fails the job and leaves the
  issue alone. GitLab uses the deploy's `resource_group`.
- **Remote ids.** An id in a read URL is one encoded path segment (`opentide_compile::path::seg`),
  as deploy writes it; Elastic's is a form-encoded query value. `tests/drift_readback.rs` reads with
  ids holding `/`, `?`, `#` and `..`.
- **One issue, not one a night.** The Markdown starts with `<!-- opentide-drift -->`, and the
  GitHub job finds the open issue labelled `opentide-drift`. It edits that issue and comments
  when drift persists, and closes it on a `passed` run. Bodies above 60 000 characters are cut, under
  GitHub's 65 536 limit.

## 5. Per-platform read-back research

| Platform | Read endpoint | Ownership marker | Notes for its auditor |
|---|---|---|---|
| `sentinel` ✅ | ARM `GET …/alertRules/{uuid}` | none (the uuid is the name) | durations in seconds; `arm_default`; ordered lists |
| `microsoft_defender` ✅ | Graph beta `GET /security/rules/detectionRules/{id}` | `opentide-` id prefix | `status: autoDisabled` is a drift of its own (`microsoft_defender::changes`); tactics as sets; a `404` naming the rule is `missing`, any other is the route's |
| `splunk` ✅ (`rule`; `splunk_search_macro`: `GET servicesNS/nobody/<app>/configs/conf-macros/<stanza>` of the macros the state file records, `macros::unchanged`) | `GET saved/searches/<name>` (Atom) | description line `opentide rule <uuid>` | booleans `1/true`; `SavedSearch::unchanged` (`holds` of `wanted`) reads `disabled` even when not sent, and ignores the send-time cron minute; `wanted` restores every setting the compile can emit that the block stops setting (`TYPED_DEFAULTS`: the schedule, the trigger condition, `actions` and each action's switch, the documented typed settings; #3610); an action's parameters (inherited from `alert_actions.conf`) are the tenant's, or, for an action the request turns on, what `GET alerts/alert_actions/<name>` answers (`Splunk::inherited_for`, #3610), to what Splunk holds when nothing sets it (read from Splunk Enterprise 10.6.1.1); `actions` is compared as a set; `advanced` keys stay the tenant's (specifications `specs/drift.md` 1.3, *The unchanged check*) |
| `sentinel_one` ✅ (not yet qualified) | `GET /web/api/v2.1/cloud-detection/rules?ids=` | none | ids about 1.9e18: never parse them as floats; an empty `data` is `missing`, or in sync when expected disabled; the cool-off is `coolOffSettings`, the name SentinelOne's own API reference and examples use ([#3599](https://github.com/opentidehq/opentide/issues/3599)); a tenant that holds it as `coolOffSetting` is `drifted` |
| `crowdstrike` ✅ (not yet qualified) | `GET /correlation-rules/entities/rules/v1?ids=` | `comment` prefix | PATCH strips nulls, so stale tactics and techniques stay (a deploy bug) |
| `harfanglab` (read-back landed, not yet qualified) | `SigmaRule/{uuid}/` by uuid, `YaraFile/{id}/` by the recorded id, else (none recorded, or a recorded id answered `404` that the complete listing holds in no source) the one file the lookup by marker finds (#4389), reported as `Audit::found`; a rule to delete with no binding on a tenant with no YARA source is skipped in `read_tenant` (`harfanglab::names_yara_source`) | the tenant's YARA listing, once per run (`begin_run`) | verdict `harfanglab::unchanged`; the dry run's body is `[{method, url, body}]`, read by `harfanglab::expectation`; a Sigma `404` with a JSON `detail` is `missing`, any other `404` is the route's; a YARA lookup that finds no file is `missing` (`in_sync` disabled or removed), several or an incomplete listing `unreadable` with `harfanglab_rule_duplicated` or `harfanglab_rule_lookup_failed` as reason |
| `carbon_black_cloud` ✅ | `GET …/watchlists`, then `report_ids`, then `GET …/reports/<id>` (not qualified: synthetic fixtures) | report title | N+1 reads, each cached per tenant per run; the verdict is `next_report`, which calls `unchanged`; IOC order is not drift; a rule disabled or removed is in sync only when its report is gone or its IOC out of it; the dry run gives drift two writes (none for a retired rule), so `AuditRequest.compiled` carries the compile's deploy body (`preview::carbon_black_body`), which the report never prints |
| `elastic` ✅ | `GET /api/detection_engine/rules?rule_id=` | tags | per space; `revision`, `updated_by` as evidence; `required_fields` may gain `ecs` (unverified) |
| `sysdig` ✅ (not yet qualified: `rule`, `sysdig_falco_definition`, `sysdig_policy_membership`, `sysdig_policy_name`) | `GET /api/secure/rules/{id}`; a rule to disable also reads the one `GET /api/v2/policies` listing | none | `sysdig::unchanged` (the deploy's `changed`); disabled means held by no policy deployment state records for the rule (`Auditor::audit_recorded` hands the binding's `policies`), a tuning's disable deletes it, a rule gone is in sync when disabled; a `404` is `missing` only when it names the id |
| `bitdefender` ✅ (not yet qualified) | `getCustomRulesList` `type: 1`, paged | `opentide:<uuid>` tag | `type` defaults to 2 (exclusions); one listing per tenant per run (a cache on the connector, cleared by `Auditor::begin_run`, which the drift command calls before it reads any tenant), failure kept too; absent is `missing` only from a complete listing, and in sync when expected disabled; 50 YARA rules a tenant |
| `graylog` | `GET /api/events/definitions/{id}` | `opentide.<uuid>` tag (7.2+) | notification aliases resolve per tenant; the body is compiled for the version the tenant runs, read as the deploy reads it (`Graylog::read_version`, once per tenant per run: `GraylogVersions` in `commands/drift.rs`, `preview::graylog_body`), because the dry run compiles for the newest (6.3 holds no `tags`, `tactics_techniques` or `event_summary_template`, sends Informational as Low and puts the ATT&CK ids in `field_spec.attack_techniques`, #3994); a version that cannot be read is `not_reached`, never a body compiled for another version |
| `exabeam` | `GET /correlation-rules/v2/rules/{id}` | description line | `autoDisabled`; 100 req/min: use the shared pacer, prefer the list |
| `google_secops` ✅ (not yet qualified) | `GET rules/{id}` + `GET rules/{id}/deployment` | none | compare the latest revision only; never `revisionId`; a `404` naming the rule is `missing`, any other `404` is the route's; `DISABLEMENT` in sync held disabled or absent; fixtures synthetic |
| `datadog` ✅ | `GET /api/v2/security_monitoring/rules/{id}` | `opentide_uuid:` tag | only `OWNED` keys; tags as a set; 429 with `X-RateLimit-Reset` |

The Python plugin API would gain an optional `PlatformPlugin.inspect(rule_id)` and `list_managed()`
behind the same `Auditor` trait. A plugin platform without them reports `unsupported`.

## 6. Rollout

| Phase | Scope |
|---|---|
| 1 (this change) | Command, JSON and Markdown; CI templates; Sentinel, Elastic, Datadog and Splunk read-backs whose verdict is the platform's unchanged check; parity fixtures; `--kind` with the one kind `rule` |
| 2 | Inflight reconciliation on `PREVIEW` tenants (done: `drift/inflight.rs`, section 3.1); compile with tenant reads so Graylog aliases and `<tenant-read:…>` compare instead of being skipped (Graylog's version done, #3994; the rest open) |
| 3 | Sysdig's object kinds (Falco definitions, policy membership, policy names): `KindAuditor` (`sysdig/kinds.rs`), the file's entries from the deploy's own plan (`deploy_definitions::plan`), parity fixtures per kind |
| 4 | Read-backs for the remaining platforms, one PR each, each with parity fixtures and its deploy's check exposed as Datadog's is |
| 5 | The drift policy (`drift.toml`) and `drift fix`; `direction` and `expressible` then carry values. The write-back engine toward the repository is section 9 |
| 6 | `unmanaged` discovery: rules carrying the platform's ownership marker that the repository no longer has |

## 7. Deploy bugs found on the way

These are separate issues to open. Each is a case where a redeploy does not repair drift, so drift
would report the same drift every night:

1. Splunk `holds` ignores `disabled`, so a search disabled by hand counts as unchanged.
2. Defender's update never clears `recommendedActions`.
3. CrowdStrike's PATCH strips nulls, so removed tactics and techniques stay.
4. Sentinel and Elastic keep fields the repository no longer sends.
5. HarfangLab YARA: created by POST without an id, deleted at `YaraFile/{id}/`, the id the tenant gave (#4194).
6. A GitLab schedule on the default branch deploys to production (section 4).
7. `src/opentide/plugins.py` `BUILTIN_PLATFORMS` lists 9 of the 14 built-in platforms.

## 8. Before merge

- `cargo mutants --in-diff` counts in the PR body (a step of `PR gate`).
- The companion PR on opentidehq/skills (the new command, the `--drift` flag and `--kind`) is the
  orchestrator's.

## 9. Write-back toward the repository

`opentide_compile::write_back` is the engine `opentide drift fix --to repository` calls (RFC 0024,
drift 1.4, *Toward the repository*). It is a library: it reads a workspace and the findings, plans
the edits, and writes only through a `WriteFs` it is handed.

```text
plan(&Workspace, &[Finding], &Options { date, delete }) -> WriteBack { files, not_expressible, reported }
apply_to_copy(&WriteBack, &Workspace, &GateOptions)     -> Verdict { valid, diagnostics, broke, baseline_failed, proof }
apply(&WriteBack, &dyn WriteFs, &Validated)             -> Result<Applied, ApplyError>
```

* A `Finding` carries the kind (`rule`, `sysdig_falco_definition`, `sysdig_policy_membership`,
  `sysdig_policy_name`), platform, tenant, rule uuid or key, state, **what the tenant holds
  unmasked** (`held`: a rule's body as the read-back compares it; `{condition}` or `{items}`;
  `{holds}`; `{name}`) and a rule's differing `paths`. The report's `Difference` values are masked and
  cut for printing, so they cannot be written back: the command keeps the held body beside them.
* `WriteBack.files` is one `FileEdit` per file: `path`, `object` (the uuid when it is an object; a
  configuration file is none), `paths` (what it changes, for the report's `files[].paths`),
  `findings` (indexes it resolves) and the `before` and `after` text. `not_expressible` lists each
  value that is never written, with a `code` and a reason; `reported` lists the findings whose state
  1.0 only reports. A finding with one expressible and one inexpressible field is written for the
  one and listed for the other.
* `apply_to_copy` validates the workspace as it would stand after the write-back, with `opentide validate`'s own
  entry point (every check but the offline query engines, which the command line passes in `GateOptions`:
  `query_check`, `platform_configurations`). It lays the edits over the workspace's own filesystem as an
  overlay: reads go through, except the files written, which read as their new text, and nothing is copied or
  written, so there is no size limit and no question about links. The validation itself cannot be supplied by
  the caller, so a proof cannot be minted without running it. On failure `broke` names the findings that fail
  validation alone; when the workspace failed before the write-back (`baseline_failed`) no finding is blamed.
  The command maps `!valid` to `drift_fix_invalid`.
* **The command (`commands/drift_fix_repository.rs`).** `drift fix` plans one write-back over every finding
  that resolves toward the repository (`Audit.held` through `drift::Finding.held` is the `held`), gates it with
  `apply_to_copy` (`query_check`, `platform_configurations` and the drift policy check), and maps each finding's
  `WriteBack::outcome` to its row: `Resolved` is `planned` (`applied` after `apply`), `NotExpressible` is
  `not_expressible` with the first refused field's code as `reason_code` (the first in the order of the
  finding's differences) and a `reason` that names every refused field and only counts one whose difference
  prints as `<redacted>`, `Reported` is `reported` with the engine's code. Every engine code is a `reason_code`
  of a `not_expressible` row; the engine's `conflict` (two findings, one field) is a code, never the row's
  `result: conflict`. A gate failure makes each fix the refused write-back would have written `not_attempted`
  (`write_back_invalid`; it wins over `not_expressible` for a partly expressible finding, whose reason still names its
  refused fields and whose `files` still list what would have been written), names the gate's diagnostic codes
  (codes only) in the reason of the findings in `Verdict.broke`, and keeps the run `drift_fix_invalid` (a `failed`
  row would outrank it). A deploy sends exactly the Falco entries its own plan sends with a rule
  (`deploy_definitions::entries_sent_with_rule`, the code a narrowed run chooses them by), on its one tenant. `apply` is `--yes`, before any
  deploy: a failure is `failed` (`workspace_changed`, `write_failed`, `write_refused`) and the deploys are
  `not_attempted` (`write_back_failed`; `write_back_invalid` for a gate failure). A deploy then starts only if
  each object it sends besides its own is `in_sync`, `inflight`, sent by a deploy that starts, or written back
  whole: the Falco entries its own plan sends with a Sysdig rule on its tenant; else `not_attempted`
  with `definition_unresolved` or `not_compared` (`--kind` left the Falco entries it sends out, or an object
  could not be read).
* `Verdict.proof` is a `Validated` token, `Some` exactly when the gate passed, issued for this write-back
  (a fingerprint of its files); `apply` takes it and refuses (`NotValidated`) any other, so a caller
  cannot write what did not pass.
* `apply` checks that every file still holds the text the plan read, then replaces each with a
  compare-and-swap. When a later write fails it tries to put back every file written before, and names
  those it could not (`ApplyError::Io.not_restored`).
* Every finding ends in one `WriteBack::outcome`: `NotExpressible { written }` when any field is listed in
  `not_expressible` (its expressible fields are still written, `written` says so), else `Resolved`, else
  `Reported`. A finding no step took up is `unplanned`, and one whose file already holds the value is
  `no_change`.
* A rule field is written only when its block serves one tenant of the platform, or every tenant has a finding
  that writes the same value (`shared_block` otherwise): the next deploy sends the block to all of them.

### Edits

| | |
|---|---|
| YAML (`write_back/yaml.rs`) | Each value is replaced over the characters it occupies, found through the node tree (as `promotion.rs` rewrites a status), never by line and never by re-serialising: comments, key order, quoting, indentation and line endings elsewhere are byte for byte. A multi-line string is a literal block scalar (`\|`, `\|-`, with an indentation indicator when its first line starts with a blank); a text a block cannot hold (control characters, a line of blanks, trailing blank lines, NEL, U+2028) is written double-quoted with escapes. A block scalar stays one, a quoted value keeps its quotes. Anchors, aliases and tags are refused. The result is read back and must equal the document with exactly the ops applied. |
| TOML (`write_back/toml.rs`) | `toml_edit`: a value keeps its layout and, where the text allows, its quoting (`'...'` stays literal, `'''` stays multi-line). A list of strings keeps the items that stay; a list with comments is replaced place by place (fewer items than it holds cannot keep every comment and is refused). Read back and compared as values. |
| Object versions | A write-back to an object sets `metadata.modified` to `Options.date` and raises `metadata.version` one step: an integer by 1, `MAJOR.MINOR.PATCH` in its patch part. The date's and the version's quoting is kept. Any other version text, or a missing key, makes the object not writable (`edit_failed`). A configuration file changes no object. |

### Reverse mappings

Each row is the inverse of the forward mapping named in `write_back/reverse.rs` and is held twice:
by reverse fixtures, and at plan time by compiling the edited rule again for the tenant and comparing
the field with what the tenant holds (`round_trip`): the compiled entry at the index the held path had
(`[@]` in a row's compiled pattern; a match at another index is another entry's) must equal the held
value, and nothing else in the compiled rule may change beyond the fields the plan writes
(`derived_field`; an edit is compared with the rule as it stands, and a difference is allowed only at the field or the array it is an entry of: Splunk's notable severity, which follows `response.alert_severity` when the notable has
no title of its own, is caught this way).

A drifted audit carries the body the tenant held (`Audit.held`, a `Held`: unmasked, in the form its
differences' paths resolve in; a Carbon Black report's IOCs keyed by id, a Falco entry as `{condition}` or
`{items}`, a membership as `{holds}`) and `drift::Finding.held` keeps it for a write-back. It can hold a
secret: `Held` prints a placeholder, has no `Display` or `Serialize`, and no report prints it.

A row's *held path* is the path the connector's differences name (`s1ql`, `settings.severity`,
`iocs_v2.<id>.values[0]`), not the path in the compiled request; `tests/drift_write_back.rs` of the
connectors changes a field of each platform's as-deployed fixture, runs the real read-back and checks
that every difference it names finds its row.

| Platform | Field | Held path | Written to |
|---|---|---|---|
| `sentinel` | query | `properties.query` | `configurations.sentinel.query` (not with `exclusions`) |
| `sentinel` | severity | `properties.severity` | `alert.severity` of the block, else `response.alert_severity` when the rule has one platform block |
| `splunk` | query | `search` | `query` |
| `splunk` | severity | `alert.severity` (2 to 6; Splunk holds every setting as text, so `"5"` is read as 5, strictly: decimal digits only) | `trigger.severity` (a number, as held), else `response.alert_severity` through Splunk's table (2 Informational, 3 Low, 4 Medium, 5 High, 6 Critical), unless the notable carries the level too or `advanced` sets `alert.severity` |
| `elastic` | query | `query` | `query` |
| `microsoft_defender` | query | `queryCondition.queryText` | `query` (not with `exclusions`) |
| `microsoft_defender` | severity | `detectionAction.alertTemplate.severity` | `alert.severity`, else the shared level; Defender's `high` is written as `High` |
| `crowdstrike` | query | `search.filter` | `query` |
| `crowdstrike` | severity | `severity` (10 to 90) | `details.severity`, else `response.alert_severity` as above |
| `sentinel_one` | query | `s1ql` | `condition.single_event.query` (a correlation has none) |
| `sentinel_one` | sub-query | `correlationParams.subQueries[i].subQuery` | `condition.correlation.sub_queries[i].query` |
| `sentinel_one` | severity | `severity` | `details.severity`, else the shared level (Low stands for Informational and Low: written as `Low`) |
| `carbon_black_cloud` | query | `iocs_v2.<id>.values[i]` | `query` of the rule's own IOC (key = the rule's uuid); the forward mapping replaces a line break with a space, so a held query with one is refused |
| `carbon_black_cloud` | severity | `severity` (1 to 10) | the shared level only: the block has no severity. The report is the rule's alone (#3619), so its severity is the rule's |
| `graylog` | query | `config.query` | `query` |
| `graylog` | priority | `priority` (2, 3, 4) | `priority`, else the shared level. A held 0 or 1 is `version_dependent` and never written: Graylog sends Informational as 1 before 7.1 and as 0 from it, and Low as 1 from 7.1, and the read-back carries no server version |
| `exabeam` | query | `sequencesConfig.sequences[i].query` | `sequences[i].query` |
| `exabeam` | severity | `severity` | `severity`, else the shared level (`none` is Informational) |
| `datadog` | query | `queries[i].query` | `queries[i].query` (not when the query sets `rules`, which ANDs a clause with it) |
| `datadog` | condition | `cases[i].condition` | `cases[i].condition` |
| `datadog` | severity | `cases[i].status` | `cases[i].severity` only: a case that sets none takes the shared level, which other cases read too |
| `bitdefender` | severity | `settings.severity` (1 to 3) | `severity`, else the shared level (`High` stands for High and Critical) |
| `harfanglab` | YARA signature | `content` | `yara.signature` only (a carriage return is normalised away: refused); a Sigma rule or a decomposed YARA rule is built from parts |
| `harfanglab` | action | `global_state`, with the `block_on_agent` and `quarantine_on_agent` that differ with it | `action` (`alert` Alert, `block` Alert & Block, `quarantine` Alert, Block & Quarantine), one edit for the three members, each checked against what the action compiles to; `disabled` is the status strategy's (`outside_schema`), and a flag that differs alone is `derived_field` |
| `harfanglab` | maturity | `hl_status` | `maturity`, when the block sets it; never for a Sigma rule, whose document carries it as `status` (`derived_field`: a differing `content` is itself `compiled_from_parts`) |
| `harfanglab` | confidence | `rule_confidence_override` | `confidence`, when the block sets it (a key the block leaves out is `field_unset`, never added); never for a decomposed YARA rule, whose meta carries it as `confidence` (`derived_field`) |
| `harfanglab` | severity | `rule_level_override` | the shared level; never for a Sigma rule, whose document carries it as `level`, nor for a decomposed YARA rule whose meta carries it as `score` (no `yara.meta.score`): `derived_field` |
| `sysdig` | priority | `details.priority` | `priority`, else the shared level (`error` is High, `notice` Low, `info` Informational) |
| `sysdig_falco_definition` | condition, items | `{condition}`, `{items}` | the enabled entry of `platforms/sysdig.toml` that names the tenant alone |
| `sysdig_policy_membership` | policy ids | `{holds}` per policy | the block's `policies`, when the block sets them and the platform has one tenant |
| `sysdig_policy_name` | name | `{name}` | the `name` label of the policy's `[[tenants.setup.policies]]` table, when it has one |
| `splunk_search_macro` | definition, args, iseval, validation, errormsg, description, sharing (`app`, `global`) | `{definition}`, `{args}`, ... | the enabled entry of `platforms/splunk.toml` that names the tenant alone (a key it leaves out is added); `disabled` is `follows_enabled`, the owner `not_managed`, a `user` sharing `outside_schema` |

Names are matched as the platform's own comparison matches them: Sysdig's priority names are trimmed and
case-folded (its connector and `canon` do), while Defender's severity (`high`, as Graph answers it) and
Exabeam's (`high`) are exact, since their connectors compare the strings as they are: a held `High` or
`" high "` is `outside_schema`, and writing it would not compile back to what the tenant holds anyway.

Reverse fixtures are `crates/opentide-compile/tests/fixtures/drift/<platform>/reverse/<case>.json`,
`{field, held, text}` (optionally `index`: the indexes the held path has, `variant`: the rule it is written
into), or `{field, held, refused}` with the code the held value is met with; laid out for the
specifications repository to copy (`tests/write_back_reverse.rs` holds each one both ways). Every entry
of a platform's tables and every refusal has one.

### Not expressible

| Code | Why |
|---|---|
| `no_reverse_mapping` | A field opentide does not send, or a platform's own field |
| `version_dependent` | A held number whose meaning depends on the server version (Graylog priority 0 and 1) |
| `derived_field` | Elastic's `severity` and `risk_score`: both derive from one alert level, with `low` standing for two names; any edit that changes the compiled rule beyond the written field (a Splunk notable's severity) |
| `forward_normalises` | The forward mapping would not send the text as held: Carbon Black text with a line break (replaced by a space), Splunk, Exabeam and Datadog text with white space at either end, Elastic text with trailing white space, HarfangLab text with a carriage return |
| `not_own_entry` | A Carbon Black IOC of another rule in the same report |
| `config_unreadable` | The platform configuration does not load, so the tenants a shared level reaches cannot be read; a query is written without reading it |
| `baseline_failed` | The rule does not compile for the tenant as it stands, so the edit cannot be compared with it |
| `compiled_from_parts` | A query compiled from parts (`exclusions`, a Datadog query's `rules`), a Sysdig rule's condition (expanded macros and lists), a Google SecOps rule's text, an Exabeam sequence's condition, a Sigma rule's detection, a Bitdefender criteria list, a decomposed YARA rule, a Splunk `advanced` `alert.severity` (it overrides both levels) |
| `outside_schema` | A held value the block's schema does not take |
| `shared_field` | The platform compiles the field from `response.alert_severity`, which the rule's other blocks read too |
| `field_unset` | Neither the block nor the shared field sets it, and an unset key is not added |
| `enabled_state`, `platform_disabled` | Whether a rule is enabled follows its status; `autoDisabled` must not become `enabled: false` |
| `membership_by_type`, `policy_required`, `shared_block` | The block sets no `policies`; the write would empty them; the block serves several tenants, whose policy ids differ |
| `shared_entry` | A Falco entry that names several tenants is not split |
| `label_unset` | The policy's table has no `name` label, and an unset key is not added |
| `round_trip` | The edited rule does not compile to what the tenant holds |
| `conflict`, `edit_failed`, `not_held`, `no_field_identified`, `no_object`, `no_block`, `no_entry`, `duplicate_entry`, `no_file`, `no_tenant`, `no_policy`, `bad_key`, `bad_date`, `no_change` | The finding or the file cannot be matched, or the edits cannot be made |

`reported`: `lingering`, `not_deployed`, `missing` (without `--delete`) and `not_recorded` (`--delete`,
but deployment state does not record the object).

### `missing` with `--delete`

With `Options.delete` a `missing` rule that deployment state records on the tenant
(`plan::state_id`) loses `configurations.<platform>`, with the lines of the block and no others. A block is
not split per tenant, so it is removed only when the platform has one tenant (`shared_block`), and not
when it is the rule's only block (`only_block`).

### Verus

Against the five rules of `.agents/skills/verus/SKILL.md` section 1: the splice in `yaml::apply` is
the shape that passes rules 1, 3 and 4 (bytes outside the spans kept), and fails rule 2: it is
not quiet, since the result is read back and compared with the document with exactly the ops applied
(`Error::Changed`), and the gate validates the whole write-back before anything is written. It cannot reuse
`promotion::splice_spans`, which puts one text in every span. `version::next_semver` and the path splitter
(`reverse::split`) are finite shapes held by tests. The comparison `check::same` mirrors drift's `trim_end` profile
(rule 5). No proof issue is opened.
