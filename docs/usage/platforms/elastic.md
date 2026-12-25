---
title: Elastic Security
description: Elastic Security rules in opentide. Set up a tenant, write a rule, and what is checked.
---

# Elastic Security

## Elastic live validation and deploy

`opentide validate query --platform elastic --live` checks each rule against the tenant. It does not parse Kuery, Lucene, EQL, or ES|QL in-process.

- It emits configuration advisories as warnings. Each carries the stable code of the Elastic platform specification (`code` in the log record, which is also its event name), the same code the language server shows in the editor:

  | Code | Raised when |
  |------|-------------|
  | `lookback_zero` | `scheduling.lookback` is `0` (`0m`, `0s`, `PT0S`) |
  | `lookback_long` | `scheduling.lookback` exceeds `1h`. It is additional overlap added to `interval`, not the total window |
  | `threshold_lookback` | A `threshold` rule has `scheduling.lookback` above `scheduling.interval` |
  | `esql_metadata_id` | A non-aggregating ES\|QL query (no `STATS` step; `INLINE STATS` keeps rows) has no `METADATA _id`. Comments and strings do not count |
  | `risk_band` | An explicit `risk` score falls outside the RFC 0007 band for the rule's severity (`low` `0–21`, `medium` `22–47`, `high` `48–73`, `critical` `74–100`) |
  | `eql_maxspan_window` | An EQL `sequence` `maxspan` (`ms`, `s`, `m`, `h` or `d`, read from the `sequence` header) exceeds `scheduling.interval + scheduling.lookback` |
  | `eql_maxspan_lookback` | The `maxspan` fits that window but exceeds `scheduling.lookback`. A sequence gets one of the two EQL codes, never both |
  | `technique_not_enterprise` | The rule references a non-Enterprise (Mobile or ICS) ATT&CK technique, which is left out of the compiled `threat` |

  The three look-back codes are independent, so a threshold rule with a look-back over `1h` raises `lookback_long` and `threshold_lookback`. Each log record also carries `legacy_event`, the event name the code replaced (`elastic_lookback_zero_warning`, `elastic_lookback_long_warning`, `elastic_esql_metadata_id_warning`, `elastic_risk_score_band_warning`, `elastic_eql_maxspan_window_warning`, `skipping_non_enterprise_technique`). It is removed in the release after next. The tenant `setup.suppression = false` with a rule that configures `suppression` is a separate warning, `suppression_omitted_basic_license`.
- It runs the Elasticsearch and Kibana checks below, and asks Elasticsearch to parse each Lucene query of the rule (`language: lucene`, and an indicator match's `threat.language: lucene`): `POST <sources>/_validate/query?explain=true` with a `query_string` query, on the rule's sources (`*` when it names none). Kibana's preview raises no error for a Lucene syntax error such as `process.name:(`, so the rule fails with Elasticsearch's reason instead (`query_rejected`). Sources with no index yet leave the syntax unchecked, which is a warning; a `401` or `403` fails the tenant. A deploy does not send it.
- It posts the compiled rule to Kibana `rules/preview` with `invocationCount: 1` and a UTC `timeframeEnd`. The preview creates no rule, but it writes any alerts it raises to `.preview.alerts-security.alerts-<space>`, as a preview in Kibana does; Kibana cleans that index up itself. Entries in `logs[].errors` fail the rule. `logs[].warnings`, including a missing index, are warnings. HTTP 400 is a schema error, and any other non-200 response fails that rule. HTTP 401 or 403, or a missing preview-index privilege, fails that tenant and the remaining rules on it are skipped.

The same Elasticsearch and Kibana checks run before every `opentide deploy` to Elastic, against `elasticsearch_url` and Kibana with the tenant API key:

- ES|QL is sent to `POST _query` with `| LIMIT 0` appended. A `parsing_exception` fails the rule, including a query Kibana would still accept on create (for example `WHER`). On `verification_exception`, the `FROM` sources (not a trailing `METADATA` clause) are resolved. An empty resolution deploys with a warning; a resolution that finds indices fails the rule.
- When `data_view_id` is set, `GET /api/data_views/data_view/{id}` resolves its index pattern. A data view that cannot be read (for example `404`) fails the rule: `data_view_id` must name an existing data view, and opentide never creates one.
- Aggregation fields (`suppression.group_by`, `threshold.field`, `threshold.cardinality.field`, `new_terms.fields`) are checked with `_field_caps`. Each field must exist and be aggregatable, and a `_field_caps` call that fails fails the rule. For ES|QL, `group_by` must be one of the pre-flight columns. Empty indices deploy with a warning. A rule with no explicit source skips the check with a warning.
- Custom timestamp fields (`overrides.timestamp`, `eql.timestamp_field`) are checked with `_field_caps`. Missing indices or fields not yet mapped emit a warning; a failed `_field_caps` call or a field mapped with a non-date type (anything other than `date` or `date_nanos`) fails the rule.
- Indicator match (`threat_match`) mapping fields (`threat.mapping`) are checked against `threat.index` and the rule's event sources via `_field_caps`. Unonboarded indices or fields not yet mapped emit a warning; a failed `_field_caps` call or a field mapped with a non-searchable type fails the rule.

A rule that fails is not created or updated, and the command exits `1`. Later rules are still checked. An index pattern that matches nothing still deploys, with a warning.

Bitdefender (GravityZone has no dry run; its YARA is checked offline), CrowdStrike (CQL, checked offline only) and Sysdig (Falco, which has no rule preview) return unsupported for `--live` — never fake validation. The fields on each `configurations` block, required and optional, are the [platform specs](/docs/specifications/specs/platforms/). [Platforms](../concepts/platforms.md#platform-block-schemas) links each one.

The result is a normal failure envelope, so `--json` shape does not change between
supported and unsupported platforms (an illustration: the docs check never runs `--live`):

```bash
opentide --json validate query --platform crowdstrike --live
```

```json illustrative
{
  "platform": "crowdstrike",
  "valid": null,
  "supported": false,
  "ok": false,
  "status": "failed",
  "message": "query validation not supported for crowdstrike"
}
```

The process exits `1`.
