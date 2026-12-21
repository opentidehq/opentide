# s1ql_ocsf_field

A field path in an S1QL query is not an OCSF attribute path but is one edit from one: OCSF fixes its attribute names, so a misspelling never matches an OCSF-normalised event.

Severity: hint. Reported by the analysis engine on an S1QL 2.0 query (profile `rule`): on a `sentinel_one` block's `single_event.query` and `sub_queries[].query` in `opentide validate` and the editor, and on a `.s1ql` file. A hint never fails a run.

SentinelOne AI SIEM normalises third-party data to the Open Cybersecurity Schema Framework and stores the OCSF attributes at the event root, with no prefix (`actor.user.name`, `severity_id`, `src_endpoint.ip`), next to SentinelOne's own fields and the producer's `unmapped.*`. That root is shared, so its namespace is open and a path OCSF does not know is not reported for that alone. The hint is for the near miss only: a path of two or more segments, not under a root SentinelOne's own fields use (`src`, `tgt`, `event`, `url`, ...), in which one segment is one edit (two from 16 characters, counted as written, case significant) from an attribute of OCSF 1.10 at that place (the event root for the first segment, otherwise the attributes of the object above it), and which resolves whole once corrected. A one-segment name, a path below a plain value (`severity_id.foo`), a path with an accessor, an escape, a hyphen join or a `:`, and a path far from every attribute get no hint. A path under SentinelOne's own roots that is near a catalogued field is `s1ql_field_near_miss` instead; a field has one finding.

## Example

```text
actor.usr.name = 'alice'
```

## How to fix

Write the attribute the hint names (`actor.user.name`). If the field is the producer's own, it is not an OCSF attribute: leave it, or write it under `unmapped.` where the data source puts its own fields.
