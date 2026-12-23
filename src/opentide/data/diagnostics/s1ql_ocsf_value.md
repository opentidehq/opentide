# s1ql_ocsf_value

A literal compared with an OCSF enum attribute in an S1QL query (`severity_id`, `class_uid`, any `*_id`) is not one of the numbers OCSF defines for it, so no OCSF-normalised event carries it.

Severity: hint. Reported by the analysis engine on an S1QL 2.0 query (profile `rule`): on a `sentinel_one` block's `single_event.query` and `sub_queries[].query` in `opentide validate` and the editor, and on a `.s1ql` file. A hint never fails a run.

SentinelOne AI SIEM normalises third-party data to the Open Cybersecurity Schema Framework and stores the OCSF attributes at the event root, with no prefix. An OCSF `*_id` attribute holds one number of a fixed list (`severity_id`: 0 to 6 and 99; `class_uid`: the uid of an event class, `3002` for Authentication; `type_uid`: `class_uid * 100 + activity_id`). A rule does not name the class it reads, so at the event root a value is reported only when no class has it. The root is shared with other sources, which may have a field of the same name, so this is a hint and not a warning.

Each literal of `=`, `==`, `!=`, `in` and `in:anycase` is checked, those of a list one by one. A quoted number is the number (`'4'` is `4`). A string that is the caption of one number (`severity_id = 'High'`) has that number suggested. An ordering (`severity_id >= 4`), `true`, `false`, `null`, `*`, another field, a call and arithmetic are not checked, nor is a field with an accessor or one under a root SentinelOne's own fields use (`src`, `tgt`, `event`, `url`, ...). The name attributes (`class_name`, `severity`) are not checked either: other sources write their own text under those names. The uids of a vendor's own OCSF extension (a `class_uid` from 400000, such as SentinelOne's alerts at `99602001`, a `type_uid` from 40000000, a `category_uid` from 30) are not checked, because OCSF's catalog does not hold them.

## Example

```text
severity_id = 7
```

## How to fix

Use a number OCSF lists (`severity_id in (4, 5)`), and write a caption as its number (`severity_id = 4` for High). If the field is the producer's own and not the OCSF attribute, leave it.
