# graylog_schema_field

A field in a Graylog query is one letter away from a field of the Graylog Schema, or the field in another case, and is not that field.

Severity: warning. Reported by the analysis engine on a Graylog query (graylog-1.0, Query diagnostics): the `query` of a `graylog` block and `.lucene` files under `--platform graylog`, in `opentide validate`, `opentide validate query`, `opentide lint`, the editor and `opentide tui`, at the field name, with the schema field it is close to as the suggestion. Graylog Illuminate normalises log sources to the Graylog Schema, so a misspelt schema field matches nothing. The schema is open: a name far from every schema field is a custom field and is not reported, and neither are Graylog's built-in message fields, `_exists_` or a name with a wildcard. A name is a near miss when it is the schema field in another case, or one edit from it (a swapped pair is one edit), and is not likely a field of its own: a plural or singular of the field (`source_ips`), the field without or with an underscore (`username`), the HTTP header's spelling `http_referer`, a digit added or changed, and a letter added, removed or replaced in a word of four letters or fewer (`event_id` beside `event_uid`) are not reported. A field declared in the `columns` of a `graylog` log source in `visibility.toml` is not reported, whatever its spelling relative to the schema (the match is exact and case-sensitive); see [Columns](../usage/configuration.md#columns). This is the offline counterpart of `graylog_unknown_field`, which the tenant reports when no index maps the field.

## Example

```yaml
configurations:
  graylog:
    query: soruce_ip:10.0.0.1
```

```text
`soruce_ip` is not a field of the Graylog Schema; did you mean `source_ip`? A field the schema lacks matches nothing unless the messages hold it
```

## How to fix

Use the suggested field (`source_ip:10.0.0.1`). If the name is right and your messages hold it, it is a custom field that happens to sit one edit from a schema field: declare it in the `columns` of a `graylog` log source in `.opentide/configurations/visibility.toml` (`soruce_ip = { type = "ip" }`), and the check leaves it alone. The values of the GIM fields (`gim_event_category`, `gim_event_type`) are not checked.
