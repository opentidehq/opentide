# graylog_schema_field

A field in a Graylog query is one or two letters away from a field of the Graylog Schema, and is not that field.

Severity: warning. Reported by the analysis engine on a Graylog query (graylog-1.0, Query diagnostics): the `query` of a `graylog` block and `.lucene` files under `--platform graylog`, in `opentide validate`, `opentide validate query`, `opentide lint`, the editor and `opentide tui`, at the field name, with the schema field it is close to as the suggestion. Graylog Illuminate normalises log sources to the Graylog Schema, so a misspelt schema field matches nothing. The schema is open: a name far from every schema field is a custom field and is not reported, and neither are Graylog's built-in message fields, `_exists_` or a name with a wildcard. A name is a near miss within one edit, or two edits from 16 characters, ignoring case. This is the offline counterpart of `graylog_unknown_field`, which the tenant reports when no index maps the field.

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

Use the suggested field (`source_ip:10.0.0.1`). If the name is right and your messages hold it, it is a custom field that happens to sit one edit from a schema field; the check cannot tell it from a typo, so rename it or accept the warning. The values of the GIM fields (`gim_event_category`, `gim_event_type`) are not checked.
