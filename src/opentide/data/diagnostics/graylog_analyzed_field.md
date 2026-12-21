# graylog_analyzed_field

A regex, wildcard or range applies to Graylog's analysed message field.

Severity: warning. Reported by the analysis engine on a Graylog query (graylog-1.0, Query diagnostics): the `query` of a `graylog` block and `.lucene` files under `--platform graylog`, in `opentide validate`, `opentide validate query`, `opentide lint`, the editor and `opentide tui`. `message`, `full_message` and the Graylog Schema's `text/standard` fields (`http_url_analyzed`, `http_user_agent_analyzed`) are tokenised and lower-cased, so a regex or wildcard matches single tokens, never the whole value. A field declared in the `columns` of a `graylog` log source in `visibility.toml` takes its declared type instead: `text` is analysed, any other type is not, even when the schema types that name as `text` (see [Columns](../usage/configuration.md#columns)); `message` and `full_message` stay analysed.

## Example

```yaml
configurations:
  graylog:
    query: message:/.*powershell -enc.*/
```

## How to fix

Match a keyword field the pipeline extracts, or search the words as a phrase (`message:"powershell -enc"`).
