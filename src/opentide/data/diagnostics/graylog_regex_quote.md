# graylog_regex_quote

A Graylog regex holds an unescaped double quote.

Severity: warning. Reported by the analysis engine on a Graylog query (graylog-1.0, Query diagnostics): the `query` of a `graylog` block and `.lucene` files under `--platform graylog`, in `opentide validate`, `opentide validate query`, `opentide lint`, the editor and `opentide tui`. Lucene reads a paired `"…"` in a regex as a literal string, so the quotes are not matched as characters: `/.*"c:".*/` matches `c:`, not `"c:"`. An unpaired `"` is the error `lucene_regexp` instead (Graylog's own answer is `expected '"'`).

## Example

```yaml
configurations:
  graylog:
    query: 'command_line_lc:/.*"c:".*/'
```

## How to fix

Escape each quote (`\"`) to match it as a character, or drop the quotes when the text between them is what you mean.
