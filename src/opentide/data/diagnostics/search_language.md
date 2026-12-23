# search_language

A search under `response.procedure.searches` sets `language` with a `system` other than `elastic`, or to a value that is not one of Elastic's languages.

Severity: error. Reported by `opentide validate` (schema check) and an editor running `opentide lsp start`, at the search's `language`. Elastic is the one system with several query languages, so its searches name theirs: `kuery` (Kibana KQL), `lucene`, `eql` or `esql` (ES|QL). With any other platform the `system` alone gives the language, and a system opentide does not know has none to check.

## Example

```yaml
response:
  procedure:
    searches:
      - purpose: Parent processes of the alerting process
        system: elastic
        language: kql        # Kibana KQL is written `kuery`
        query: 'process.name : "cmd.exe"'
      - purpose: The same process in Sentinel
        system: sentinel
        language: kuery      # Sentinel searches are always KQL
        query: DeviceProcessEvents | where FileName == "cmd.exe"
```

## How to fix

With `system: elastic`, write `kuery`, `lucene`, `eql` or `esql`. With any other `system`, remove `language`. An Elastic search without `language` is valid, but `opentide validate` cannot check its query.
