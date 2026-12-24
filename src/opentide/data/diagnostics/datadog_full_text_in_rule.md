# datadog_full_text_in_rule

A detection rule's query searches every attribute with `*:term`, which Datadog refuses in a detection rule (`The syntax *: is not supported here`).

Severity: error. Reported by the analysis engine on a `datadog` block's queries (profile `rule`), in `opentide validate` and the editor; a `.datadog` file or a `system: datadog` hunt (profile `search`, Logs Search) does not report it.

Datadog's search syntax page documents `*:term` for Log Management's searches, and Logs Search takes it, but a detection rule refuses it with a 400 (`The syntax *: is not supported here`, probes `star_field_term` and `star_field_number`, #3412). `*:*` (every event) is not reported. In a `.datadog` file (profile `search`) `*:term` is allowed.

## Example

```datadog
*:mimikatz
```

## How to fix

Name the attribute the term is in: `@process.command_line:*mimikatz*`.
