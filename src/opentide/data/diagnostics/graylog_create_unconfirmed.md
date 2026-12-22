# graylog_create_unconfirmed

A Graylog create got no answer, so the definition may exist without a binding.

Severity: error. Reported by `opentide deploy` on a `graylog` block (graylog-1.0). `POST /api/events/definitions` got no answer (a timeout, a reset), or answered no id. The create may have succeeded, but its id never reached opentide, so nothing was recorded. Titles are not unique, so deploy does not retry in the run, which could create a second definition, and the listing it made before the create cannot settle it. The definition carries the rule's opentide marker (the tag `opentide.<uuid>` on 7.2 and later, the description's last line `opentide: <uuid>` before), so the next run finds it by that marker and adopts it (`graylog_rule_adopted`), or creates it if Graylog kept none.

## Example

```text
graylog_create_unconfirmed: the create of "mshta remote script" got no answer, so Graylog may have saved the definition with an id opentide does not know. It was not sent again, since titles are not unique and a second create could make a copy. The definition carries the tag opentide.00000000-0000-4000-8003-000000000061: the next deploy finds it by that marker and adopts it, or creates it if Graylog kept none
```

## How to fix

Deploy again. Nothing is deleted or recorded by hand: the rerun adopts the definition if Graylog kept it. If the rerun reports `graylog_rule_duplicated`, delete all but one of the definitions it names.
