# graylog_rule_adopted

A Graylog rule with no recorded id was found on the tenant by its opentide marker, and adopted: its id is recorded.

Severity: warning, logged only: it does not raise the warnings exit code. Reported by `opentide deploy` on a `graylog` block (`platform::graylog::1.0`), in every run, when deployment state (and, in a pull or merge request run, the inflight id record) holds no id for the rule on the tenant, or holds one whose definition Graylog answers `404 Event definition <id> doesn't exist`. Before it creates anything, deploy lists the tenant's event definitions (`GET /api/events/definitions/paginated`, 100 a page, unfiltered, one listing per tenant per run) and looks for the rule's marker: the tag `opentide.<uuid>` (7.2 and later), or the description's last line `opentide: <uuid>` (every version; before 7.2 the only marker). Exactly one definition held it, so deploy took that definition as the rule's: its scope was read, it was updated (or disabled, or deleted, as the strategy says), and its id recorded as a create's. A staging run of a pull request whose recorded id was lost (a fork, a rerun before the record was published) therefore updates the definition it created before instead of creating a second one.

## Example

```text
graylog_rule_adopted rule_id=65f1c0de2a3b4c5d6e7f0001
```

## How to fix

Nothing to fix. If the definition found is not this rule's (someone copied the marker onto another definition), remove the tag or the last description line from that definition in Graylog, forget its id in `.opentide/states/deployment/<uuid>.json`, and deploy again.
