# exabeam_rule_adopted

An Exabeam rule with no recorded id was found on the tenant by its `opentide:` marker, and adopted: its id is recorded.

Severity: warning, logged only: it does not raise the warnings exit code. Reported by `opentide deploy` on an `exabeam` block (`platform::exabeam::1.0`), in every run, when deployment state (and, in a pull or merge request run, the inflight id record) holds no id for the rule on the tenant. Before creating anything, deploy lists the tenant's rules (`GET /correlation-rules/v2/rules`, unfiltered, one listing per tenant per run) and looks for the rule whose `description` ends with the line `opentide: <uuid>` with the rule's uuid (the last non-empty line, exact case). Exactly one rule held it, so deploy took that rule as the rule's: it was updated (or disabled, or deleted, as the strategy says) by its id, with no name check, and its id recorded as a create's. A staging run of a pull request whose recorded id was lost (a fork, a rerun before the record was published) therefore updates the rule it created before instead of creating a second one. A recorded rule whose `PUT` answers `404` is looked up the same way before it is created again.

## Example

```text
exabeam_rule_adopted rule_id=016dbc1d-a727-43df-a143-9546dcc81a5a
```

## How to fix

Nothing to fix. If the rule found is not this rule's (someone copied the marker line onto another rule), remove the line `opentide: <uuid>` from that rule's description in the Exabeam console, forget its id in `.opentide/states/deployment/<uuid>.json`, and deploy again.
