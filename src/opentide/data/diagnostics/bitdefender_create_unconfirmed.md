# bitdefender_create_unconfirmed

A GravityZone create got no answer, and its retry found the name already taken.

Severity: error. Reported by `opentide deploy` on a `bitdefender` tenant. The first `createCustomRule` was sent and got no answer (a timeout, a reset or a cut-off response), so deploy sent it once more; the retry got no answer either, could not be sent (its connection refused), or GravityZone refused it because a rule of that name exists. The first create may have succeeded, but its rule id never reached opentide. When the retry was refused for its name, deploy lists the company's custom rules and adopts the one that carries the rule's opentide marker (`bitdefender_rule_adopted`), which is the first create; this code means no rule carries it, or the listing failed (a `bitdefender_rule_lookup_failed` warning), so nothing was recorded in `.opentide/states/deployment/`. A retry with no answer is not looked up: the next run's lookup adopts the rule. A first create that was never sent (its connection or the tenant's certificate refused) is `bitdefender_tenant_unreachable`, never this code.

## Example

```text
bitdefender_create_unconfirmed: the first create of 'Office application spawns encoded PowerShell'
got no answer and the retry found the name taken
```

## How to fix

Find the rule by its name in the GravityZone console (Incidents, Custom rules). Delete it and deploy again, or record its 24-hex id under `platforms.bitdefender.<tenant>` in the rule's `.opentide/states/deployment/<uuid>.json` and commit it.
