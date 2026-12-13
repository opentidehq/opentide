# Carbon Black Cloud drift fixtures

**Every fixture here is synthetic.** None is a recorded answer of a Carbon Black
Cloud tenant. The report bodies in `held/` are modelled on the stand-in tenant
the deploy's cassettes use (`tests/cassettes/carbon_black/tenant.py`, itself
written from the Python suite's mocks), and the connector's own deploy code
(`crates/opentide-connectors/src/carbon_black.rs`). Which members a real tenant
adds to a report or an IOC (`link`, `field`, `visibility`, others) is not
established; see "Unverified" in the pull request that added them.

## Layout

```text
compiled.json                the body a deploy hands the Deployer (own report)
compiled/shared-report.json  the same rule, its report shared with other rules
held/<case>.json             the report `GET .../reports/<id>` answers; `null`
                             when the watchlist holds no report of that title
expected/<case>.json         {"state", "in_sync", "differences"}
cases.json                   per case: "compiled", "disabled"
```

`state` names the outcome where a case is neither in sync nor drifted
(`missing`, `lingering`). A case with a `state` lists differences only when it
is `drifted`.

## What each case holds

| Case | Class | State |
|---|---|---|
| `as_deployed` | in sync | `in_sync` |
| `description_edited_by_hand` | field edited by hand | `drifted` |
| `query_edited_by_hand` | field edited by hand (the IOC's query) | `drifted` |
| `severity_lowered_by_hand` | field edited by hand | `drifted` |
| `tag_removed_by_hand` | field edited by hand | `drifted` |
| `value_added_on_the_tenant` | member added on the tenant (a second query value in the IOC) | `drifted` |
| `rule_absent` | rule absent | `missing` |
| `disabled_still_held` | a disabled rule: Carbon Black Cloud disables by deleting, so a held report lingers | `lingering` |
| `disabled_and_gone` | a disabled rule, absent | `in_sync` |
| `severity_read_as_a_float` | read-form quirk: `8.0` for `8` | `in_sync` |
| `timestamp_is_the_deploys_own` | read-form quirk: the report's `timestamp` is the deploy's | `in_sync` |
| `tags_in_another_order` | read-form quirk: tags are a set | `in_sync` |
| `members_the_tenant_writes` | read-form quirk: members a deploy sends back whole (`link`, `visibility`), an IOC without its `field` | `in_sync` |
| `shared_report_as_deployed` | a report shared with another rule: its IOC and tags are kept | `in_sync` |
| `shared_report_ioc_order` | IOC order is not drift | `in_sync` |
| `shared_report_keeps_a_higher_severity` | a shared report keeps the severity another rule raised | `in_sync` |
| `shared_report_ioc_removed_by_hand` | the rule's IOC taken out of a shared report | `drifted` |
| `shared_report_description_of_another_rule` | a deploy writes its own rule's description over a shared report's | `drifted` |
| `shared_disabled_ioc_still_held` | a disabled rule whose IOC is still in a shared report | `lingering` |
| `shared_disabled_ioc_gone` | a disabled rule whose IOC is out of the shared report | `in_sync` |
