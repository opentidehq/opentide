# Google SecOps drift fixtures: provenance

**Every file here is synthetic. None is a recorded tenant answer.** They were written from the
platform spec (`platforms/google-secops-1.0.md`), the connector's deploy code
(`crates/opentide-connectors/src/google_secops/`) and Google's published REST reference
(`projects.locations.instances.rules` and `.rules.deployments`). No Google SecOps tenant was read
to make them. The members Google writes itself (`etag`, `revisionId`, `revisionCreateTime`,
`createTime`, `author`, `severity`, `metadata`, `compilationState`, `type`, `referenceLists`,
`allowedRunFrequencies`, `displayName`; on the deployment `executionState` and
`lastAlertStatusChangeTime`) are the ones `unchanged` already names as ignored, in the forms
Google's reference documents, not forms seen on a tenant.

Layout (the specifications' `fixtures/drift/`):

| Path | Holds |
|---|---|
| `compiled.json` | The body a deploy plans: `text`, `name` and `run_state` (`mask`, `body`), as `compile_deployment` writes them. `sections` is left out: the read-back never reads it. The text is a short synthetic rule so that a difference is printed whole (a value is cut at 240 characters). |
| `compiled/<name>.json` | `preview` (alerting off), `frequency` (`runFrequency`), `schedule` (`runFrequency` and `scheduleCustomizations`), `disable` (a DISABLEMENT's disabled run state) |
| `held/<case>.json` | `{"rule": <GET rules/<id>>, "deployment": <GET rules/<id>/deployment>}`, the two answers the read-back reads |
| `expected/<case>.json` | `{"in_sync", "differences"}` |
| `cases.json` | per case `compiled`, `disabled`, and `scope` (the tenant's data access scope, which no body carries) |

States that are not a set of differences (`missing`, `lingering`, `unreadable`, `not_reached`)
cannot be written as `expected/<case>.json` (`in_sync` is true exactly when `differences` is
empty), so they are held by `tests/drift_readback_google_secops.rs` over a stand-in tenant and by
the unit tests of `src/google_secops/audit.rs`.

Cases: the in-sync ones are one per read-form quirk (Google leaves a `false` out; the latest revision
whatever its `revisionId`; a `runFrequency` the block does not name is the rule's own; a scope held by
project number; a schedule as Google stores it; a DISABLEMENT held disabled, and an archived one). The
drifted ones are one per difference class (text edited by hand, disabled by hand, alerting turned on,
archived, a scope added or removed on the tenant, a frequency changed or missing, a schedule member
added on the tenant, a DISABLEMENT enabled by hand) and two for a member in a form Google does not
document, which reads as changed.
