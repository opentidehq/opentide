# datadog_ocsf_attribute

An `@ocsf.*` attribute is not an attribute of the Open Cybersecurity Schema Framework: OCSF fixes its attribute names, so a misspelling never matches an event.

Severity: warning. Reported by the analysis engine on a Datadog log search: on a `datadog` block's queries (profile `rule`) in `opentide validate` and the editor, and on a `.datadog` file or a `system: datadog` hunt (profile `search`).

Datadog Cloud SIEM puts an OCSF event under the dedicated `ocsf` attribute (`@ocsf.src_endpoint.ip`). Every name below it is OCSF's: an attribute of an event class at the root, then the attributes of the object each one holds (`src_endpoint` is a `network_endpoint`, which has `ip`, `port`, `hostname`). The engine checks each segment against the schema (OCSF 1.10: every class, object and attribute, with the Windows, Linux and macOS extensions' registry classes, objects and attributes such as `@ocsf.reg_key.path` and `@ocsf.process.euid`; a vendor's own extension is not in it) and, when the segment is one or two edits from a real one, names it. An array is addressed without an index (`@ocsf.evidences.actor.user.name`), and anything under `@ocsf.unmapped` is the producer's own, so it is not checked. A path that Datadog's own integrations write is not reported even where OCSF lacks it (the `tmp_*` scratch attributes, `@ocsf.metadata.environment.*`): a query on it matches. A warning, not an error, because an integration may add a field the schema does not have.

## Example

```datadog
@ocsf.src_endpoint.ipp:10.0.0.1
```

## How to fix

Write the attribute the schema names (`@ocsf.src_endpoint.ip`), or put a field of your own under `@ocsf.unmapped`.
