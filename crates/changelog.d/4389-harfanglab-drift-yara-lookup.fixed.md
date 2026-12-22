#### `opentide-connectors`
- **HarfangLab's auditor finds a YARA file by its marker** ([#4389](https://github.com/opentidehq/opentide/issues/4389); [harfanglab-1.0 1.18](https://github.com/opentidehq/specifications/blob/main/specs/platforms/harfanglab-1.0.md#drift-read-back)). A YARA read-back whose `rule_id` is the rule's uuid has no binding: the auditor looks the file up by its marker, as deploy does, and reads the one candidate. It does the same after a recorded id answers `404` and the complete listing holds that id in no source. It lists each tenant's files once per run and forgets them in `begin_run`, so `HarfangLab` now holds that state and is built with `HarfangLab::default()`, not as a unit value.
  - `AuditRequest` gains `uuid`, the rule's `metadata.uuid`, which `opentide drift` always sets.
  - `Audit` gains `found`, the tenant's id of a rule the request named no binding for and the platform found another way; `opentide drift` reports it as the finding's `remote_id`.
  - `harfanglab::names_yara_source` says whether a tenant names a YARA source.
  - `AuditError` gains `code`, and `AuditError::coded` builds an `unreadable` failure whose reason is the code: `harfanglab_rule_duplicated` or `harfanglab_rule_lookup_failed`.
  - A struct literal of any of these types now needs the new field, `None` where there is nothing to give.
