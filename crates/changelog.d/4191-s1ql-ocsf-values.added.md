#### `opentide-s1ql`
- **`s1ql_ocsf_value` reports a value OCSF does not define** ([#4191](https://github.com/opentidehq/opentide/issues/4191), specs/languages/s1ql-1.0.md 1.3). A hint (`suggests Replacement`) for each literal compared by `=`, `==`, `!=`, `in` or `in:anycase` with an OCSF enum attribute that no event class's enum holds (`severity_id = 7`). A quoted number is the number; a caption that one number has is suggested as that number. Hover on a number of an OCSF enum attribute gives its caption.
#### `opentide-ocsf`
- **Checks shared by the OCSF engines** ([#4191](https://github.com/opentidehq/opentide/issues/4191)).
  - `is_unheld_extension_uid`: whether a uid belongs to an extension the catalog lacks (moved from `opentide-datadog`, whose findings are unchanged)
  - `listed` and `LIST_LIMIT`: an enum's values as a message writes them
  - `Resolved::captions`: every caption of an id's numbers, where the event classes differ on one
#### `opentide-core`
- **API: `codes::S1QL_OCSF_VALUE`**, the 27th `s1ql_*` code.
