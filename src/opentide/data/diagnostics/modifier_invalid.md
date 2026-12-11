# modifier_invalid

A platform file's `[[modifiers]]` entry cannot apply as written. The message says which part and why.

Severity: error. Reported by `opentide validate` (check `configuration`) and the language server. `opentide deploy`, its dry run and `validate query --live` refuse to run on an enabled platform whose file has one, so no modifier is ever applied in part, and none is ever silently skipped.

A modifier is refused when:

- **A field is not in the platform's block.** Every key under `set`, `fill`, `prefix`, `suffix` and `unset` is a field of the rule's block for that platform, nested as the block nests it. The message lists the fields at that level.
- **A value has the wrong type,** or is not one of a field's closed set of values.
- **A `prefix` or `suffix` targets a field that is not free text,** or its value is not a string.
- **An `unset` entry is not `<field> = true`,** or it names a field the block requires.
- **It edits `status`, `enabled`, `flags`, `tenants` or `schema`.** A modifier is chosen by these fields, and they decide where and whether the rule is sent.
- **Two of its edits reach one field,** for example `set` and `prefix` on `query`, or `scheduling` and `scheduling.frequency`.
- **Its operation tables are missing or empty.** A modifier with none, or with an empty table, changes nothing.
- **Its `conditions` are wrong:**
  - they are missing, or set nothing;
  - a list is empty;
  - `default` is not `true` alone;
  - a `status` is not a `deployment.toml` status;
  - a `tenants` entry is not one of the file's `[[tenants]]`.

## Example

```toml
[[modifiers]]
conditions = { status = ["STAGNG"] }      # no such status
[modifiers.prefix]
alert.title = "Staging "                  # CrowdStrike's block has no `alert`
```

## How to fix

Follow the message: name a field of the block (`details.description` on CrowdStrike), use the field's type, give each field one edit, and name statuses and tenants that exist. The block's fields are listed in the platform's page of the docs and completed by the language server.
