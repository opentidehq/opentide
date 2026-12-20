# S1QL catalogues: sources

`fields.toml`, `values.toml`, `functions.toml`, `shortcuts.toml` and `operators.toml` are written by
[`scripts/engine/sync_s1ql_catalog.py`](../../../scripts/engine/sync_s1ql_catalog.py) (never by
hand; `--check` compares) for the S1QL 2.0 language of `opentide-s1ql`
(`specs/languages/s1ql-1.0.md` in opentidehq/specifications, ADR 0013 for the form of the files).

## What they are read from

SentinelOne's PowerQuery skill in [Sentinel-One/ai-siem](https://github.com/Sentinel-One/ai-siem),
at commit `f2bad1ab5a88544c4861f7a5da0fc3d11249cf1a` (AGPL-3.0). Four reference pages are read:

| Page | Gives |
|---|---|
| [`fields-and-schema.md`](https://github.com/Sentinel-One/ai-siem/blob/f2bad1ab5a88544c4861f7a5da0fc3d11249cf1a/plugins/s1-secops-skills/skills/powerquery/references/fields-and-schema.md) | the field paths of its tables, and the `event.type` and `event.category` values of its core table |
| [`o365-fields.md`](https://github.com/Sentinel-One/ai-siem/blob/f2bad1ab5a88544c4861f7a5da0fc3d11249cf1a/plugins/s1-secops-skills/skills/powerquery/references/o365-fields.md) | no field path: it tells the reader to discover Microsoft 365 fields on the tenant and names only the `unmapped.*` namespace and `message`. The script fails if the page gains a field table |
| [`functions-reference.md`](https://github.com/Sentinel-One/ai-siem/blob/f2bad1ab5a88544c4861f7a5da0fc3d11249cf1a/plugins/s1-secops-skills/skills/powerquery/references/functions-reference.md) | the function names and the arity of their signatures |
| [`syntax-and-operators.md`](https://github.com/Sentinel-One/ai-siem/blob/f2bad1ab5a88544c4861f7a5da0fc3d11249cf1a/plugins/s1-secops-skills/skills/powerquery/references/syntax-and-operators.md) | the shortcut fields (section 3) and the text operators with their modifiers (section 2) |

A few names are documented only in prose or in a sibling file (`registry.keyPath`, `module.path`,
`tgt.process.cmdline`, the hyphenated `detail-type`, the `Logout` value, ...). Each is an
`extra_field` or `extra_value` of the sidecar and names the file of the same checkout that holds it
(`references/pitfalls.md`, `sdl-solutions/scripts/postmortem/edr_fields.py`); the script fails if
that file does not.

## What is taken, and what is not

**Only facts are taken**: field paths, value spellings, function names, their minimum and maximum
number of arguments, shortcut names, operator names and the modifiers they accept. Names, values and
arities are facts about SentinelOne's product and are not copyrightable subject matter.

No prose and no code of the AGPL-3.0 repository is copied or shipped. Every `summary`, and every
field's `type` (the references state a type for hardly any), is written for this repository, in the
sidecar [`scripts/engine/s1ql_catalog_summaries.toml`](../../../scripts/engine/s1ql_catalog_summaries.toml),
which the script merges in. The script refuses a name without a summary and a summary without a name,
so a change upstream is read before the catalogue follows it.

Nothing copyrightable is copied, so there is no `NOTICE` or `LICENSE` file beside these catalogues
and nothing of them is listed in `pyproject.toml`'s `license-files`.

## Choices

- **Functions** are the row-level scalar functions a filter expression can call (numeric, string,
  `format`, `json_object_value`, network and URL, geolocation, time conversion and `timebucket`).
  Left out: the aggregates (`count`, `sum`, ... inside `group`), the running and overall functions
  (`running_sum`, `overall_*`), the array functions and methods (the reference says they exist in
  PowerQueries only), and `querystart`, `queryend` and `queryspan`, which read the query's time
  window, a rule body having none. `format` takes a format string and up to 50 values, so its
  maximum is 51.
- **`event.type` values** are the core table's, plus `Logout`. The HTTP methods the table gives as
  examples for URL events (`GET`, `POST`) are listed; the set is open, and an unknown value is never
  an error.
- **Fields** are a vocabulary for hover and completion. Third-party sources carry fields of their
  own, so the engine never reports an unknown field as an error or a warning: only a hint,
  `s1ql_field_near_miss`, for a near miss of a listed one. The OS-source process role
  (`osSrc.process.*`, from `threat-hunter/assets/roles.json` and `mgmt-console-api/references/WORKFLOWS.md`)
  and `src.process.netConnCount` (a sample event of `pipelines/community/transform_ocsf/`) are listed
  so that a real field is never a near miss of its `src` twin or of `netConnInCount`.
