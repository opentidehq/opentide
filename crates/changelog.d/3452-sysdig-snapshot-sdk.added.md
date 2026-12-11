#### `opentide`
- **`Workspace::sysdig_tenants` and `Workspace::sysdig_snapshot` read a Sysdig tenant's snapshot** ([#3452](https://github.com/opentidehq/opentide/issues/3452)). They return what `opentide sync sysdig` wrote into `.opentide/catalogs/sysdig/<tenant>/`, under the `workspace` feature.
  - `opentide::sysdig::SysdigSnapshot` holds a tenant's `meta` and its `snapshot`. It serialises as the files read, with `meta` beside `policies`, `rules`, `macros` and `lists`.
  - The new module also re-exports `Snapshot`, `Meta`, `Policy`, `Rule`, `Macro` and `List`, and adds `SNAPSHOT_INVALID`, the code of a file that is not what a sync writes (`Error::Configuration`).
  - `meta.url` is read without a user, password, query or fragment.
