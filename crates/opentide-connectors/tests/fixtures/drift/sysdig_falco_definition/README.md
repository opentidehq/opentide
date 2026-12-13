# Sysdig Falco definition drift fixtures: provenance

**Every file here is synthetic. None is a recorded tenant answer.**

- `compiled.json`, `compiled/*.json`: the request `opentide drift` builds for an entry of
  `platforms/sysdig.toml` on a tenant (`sysdig::kinds::falco_request`): its `kind`, `name`, `append`
  and what the file's enabled entry would send (`condition`, or `items`). `compiled/removed-append.json`
  has neither: an append the file no longer holds, expected absent.
- `held/<case>.json`: what `GET /api/secure/falco/macros/{id}` (lists likewise) answers, or `null`
  when the tenant answers `404` naming the entry. Written from the members the deploy reads
  (`id`, `name`, `append`, `origin`, `version`, `condition.condition`, `items.items`) and the
  create answer sysdig-falco-1.0 *Requests* describes (`filename`). The values are invented.
- `expected/<case>.json`: the state and the differences the read-back gives each case today, each
  checked by hand against the case, and held by `tests/drift_parity.rs`. A case that has a held
  entry also holds `sysdig::falco_unchanged`, the deploy's own check, to the same verdict.

A recorded answer replaces a synthetic one only when it is added here with its origin named in this
file. See the PR's "Unverified".
