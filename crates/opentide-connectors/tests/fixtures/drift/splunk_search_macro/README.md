# Splunk search macro drift fixtures: provenance

**Every file here is synthetic. None is a recorded tenant answer.**

Written in this repository for the kind `splunk_search_macro` ([drift 1.15](../../../specs/drift.md#the-starting-kinds), [splunk-macros-1.0](../../../specs/platforms/splunk-macros-1.0.md#drift), [RFC 0033](../../../rfcs/0033-splunk-search-macros.md)) before opentide implements it, against opentidehq/opentide at commit `c887ea66b59a6f1665474235346f3d1a4623ce32` (`development`). The implementation copies them into its own tests; they are not copied from it.

- `compiled.json`, `compiled/global.json`: what deploy would send for an entry of `platforms/splunk.toml` on `splunk-prod`, keyed by `app`, `name` and `arity`, with the managed fields (`args`, `definition`, `iseval`, `validation`, `errormsg`, `description`, `sharing`) as the file states them (`args` as a list, `iseval` as a boolean). `cases.json` maps the `global_*` cases to `compiled/global.json`.
- `held/<case>.json`: what `GET /servicesNS/nobody/<app>/configs/conf-macros/<stanza>?output_mode=json` answers, Splunk's entry envelope with `content` and `acl`, or `null` when Splunk answers `404` `Could not find object id=<stanza>`. Shaped from the Splunk REST documentation and Splunk's Python SDK, not from a tenant (splunk-macros-1.0, *Unverified*). The values are invented.
- `expected/<case>.json`: the state and differences splunk-macros-1.0's unchanged check gives each case, held by `scripts/test_platform_splunk_macros.py`'s reference reading of it. An entry the answer places in another app (`acl.app`) is not this identity's stanza: `missing`.
- `reverse/` at commit `c887ea66b59a6f1665474235346f3d1a4623ce32`: one held value per field and the TOML text the reverse mapping writes into the entry, or the `reason_code` that refuses it (`sharing` `user`, `disabled`, `owner`).

A recorded answer replaces a synthetic one only when it is added here with its origin named in this file.
