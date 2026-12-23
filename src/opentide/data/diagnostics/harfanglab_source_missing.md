# harfanglab_source_missing

`opentide doctor --live` found that a HarfangLab tenant setup names a source that is not on the tenant, or is a source of the other kind.

Severity: error, which fails `tenant_setup`, except for the deprecated `source_id`: it stands for both kinds, so a `source_id` that is a source of the other kind is a warning naming the kind's own key, since a workspace of the other kind alone deploys with it. Reported by `opentide doctor --live` (its `tenant_setup` check) after the tenant's `connectivity` passed. The check reads the Sigma source (`sigma_source_id`, else `source_id`) at `GET /api/data/threat_intelligence/SigmaSource/{id}/` and the YARA source (`yara_source_id`, else `source_id`) at `GET /api/data/threat_intelligence/YaraSource/{id}/`, and never writes. A JSON `404` with a `detail` is this error, reported at the key that named the source. HarfangLab answers the same way for a source of the other kind, so the check then reads the id at the other kind's endpoint. When a source is found there, the message names it with the key that takes it. `opentide deploy` of that kind to the tenant is refused (a YARA file whose source is a Sigma source is answered with an HTTP `500`).

## Example

```text
harfanglab_source_missing: yara_source_id = "1d0c…" names no YARA source on the tenant: a deploy of YARA files to it would be refused; it is a Sigma source, which sigma_source_id names
```

## How to fix

Set the key to the id of a source of its kind, as the HarfangLab console lists it. For a source of the other kind, move the id to the key the message names and set the key it was in to the right source. Then run `opentide doctor --live` again.
