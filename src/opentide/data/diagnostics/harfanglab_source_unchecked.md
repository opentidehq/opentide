# harfanglab_source_unchecked

`opentide doctor --live` could not check a source a HarfangLab tenant setup names.

Severity: warning. Reported by `opentide doctor --live` (its `tenant_setup` check) when the read of a source (`GET /api/data/threat_intelligence/SigmaSource/{id}/` or `.../YaraSource/{id}/`) answers anything other than the source (a `2xx` JSON object) or a JSON `404` that says it is missing (`harfanglab_source_missing`). That includes a refusal (`401`, `403`), a `404` that is not JSON (a route the tenant does not serve), `429` once the retries are spent, and a server error. It is never a pass: the source may or may not be there. What HarfangLab answers a token without permission to read a source is not yet recorded.

## Example

```text
harfanglab_source_unchecked: the YARA source yara_source_id = "1d0c…" could not be checked: reading it answered HTTP 403
```

## How to fix

Check that the source is listed in the HarfangLab console under the id the tenant setup names. If the answer was a refusal, give the API token's user a role that may read the sources ("YARA, Sigma EDR, IOC & driver block list engines", under "Threat intelligence"). Then run `opentide doctor --live` again.
