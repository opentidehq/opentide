# harfanglab_write_unconfirmed

`opentide doctor --live` could not confirm that a HarfangLab tenant's API token may write Sigma rules or YARA files.

Severity: warning. Reported by `opentide doctor --live` (its `tenant_setup` check) after the tenant's `connectivity` passed. The check never writes: it sends `OPTIONS` to the Sigma rules endpoint (`/api/data/threat_intelligence/SigmaRule/`) and to the YARA files endpoint (`/api/data/threat_intelligence/YaraFile/`), and reads the `actions` the answer lists. A `POST` action there confirms the token may create rules of that kind. An answer without it (no `actions`, another status, or an answer that is not JSON) confirms nothing and denies nothing, so it is a warning, not a failure: `opentide deploy` is what finds out, and a token that may not write is refused there with HTTP 403.

## Example

```text
harfanglab_write_unconfirmed: the API token's permission to write YARA files is not confirmed: the tenant's OPTIONS answer (HTTP 200) lists no POST action
```

## How to fix

Give the API token's user a role that may create, update and delete Sigma rules and YARA files in the HarfangLab console, then run `opentide doctor --live` again. A tenant whose answer never lists its actions keeps this warning: confirm the role in the console, then deploy.
