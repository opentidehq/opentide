# harfanglab_yara_unreadable

`opentide doctor --live` found that a HarfangLab tenant's API token may not read YARA files.

Severity: warning. Reported by `opentide doctor --live` (its `tenant_setup` check) after the tenant's `connectivity` passed, which reads the Sigma rules. The check reads one YARA file (`GET /api/data/threat_intelligence/YaraFile/?limit=1`) and never writes. A refusal (HTTP `401` or `403`) is this warning, not a failure, since a workspace may deploy Sigma rules alone; `opentide deploy` of a YARA rule with the token is refused. Another error status fails `tenant_setup`. The token's write permission on YARA files is then not checked (`harfanglab_write_unconfirmed`).

## Example

```text
harfanglab_yara_unreadable: the API token may not read YARA files (HTTP 403): a deploy of YARA rules with it would be refused
```

## How to fix

For a workspace with YARA rules, give the API token's user a role that may read, create, update and delete YARA files in the HarfangLab console, then run `opentide doctor --live` again. A workspace with Sigma rules alone may leave the warning.
