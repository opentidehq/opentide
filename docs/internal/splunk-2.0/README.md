# Splunk 2.0 research kit

What RFC 0026 ([`../rfc-splunk-2.0.md`](../rfc-splunk-2.0.md)) was researched and verified with.
The scripts are in [`scripts/splunk_lab/`](../../../scripts/splunk_lab/).

| Path | What it is |
|---|---|
| `fixtures/` | The complete and minimal `platform::splunk::2.0` rules of the RFC |
| `goldens/` | The requests the reference mapping sends for them (create, update, disable, delete), verified on Splunk 9.4.18 and 10.6.2.5 |
| `apps/opentide_lab_actions/` | A Splunk app with one custom alert action, `soar_ticket`, for the extension and import findings (V5, V10) |
| `apps/es_stub/` | A stand-in for Enterprise Security's `notable` and `risk` actions, declared as ES declares them, so ES requests can be stored and read back; it does nothing |
| `v1-dry-run.json` | `opentide deploy --dry-run --json` (1.2.0) of the specifications' 1.0 Splunk fixture on the test corpus's tenants |
| `specifications-rfc-0026.patch` | The RFC as a commit for opentidehq/specifications (`git am`) |

Reproduce on a lab Splunk (never a production tenant: the client skips TLS verification):

```bash
cp -r docs/internal/splunk-2.0/apps/* /opt/splunk/etc/apps/ && /opt/splunk/bin/splunk restart
```

```bash
uv run python scripts/splunk_lab/experiments.py https://127.0.0.1:8089 --password <admin password>
```

```bash
uv run python scripts/splunk_lab/verify.py https://127.0.0.1:8089 --password <admin password>
```

```bash
uv run python scripts/splunk_lab/identity.py https://127.0.0.1:8089 --password <admin password>
```

`identity.py` runs V15 to V17 (the rule's UUID in `action.opentide.param.rule_id`). Offline,
`uv run python scripts/splunk_lab/goldens.py --check` checks that `goldens/` is what the reference
mapping sends for `fixtures/`, and `catalog_doc.py` prints the RFC's Appendix C from the catalog.

For a Splunk in Docker, add `--container <name>` so the scripts read its conf files with `docker exec`.
