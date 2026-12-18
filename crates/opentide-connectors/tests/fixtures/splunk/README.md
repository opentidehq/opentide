# Splunk fixtures: provenance

`throttled_saved_search.atom.xml` is a **recorded** tenant answer: `GET /servicesNS/nobody/search/saved/searches/<name>` on Splunk Enterprise 10.6.1.1 (`splunk/splunk:10.6.1`, a throwaway container) for a correlation search whose `alert.suppress` is on (`alert.suppress.period` `1h`, `alert.suppress.fields` `host`). The real answer holds about 220 settings; this copy keeps the structure (feed, one entry, its links and `s:dict`) and only the settings a deploy sends or reads (`search`, `cron_schedule`, `is_scheduled`, `disabled`, `description`, `actions`, `alert*`, `dispatch.*_time`, `action.correlationsearch.enabled`/`label`). The host in its ids is `splunk.invalid`. No credential is in it.

The refusal it is held against, recorded on the same instance (`POST` to the saved search while `alert.suppress` is on):

- `alert.suppress.period=` alone: HTTP 400 `Error while validating alert.suppress.period: suppression relative time cannot be the empty string`.
- `alert.suppress=0&alert.suppress.period=` in one request: accepted.
- `alert.suppress=0` first, then `alert.suppress.period=`: accepted.

## `macros/`: search macros (splunk-macros-1.0, #3554)

Copied from opentidehq/specifications (draft PR #209, commit `5169565`): the request goldens `splunk-macro-*.api.json` and the read answer `splunk-macro-args.get.json` from `fixtures/platforms/splunk/`, and the state files of `fixtures/deployment/splunk-macros/` under `state/`. They are **synthetic**: the spec's wire is documented, not probed on a tenant. `tests/splunk_macros.rs` holds the connector's requests and its state-file reader to them.
