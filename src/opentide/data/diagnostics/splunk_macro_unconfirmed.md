# splunk_macro_unconfirmed

A Splunk macro create got no answer, or a server error, and a read did not show it landed.

Severity: error. Reported by `opentide deploy` on a `[[macros]]` entry of `.opentide/configurations/platforms/splunk.toml` (splunk-macros-1.0, Deploy to Splunk). A create (`POST .../configs/conf-macros`) that timed out, lost its connection once sent, or was answered `5xx` is followed by one read of the stanza: a stanza of the app with the content sent is the create landing, whatever its owner (a create through `servicesNS/nobody` leaves the token's user as the owner, which the sharing call that follows every create gives to `nobody`), and is recorded. Anything else is this code, and the create is never sent again, which could make two writes race. Nothing is recorded in the state file.

## Example

```text
splunk_macro_unconfirmed: create macro 'corp_hosts' in app search: no answer, and the tenant does not show it
```

## How to fix

Look at the macro in Splunk Web (Settings, Advanced search, Search macros). If it is there as the entry says, record it in `.opentide/states/splunk-macros/<tenant>.json`; if not, deploy again.
