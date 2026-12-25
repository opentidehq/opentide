# kql_table_misspelt

A KQL table is not one the engine knows or the workspace declares, but is a near miss of one that is (one edit for a name of up to seven characters, two for a longer one, and not a custom `_CL` table): most likely a typo, unless the workspace saved a function of that name.

Severity: error where the workspace declares its `sentinel` log sources in `visibility.toml`, or where only the case is wrong; warning otherwise, because nothing then tells a typo from a function the workspace holds (`ADOAuditLogs`, a function one of Microsoft's solutions saves, is two letters from `AEWAuditLogs`). Reported by the analysis engine in a KQL query under `sentinel`, at the table's name: the error by `opentide validate` (its `queries` check) and `opentide validate query`, the warning by `opentide lint` (its `queries` check); an editor running `opentide lsp start` shows both. It never applies to a `_CL` table, to a `let` binding or a function the engine knows, or to a name further from every known table than the bound: those are `kql_unknown_table`, a warning, because a Sentinel workspace holds tables and functions no catalog lists (`Sysmon` is a parser function two edits from `Syslog`, so it is not reported here). A match that differs only in case, `_`, `-` or spaces counts as no edit at all, so `SIGNINLOGS` is reported. Under `microsoft_defender` an unknown table is already an error, `kql_unknown_table`, with the same suggestion.

KQL names are case-sensitive ([#3405](https://github.com/opentidehq/opentide/issues/3405)). A catalog table or ASIM parser written in another case is this error under every dialect, with the exact name as the suggestion. That includes names that start with a lowercase letter (`securityevent`, `_im_networksession`). Without `visibility.toml`, other lowercase names are left alone, because they may be workspace functions. A `let` binding of that name is not reported, nor is a log source the workspace declares by exactly that name (a pattern such as `Sec*` does not count). If a workspace saves a function whose name is a catalog table's in another case, declare it in `visibility.toml`.

The nearest table comes from the tables the workspace declares in visibility.toml first, then from the engine's catalog. Only a name a query can write bare (`[A-Za-z_][A-Za-z0-9_]*`) is suggested: a declared display name such as `Azure Activity` is never offered.

## Example

```kusto
SecurityEvnt   // one letter from SecurityEvent
| where EventID == 4625
```

## How to fix

Correct the name to the table in the message (`did you mean 'SecurityEvent'?`). If the workspace really holds a table or function by that name, declare it as a log source in `visibility.toml` so it is known (the editor offers this as a quick fix), or, for a workspace that already declares some, run `opentide validate --queries warn` to report it as a warning:

```toml
[[logsources]]
name = "SecurityEvnt"
description = "A workspace table whose name is this close to a known one."
system = "sentinel"
```
