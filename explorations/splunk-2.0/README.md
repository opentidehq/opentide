# Splunk 2.0 blocks on a live Splunk

An exploration, not product code, and never meant to merge. Seventeen rules written by hand in the
`platform::splunk::2.0` format ([RFC 0030](https://github.com/opentidehq/specifications/blob/main/rfcs/0030-splunk-2.0-saved-searches.md))
are compiled by the specifications repository's reference mapping, pushed to Splunk Enterprise
9.4.18 and 10.9.0.3 over REST, left to run, and read back. Run on 2026-12-24.

**No real Enterprise Security was used.** Splunk gives its installer to customers and sales trials
only. `app/lab_es` is a stand-in: it has actions named `notable` and `risk` that take the same
parameters and write to indexes of the same names. It shows what Splunk stores, schedules and hands
to such an action. It cannot show what Enterprise Security does with it.

## Verdict

The shape is right: one block is one saved search, all settings are sent on every write, and what
was sent reads back. Of the first 17 rules, 16 deployed and one was refused. Running them, rather
than only storing them, is what found the mistakes below. They are corrected in splunk-2.0 2.5.

## What was wrong

| # | Seen on both versions | Correction |
|---|---|---|
| 1 | The written subject of a mail was stored and ignored: every mail said `Splunk Alert: <name>` | Deploy sends `useNSSubject = 1`, as Splunk Web does |
| 2 | A schedule with actions and no `trigger` ran them on every run, with no results too | `splunk_trigger_missing` |
| 3 | `mode: each_result` with a throttle and no fields is a `400` | `splunk_throttle_fields_missing` |
| 4 | `summary_index` turns the schedule continuous whatever is sent, so drift would never end | `splunk_continuous_forced` |
| 5 | `rss` never writes a feed for a name with a space, so for no `- Rule` name | `splunk_rss_name` |
| 6 | Cron names (`SUN`), macros, `*/90`, a latest before its earliest are refused; `0 0 31 4 *` only by 10.9 | Refused offline |
| 7 | `drops by` and `rises by` take a percentage, which the schema refused | `threshold: 50%` |
| 8 | A rule whose first deploy used another account would have been an identity conflict for ever | Found by its key and name, whoever owns it |

## What was missing

- **Index time.** `index_earliest` and `index_latest`. A search on index time caught an event that arrived ten hours late; the same search on event time missed it.
- **The entity of a finding, and a message per risk object.** `notable._entities` and `risk_message`, from Splunk's published content schema. A finding has exactly one entity; every other one is a risk object.
- **Tokens.** In a webhook, mail or custom action, `$dest$` becomes an empty text without an error; `$result.dest$` works. Splunk's own Enterprise Security content does write `$dest$`, but only for `notable` and `risk`.
- **The report texts of a mail**, which Splunk uses for `when: always`.
- **What the token's account needs**: three schedule capabilities, whose absence Splunk reports as an "unsupported argument". A saved search whose account is removed stays listed as scheduled and never runs again.

## Easy to get wrong, now advisories

- A custom `condition` decides if the alert fires, not which results it holds: with `each_result`, objects under the threshold got findings too.
- `number of hosts` is 0 after `stats`.
- A throttle on a field the query does not output throttles everything after the first alert.
- One entity in both `_entities` and `_risk` is scored twice.

## What held

- Read-back equals what was sent, for quotes, backslashes, `%`, Unicode and comments too. Two exceptions: `summary_index` above, and a custom action's text `yes`, which reads back `1` though the action receives `yes`.
- Taking a complete block down to the smallest one resets every setting opentide owns.
- Rename, lookup by UUID, disable, delete. An update keeps the owner and the sharing.
- Risk rules added up per object in `index=risk`, and a risk incident rule over them raised findings (stand-in).
- A custom action declared in the workspace got its lists, booleans, defaults and tokens.
- Real-time and windowed real-time, throttle groups, one call per result with 60 results.
- A role with only the documented capabilities can create, update and delete.

## Still needs a real Enterprise Security 8 (opentidehq/opentide#4540)

- Whether the finding, its drilldowns, entities, risk scores and annotations show as written.
- How it fills `$dest$` in `notable` and `risk`.
- Whether Content Management lists the rule, and what an edit there changes. Public reports say it hides searches without a detection type, or from an app that does not share them.
- The settings of a finding-based detection, which are not public. They stay reserved.

## Running it

The containers were `splunk/splunk` 10.9.0.3 (`sp10`) and 9.4.18 (`sp94`) on a Docker network made
with `--internal`, so that nothing in them can reach the internet. `app/lab_es` is copied to
`/opt/splunk/etc/apps/`. `LAB_PASSWORD` is their admin password, `SPECS` the specifications clone.

| File | What it does |
|---|---|
| `rules/`, `splunk.toml` | The rules, two tenants and one workspace action |
| `lab.py` | `deploy`, `feed` (sample events), `spl` (run a search) |
| `experiments.py` | Sixteen variants of one setting each, deployed side by side |
| `lifecycle.py` | Reset, rename, lookup, sharing, roles, delete |
| `catalog_check.py` | Compares the specification's catalog and defaults with the live ones |
| `sinks.py` | A local mail and webhook receiver |
