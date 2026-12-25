---
title: Exclusions
description: Leave expected matches out of a rule, for a stated reason, on some tenants or all, until a date.
---

# Exclusions

An exclusion removes matches of a rule that are expected: the vulnerability scanner, the build agent, the break-glass account. It has a name, a reason, an owner, usually an end date, and conditions over the platform's own fields. `opentide deploy` compiles the entries that apply to a tenant into the rule it sends there, so the platform never raises those alerts.

An exclusion is not an object. There is no `objects/exclusions/` folder and no exclusion UUID, because an exclusion is not something a team detects. It says where one rule, or a group of rules, should stay quiet, in the fields of one platform. It therefore lives with the rule or with the workspace's configuration, and is reviewed in the same pull request as any other change to them.

Leave these to other features:

- A change to what the rule detects, for every tenant and with no end, belongs in the `query`.
- Grouping repeated alerts over time is suppression, which each platform block configures.
- Changing a block's settings per tenant is a [modifier](../configuration.md#modifiers). A modifier cannot edit `exclusions`.

The contract is [exclusions 1.0](/docs/specifications/specs/exclusions/).

## The two homes

| Home | Use it for | Targets |
|------|------------|---------|
| `configurations.<platform>.exclusions`, in the rule | Matches that are about this detection | That block |
| `.opentide/configurations/exclusions.toml` | Matches that are about your environment, shared by many rules | The rules its `conditions` pick |

### In the rule

This rule has two exclusions on Sentinel and one on Splunk:

```yaml
name: PowerShell connects over SMB
metadata:
  uuid: 9f3c2a1e-0d4b-4c6e-8a2f-1b7d5e3c9a40
  schema: rule::1.0
  version: 1
  created: 2026-12-01
  modified: 2026-12-01
  tlp: clear
description: PowerShell opens a connection to another host on port 445.
response:
  alert_severity: High
configurations:
  sentinel:
    status: PRODUCTION
    flags: [network-scan]
    query: |
      DeviceNetworkEvents
      | where InitiatingProcessFileName =~ "powershell.exe"
      | where RemotePort == 445
    scheduling:
      frequency: PT1H
      lookback: PT1H
    alert:
      title: PowerShell connects over SMB
    grouping:
      event: SingleAlert
      alert:
        enabled: false
    exclusions:
      - name: build-agents
        reason: The build agents copy artefacts over SMB from PowerShell.
        owner: detection-engineering
        ticket: SEC-2041
        expires: 2027-06-30
        tenants: [prod]
        match:
          - field: DeviceName
            is: [build-agent-01, build-agent-02]
          - field: InitiatingProcessAccountName
            is: svc_build
      - name: inventory-script
        reason: The inventory script reads file shares.
        owner: detection-engineering
        match:
          - field: DeviceName
            starts_with: inv-
          - field: InitiatingProcessFolderPath
            ends_with: '\powershell.exe'
          - field: InitiatingProcessCommandLine
            contains: Get-Inventory
  splunk:
    status: PRODUCTION
    flags: [network-scan]
    query: |
      index=windows EventCode=3 Image="*\\powershell.exe" DestinationPort=445
    scheduling:
      schedule:
        frequency: 1h
      timerange:
        lookback: 1h
    exclusions:
      - name: inventory-hosts
        reason: The inventory hosts read file shares.
        owner: detection-engineering
        raw: '| search NOT (ComputerName="inv-*" AND User="svc_inventory")'
```

`build-agents` is scoped to the `prod` tenant and ends on a date. `inventory-script` names no tenant, so it applies everywhere and may have no end: it is knowledge about the detection, reviewed as the query is. The Splunk entry is a [`raw`](#raw) filter.

### In the file

```toml
# .opentide/configurations/exclusions.toml
[[exclusions]]
name = "vulnerability-scanner"
reason = "The vulnerability scanner connects to every host weekly."
owner = "soc-platform"
ticket = "SEC-3121"
expires = 2027-03-31

[exclusions.conditions]
tenants = ["prod"]
flags = ["network-scan"]

[[exclusions.match.sentinel]]
field = "LocalIP"
cidr = "10.20.0.0/24"

[[exclusions.match.splunk]]
field = "SourceIp"
cidr = "10.20.0.0/24"
```

`match` is a table per platform, because field names differ between platforms. The entry applies to the platforms `match` names, and only to them. It has no `raw`, `let` or `tenants` of its own, and always needs `expires`.

`conditions` picks the rules. Each is a non-empty list, and all of those given must hold:

| Condition | Holds when |
|-----------|------------|
| `rules` | the rule's `metadata.uuid` is listed |
| `flags` | the block's `flags` share an item with the list |
| `tenants` | the tenant is listed; each name is a tenant of a platform of `match` |
| `status` | the block's `status` is listed |

An entry needs `rules` or `flags` (`exclusion_targets`): there is no exclusion for every rule of a platform. The file also takes `[settings]` and [layers](../configuration.md#exclusions) with a parent configuration.

### What a deploy sends

[`opentide exclusions explain`](../../cli/exclusions.md#explain) shows, for one rule on one tenant, the entries and the query before and after. It reads the repository only and needs no credential:

```bash
opentide exclusions explain "PowerShell connects over SMB" --tenant prod
```

```text output-of="opentide exclusions explain 'PowerShell connects over SMB' --tenant prod" state=exclusions
sentinel (inline)
  build-agents  rule, applied: The build agents copy artefacts over SMB from PowerShell.
  inventory-script  rule, applied: The inventory script reads file shares.
  vulnerability-scanner  workspace, applied: The vulnerability scanner connects to every host weekly.
  base:
    DeviceNetworkEvents
    | where InitiatingProcessFileName =~ "powershell.exe"
    | where RemotePort == 445
  compiled:
    DeviceNetworkEvents
    | where InitiatingProcessFileName =~ "powershell.exe"
    | where RemotePort == 445
    | where not((DeviceName in~ ("build-agent-01", "build-agent-02") and InitiatingProcessAccountName =~ "svc_build") or (DeviceName startswith "inv-" and InitiatingProcessFolderPath endswith "\\powershell.exe" and InitiatingProcessCommandLine contains "Get-Inventory") or (coalesce(ipv4_is_in_any_range(LocalIP, "10.20.0.0/24"), false)))
splunk (inline)
  inventory-hosts  rule, applied: The inventory hosts read file shares.
  vulnerability-scanner  workspace, applied: The vulnerability scanner connects to every host weekly.
  base:
    index=windows EventCode=3 Image="*\\powershell.exe" DestinationPort=445
  compiled:
    index=windows EventCode=3 Image="*\\powershell.exe" DestinationPort=445
    | search NOT ((SourceIp="10.20.0.0/24"))
    | search NOT (ComputerName="inv-*" AND User="svc_inventory")
✓ PowerShell connects over SMB on tenant prod
```

A rule on a tenant gets its own entries, then the file's, each sorted by `name`. The deployed rule matches what the query matches and no applied entry does. A name used in both homes for one rule and platform is `exclusion_duplicate`. A dry run shows the same on each row of its plan, and the compiled body in `--json` ([deploy](../../cli/deploy.md#exclusions)).

## Fields of an entry

| Field | Required | Meaning |
|-------|----------|---------|
| `name` | yes | `^[a-z0-9][a-z0-9-]{0,62}$`, unique in its home, and across both homes for one rule and platform |
| `reason` | yes | Why the matches are expected. Never sent to the platform |
| `owner` | yes | The team or person who answers for it. The nightly report groups by it |
| `expires` | yes, except a rule entry with no `tenants` | The last day it applies (`YYYY-MM-DD`, UTC), inclusive |
| `ticket` | no | A reference to the decision |
| `enabled` | no | `false` keeps the entry without applying it |
| `match` | yes, or `raw` | Conditions that must all hold. In the file, a table of them per platform |
| `tenants` | rule only, no | The tenants of the block it applies to; every tenant when left out |
| `raw` | rule only, instead of `match` | A filter in the platform's language |
| `let` | rule only, KQL only, with `raw` | Names the filter binds, written as `let` statements before the query |

### Operators

A condition is a `field` of the platform's language and exactly one operator. Text compares without case, and a value is literal: `*`, `?` and `\` mean themselves. An event that lacks the field is never excluded by a condition on it.

| Operator | Value | Holds when the field | Example |
|----------|-------|----------------------|---------|
| `is` | a string, number or boolean, or a list of them | equals the value, or one of them | `is: [build-agent-01, build-agent-02]` |
| `contains` | a string | contains it | `contains: Get-Inventory` |
| `starts_with` | a string | starts with it | `starts_with: inv-` |
| `ends_with` | a string | ends with it | `ends_with: '\powershell.exe'` |
| `cidr` | an IPv4 or IPv6 network, or a list of them | is an address in one of them | `cidr: 10.20.0.0/24` |

A `cidr` network has no host bits set (`10.20.0.0/24`, not `10.20.0.7/24`) and is never `/0`. There is no regular expression, negated condition or lookup; write those as `raw`.

Where the filter lands after the query, as in KQL, SPL and CQL, it acts on the columns the query returns. After `stats`, `summarize`, `project` or `groupBy()`, a column that is gone cannot be excluded on.

### `raw`

`raw` is a filter in the block's language, for what `match` cannot say. A rule takes it, the file does not. It has two forms, and each language has one:

- **Stages** that start with `|` (KQL, SPL, ES|QL) say which rows **stay**: `| where Account != "svc_scan"`. They are appended after the compiled `match` entries.
- **An expression** (Lucene on Graylog and Carbon Black Cloud, Datadog, YARA-L, Exabeam) says which matches are **removed**.

opentide checks that a `raw` text only filters (`exclusion_not_a_filter`) and that the query with it parses (`exclusion_query`). For example, `| summarize count() by Computer` is refused.

## Expiry

`expires` is the last day an entry applies, in UTC. A date changes no file, so it is `opentide deploy` that acts on it: it reads the date once, at the start of the run, and leaves out what has ended. `opentide validate` never fails a run because a date passed. It helps you keep up:

- `exclusion_expiring` (warning) from `warn_before` (14 days) before the last day.
- `exclusion_expired` (warning) after it.
- `exclusion_lifetime` (error) when an `expires` you add or change is further than `max_lifetime` (365 days) after the date of the head commit. The base is the merge base with the default branch. On a push to the default branch, where that merge base is the pushed commit itself, it is the commit the branch held before the push (GitHub's `before`, GitLab's `CI_COMMIT_BEFORE_SHA`, or `OPENTIDE_PUSH_BASE`), which needs a checkout that holds it. An entry is unchanged when everything it says is as in the base, however it is laid out: a wider `match` or a new name is a change. An unchanged entry is not checked again. With no base to compare with (no git checkout, no default branch, or a shallow clone without the merge base), every entry is compared with today's date, as a warning.

Both durations are settings of `exclusions.toml`:

```toml
[settings]
max_lifetime = "180d"
warn_before = "30d"
```

To renew an entry, edit `expires` in a pull request. To end one early, delete it.

### What deploy records

A deploy that saves [deployment state](deployment-state.md) also writes what each tenant holds to `.opentide/states/exclusions/<rule uuid>.json`: per platform and tenant, the name, source, `expires` and a digest of each applied entry. It holds no reason, owner or value. Commit it: the nightly job compares it with what applies today. A record that does not read is `exclusion_state_unreadable`: a deploy warns and writes it again, while `list` and `hygiene` stop with exit `2`.

## The nightly job

A deployed query does not change by itself, so an expired exclusion stays on a tenant until the rule is deployed again. `opentide setup ci --exclusions` writes a [nightly job](../workflows/ci-cd.md#nightly-exclusions) that runs [`opentide exclusions hygiene`](../../cli/exclusions.md#hygiene): it deploys the stale rules again, keeps one issue about what needs a person, and opens a pull request that deletes the expired entries.

Without `--rearm` the command only reports. Before the first deploy there is no record, so every entry is stale, and the command exits `1`:

```bash
opentide exclusions hygiene
```

```text output-of="opentide exclusions hygiene" exit=1 state=exclusions
Targets
  stale: PowerShell connects over SMB on sentinel/prod (build-agents added, inventory-script added, vulnerability-scanner added)
  stale: PowerShell connects over SMB on splunk/prod (inventory-hosts added, vulnerability-scanner added)
✓ 2 targets stale: run with --rearm to deploy the exclusions that apply today
```

A rule deployed before opentide 1.6 has no record either. Run `opentide exclusions hygiene --rearm --allow-bulk` once by hand if the first night exceeds [`max_changed_rules`](../configuration.md#bulk-changes).

Some targets no deploy reaches: the rule moved to `STAGING`, was deleted, or no longer names the tenant. The job reports each as `left`. Remove the exclusion on the tenant by hand, then run `opentide exclusions hygiene --forget "<platform>/<tenant>/<rule uuid>"` and commit the record ([details](../../cli/exclusions.md#a-target-no-deploy-reaches)). `--forget` changes the record only, never a tenant.

## Drift

[`opentide drift`](../../cli/drift.md#exclusions) expects the exclusions that apply on the day it runs. A tenant that still holds one that ended is `drifted`, with the note `exclusion_expired`. Where a tenant's query may hold a compiled exclusion, `drift fix --to repository` does not write the query back, because that would copy the exclusion into the rule.

## Refusals

opentide never drops an entry that applies, and never compiles a narrower or wider filter than it says. What it cannot do exactly is an error: `validate` reports it, and a deploy fails that rule on that tenant before it sends anything. Every message names the entry and the text at fault, and `opentide explain <code>` shows an example.

The one you are most likely to meet is `exclusion_adds_alerts`. An exclusion asks for fewer alerts, and on a rule that alerts because something is missing, too few or never seen before, removing events can raise one. Give the rule above a trigger on *fewer than* three results, and every entry that reaches it is refused:

```bash
opentide validate
```

```text output-of="opentide validate" exit=1 state=exclusions-adds-alerts
error[exclusion_adds_alerts]: exclusion `build-agents` cannot be applied to rule "PowerShell connects over SMB" (9f3c2a1e-0d4b-4c6e-8a2f-1b7d5e3c9a40): the rule has `trigger.operator: LessThan`, which fewer results can satisfy. Fewer results is what the rule alerts on. Instead: move the test into the query (`| where Total < 3`) and alert on more than 0 results; the entry then removes result rows, on a column the query returns.
```

`validate` exits `1`. Read the message in order: the entry and the rule; what in the rule makes it unsafe; what would go wrong; and what to do instead. Here the advice is to move the test into the query and alert on more than 0 results, so that the entry removes result rows. For an entry of the file you can also leave the rule out of its `rules` or `flags`. The advice never offers `raw` or turning the check off, which would leave the rule as unsafe as before.

### Which rules take an exclusion

An exclusion only removes events or rows. On a rule that alerts because something is missing, too few or never seen before, that can raise an alert, so an entry is taken only where the form of the rule shows that it cannot. Everything else, a form opentide cannot read included, is [`exclusion_adds_alerts`](../../cli/diagnostics.md#exclusion_adds_alerts): `validate` and the editor report it on the entry, and a deploy fails the rule on that tenant before it sends anything.

| Platform | Takes an entry |
|----------|----------------|
| `microsoft_defender`, `sentinel_one`, `crowdstrike`, `carbon_black_cloud`, `harfanglab`, `sysdig` | every rule |
| `sentinel` | no `trigger`, an NRT rule, or `trigger.operator: GreaterThan` |
| `splunk` | a trigger on every result, or on a number that is `greater than`; no custom condition |
| `elastic` | `query`, `threshold`, `threat_match` and `esql`; `eql` with no missing event, no `until` and no pipe. A `new_terms` rule, and an `eql` sequence with a missing event or `until`, take an entry only on their keys |
| `google_secops` | a `condition` that does not negate the entry's event variable or a group, bounds counts only from below, and compares only a `count`, `count_distinct` or `max` outcome so |
| `exabeam` | every threshold is a `count`, `unique_count` or `max` that is `more_than`, or a `value` |
| `datadog` | `threshold`, `sequence` and `third_party`, every condition `>` or `>=` a number, and no `sum` |
| `graylog` | no `aggregation`, or a condition of `count`, `card` and `max` by `>` or `>=` |

The message names the entry and the rule, quotes what in the rule makes it unsafe, says what would go wrong, and what to do instead. [`opentide explain exclusion_adds_alerts`](../../cli/explain.md) shows each refused form with a rule before and after. A modifier that changes a rule's form on a tenant is checked for that tenant.

The other codes are in [`validate`](../../cli/validate.md#exclusions).

## Platforms

Each platform has one mode: `inline` (compiled into the query or the rule's own filters), `native` (the vendor's per-rule exception) or `unsupported`. `available` means this opentide compiles it, `no (target: …)` that it does not yet, and `no` that the platform takes none. [`opentide info --json`](../../cli/info.md) prints both as `platforms[].exclusions`.

| Platform | CLI `--platform` | Exclusions | Where the filter lands |
|----------|------------------|------------|------------------------|
| Microsoft Sentinel | `sentinel` | available (inline) | KQL, after the query |
| Microsoft Defender | `microsoft_defender` | available (inline) | KQL, after the query |
| Splunk Enterprise Security | `splunk` | available (inline) | SPL, after the query |
| SentinelOne | `sentinel_one` | available (inline) | S1QL, every query of the rule |
| CrowdStrike Falcon | `crowdstrike` | available (inline) | CQL, after the filter |
| HarfangLab | `harfanglab` | available (inline) | the Sigma rule's `condition`; YARA rules take none |
| Carbon Black Cloud | `carbon_black_cloud` | available (inline) | Lucene, around the query |
| Elastic Security | `elastic` | available (inline) | ES\|QL after the query on `esql` rules, else one negated filter; `machine_learning` rules take none |
| Sysdig Secure | `sysdig` | available (native) | Falco `exceptions` |
| Bitdefender GravityZone | `bitdefender` | no | none |
| Graylog | `graylog` | available (inline) | Graylog search syntax, around the query |
| Exabeam New-Scale SIEM | `exabeam` | available (inline) | every sequence's query |
| Google Security Operations | `google_secops` | available (inline) | YARA-L, the end of `events` |
| Datadog Cloud SIEM | `datadog` | available (inline) | every query of the rule |

An entry that applies where nothing compiles it is `exclusion_unsupported`, never dropped.

### What each platform compiles

| Platform | Compiled filter | `raw` | Refused |
|----------|-----------------|-------|---------|
| `sentinel`, `microsoft_defender` | The `let` statements, the query, `\| where not((E1) or (E2))`, then each `raw` text. Number, boolean and `cidr` comparisons are wrapped in `coalesce(..., false)` | KQL stages: `where`, `filter`, `search`, `join kind=leftanti` | nothing |
| `splunk` | The query, `\| search NOT ((E1) OR (E2))`, then each `raw` text, in the saved search's `search`. No other setting changes | SPL stages: `search`, `where`, `regex` | IPv6 `cidr`; a value with `*` or a backtick, which `search` cannot escape |
| `graylog` | `(<query>) AND NOT ((E1) OR (E2))`, a `raw` expression one more bracketed term. A string is a regular expression with both cases of each letter | a Lucene expression | `cidr`; `message` and `full_message`; a value whose expression is longer than 1,000 characters |
| `sentinel_one` | `(<query>) AND !((E1) OR (E2))` in the single event's query, or in every sub-query of a correlation. Each condition first tests that the field is present (`endpoint.name = * AND endpoint.name in:anycase ('v')`), `cidr` is `net_ipsubnet` | an S1QL expression (`src.process.name matches '^tmp[0-9]+'`) | IPv6 `cidr`, and `cidr` on a field that holds no address; a string on a number or boolean field (write `is: 443`). A sub-query longer than 8,192 characters with its exclusions is `exclusion_query` |
| `crowdstrike` | `\| !((E1) or (E2))` after the query, then one `\| !cidr(field, subnet=[…])` for each network. A string is a case-insensitive regular expression (`field=/^v$/i`) | stages of filters and filter functions (`\| !in(field="ComputerName", values=["scan-*"])`), which keep the events that match | `cidr` beside another condition: CQL joins no function to a filter |
| `harfanglab` | One Sigma selection per entry, `opentide_exclusion_<name>`, and the condition becomes `(<condition>) and not 1 of opentide_exclusion_*`. Text is written as `Field`, `Field\|contains`, `Field\|startswith` or `Field\|endswith`, which Sigma compares without case, and `cidr` is `Field\|cidr`. The rule file does not change | none | a boolean in a list; one field with the same operator twice in an entry (`exclusion_invalid`). A field the log source does not have, or a condition that asks for every selection (`all of them`), is `exclusion_query`. A YARA rule takes no exclusion |
| `carbon_black_cloud` | `(<query>) AND NOT ((E1) OR (E2))` in the report's query | a Lucene expression, which is how a string is excluded | every string comparison; `cidr` on a field that is no netconn address field, or of the other IP version. Numbers and booleans compile, and `cidr` on `netconn_ipv4`, `netconn_local_ipv4`, `netconn_remote_ipv4`, `netconn_proxy_ipv4` and the four `_ipv6` fields (`netconn_ipv4:10.20.0.0/24`, `netconn_ipv6:"2001:db8::/127"`) |
| `elastic` | On an `esql` rule, the query, then `\| WHERE NOT COALESCE((E1) OR (E2), false)`. On every other rule, one negated filter after the block's `filters`, named `opentide exclusions`, a `bool` with one clause per entry; strings are `term` or `wildcard` with `case_insensitive`. No exception item is written | on `esql` rules, `\| WHERE` stages; on the others, none | on the others, a field ECS types as `text` or `match_only_text`. A `machine_learning` rule takes no exclusion |
| `google_secops` | One line `not (E1)` per entry after the last line of `events`; strings compare without case (`nocase`, `strings.to_lower`), `cidr` is `net.ip_in_range_cidr` | a boolean expression | `is: 0` and `is: false`, which a missing field equals. A `field` starts with an event variable of `events` (`$e.principal.hostname`), `any` before a repeated one, and one entry reads one variable (`exclusion_field`). An enum field takes no string (`exclusion_query`) |
| `exabeam` | `(<query>) AND NOT ((E1) OR (E2))` in every sequence of the rule. A string is a case-insensitive regular expression (`RGXi`), `cidr` is `field:[10.20.0.0/24]` | a filter expression (`src_ip IN "Scanners"`). One that reads a context table is a negated group of its own, and counts toward Exabeam's two for a query | IPv6 `cidr`, and `cidr` on a field that holds no address; a number or a boolean without quotes on a text field, which Exabeam matches as one word of the value (write `is: "4625"`); a string on a number, boolean or time field. A field Exabeam's Common Information Model does not list is compared as you write it |
| `sysdig` | One Falco exception per entry after the block's `exceptions`, named `opentide_<name>`. Text is a `glob` with both cases of each letter (`[nN][cC]`); numbers, booleans, IP addresses and networks compare with `=` | none | `cidr` on a field that is no network field (write `fd.snet`, not `fd.sip`); a number the field cannot hold; an unquoted `1.10` on a text; a letter such as `é`; a comparison on a list; on `evt.type`, all but `is` with the name of an event. On a `windows` rule, and on a tuning whose rule has no known event source, text takes only `contains`. The source is known for a Falco default rule, and for a rule in the snapshot [`opentide sync sysdig`](../../cli/sync.md) wrote of the tenant, unless its source is `observation` |
| `datadog` | `(<query>) -((E1) OR (E2))` in every query of the rule | a search expression, with the case you write | a string that has a letter; `cidr` on a tag (it needs an `@` attribute) |

One entry does not reach the same thing everywhere. Where the filter lands after the query (Sentinel, Defender, Splunk, CrowdStrike, Elastic `esql`), it removes result rows. Where it lands on events before the rule counts, orders or groups them (the other Elastic types, SentinelOne, HarfangLab, Google SecOps, Datadog, Graylog), the rule then counts what is left: excluding a service account from a rule that asks for 25 failed logons also lowers the count of the address it signed in from.

## In the editor

The [language server](../../cli/lsp.md#exclusions) checks what deploy will send. It compiles each query once per distinct set of exclusions that apply to the block's tenants, reports the same findings as `opentide validate` on the entry that causes them, greys out expired entries, and shows the number of exclusions in a code lens over the query. An open `exclusions.toml` is checked against the rules it reaches.

Before you write an entry, hover over a rule's `exclusions` key: it says which entries the rule takes and where the filter lands. On a rule that takes an entry only on its keys, completion of `field` offers those keys.

## Migrating the old Sentinel and Defender form

Before opentide 1.6, Sentinel and Defender entries were written `{query, reason, tenant, let}`. That form is not read: `validate` fails it with `exclusion_invalid`, and the rule does not deploy. `opentide migrate` rewrites it: `query` becomes `raw`, `tenant: a` becomes `tenants: [a]`, and each entry gets a `name` (`legacy-<n>`). It never invents an owner or an end, so give both:

```bash
opentide migrate --exclusions-owner soc --exclusions-expire-in 90d          # report what would change
opentide migrate --exclusions-owner soc --exclusions-expire-in 90d --apply  # rewrite the rules
```

Then run `opentide validate` ([migrate](../../cli/migrate.md#old-sentinel-and-defender-exclusions)).

## Related

- [`opentide exclusions`](../../cli/exclusions.md): list, explain, hygiene
- [`setup ci --exclusions`](../../cli/setup.md)
- [Platforms](platforms.md)
- MCP: [`list_exclusions` and `explain_exclusions`](../../mcp/tools.md#list_exclusions)
