---
title: Microsoft Defender tenant test plan
description: Step-by-step checks a person with a Microsoft Defender XDR tenant runs to confirm or correct the ten positions microsoft-defender-1.0 takes where the Graph beta docs are silent.
---

# Microsoft Defender tenant test plan

`microsoft_defender` deploys custom detection rules through the Microsoft Graph **beta** custom
detection API, `https://graph.microsoft.com/beta/security/rules/detectionRules`
([microsoft-defender-1.0](https://github.com/opentidehq/specifications/blob/main/specs/platforms/microsoft-defender-1.0.md),
[RFC 0021](https://github.com/opentidehq/specifications/blob/main/rfcs/0021-defender-graph-beta-detection-rules.md)).
The Graph documentation leaves ten questions open. opentide 1.0 implements the position the
specification takes for each; this page is how someone with a tenant confirms each position, or
records what Graph does instead, before 1.0.0 GA.

Every check below is one `curl` call or one `opentide` command. Each ends with **Expected** (the
specification's position, what opentide does today) and **If not** (what to change, and where).
Record each result in the table at the end and attach it to the tracking issue.

## Before you start

You need:

- a Microsoft Defender XDR tenant with Defender for Endpoint onboarded (one test device is
  enough), and, for check 6, a tenant that also has Defender for Office 365, Identity or Cloud
  Apps if you can get one;
- an Entra ID app registration with the **application** permission
  `CustomDetection.ReadWrite.All` (granted admin consent), and `ThreatHunting.Read.All` for the
  advanced hunting checks;
- a client secret for it, and `curl` and `jq`;
- opentide 1.0 (a release candidate or a build of `integration/unified-core`).

Use a test tenant, or a test device group in your tenant: the checks create, change and delete
custom detection rules, and check 6 runs automated actions only if you add some (none of the
bodies below do).

Set the variables once:

```bash
export MDE_TENANT_ID=…  MDE_CLIENT_ID=…  MDE_CLIENT_SECRET=…
export BASE=https://graph.microsoft.com/beta/security/rules/detectionRules
export TOKEN=$(curl -s -X POST \
  "https://login.microsoftonline.com/$MDE_TENANT_ID/oauth2/v2.0/token" \
  -d client_id="$MDE_CLIENT_ID" -d client_secret="$MDE_CLIENT_SECRET" \
  -d scope=https://graph.microsoft.com/.default -d grant_type=client_credentials | jq -r .access_token)
g() { curl -s -w '\nHTTP %{http_code}\n' -H "Authorization: Bearer $TOKEN" \
        -H 'Content-Type: application/json' "$@"; }
```

`g` prints Graph's answer and its status. Each check uses its own fresh uuid (`uuidgen | tr A-Z a-z`)
so the checks do not depend on each other. Delete every rule you create at the end (check 2c deletes
its own).

A minimal body, used by several checks (replace `$ID`):

```bash
body() { cat <<EOF
{
  "id": "$1",
  "displayName": "opentide tenant test $1",
  "description": "opentide 1.0 tenant test, safe to delete",
  "status": "disabled",
  "queryCondition": {"queryText": "DeviceProcessEvents | where FileName =~ \"opentide-test.exe\""},
  "schedule": {"frequency": "${2:-PT1H}"},
  "detectionAction": {
    "alertTemplate": {
      "title": "opentide tenant test",
      "description": "opentide tenant test",
      "severity": "low",
      "entityMappings": {"hosts": [{"deviceIdColumn": "DeviceId"}]}
    }
  }
}
EOF
}
```

The rules are created `disabled`, so none of them runs.

## 1. The NRT frequency

The specification sends near real time as `PT0S` (`frequency: NRT`).

1. `ID=$(uuidgen | tr A-Z a-z); g -X POST "$BASE" -d "$(body $ID PT0S)"`
2. `g "$BASE/$ID" | jq .schedule`
3. Once steps 1 and 2 have settled the encoding, create an NRT rule whose query starts with a `//`
   comment line, then one that joins `DeviceInfo`, and enable each. Microsoft documents neither as
   runnable continuously; `lint` reports both as `microsoft_defender_nrt_query` (#1890).

**Expected:** `201`, and the rule reads back with a near-real-time schedule (the portal shows
"Continuous (NRT)"). For step 3, record whether Graph refuses each rule (and its message), at
create or at enable, or creates it: a refusal makes the warning an error `validate` reports.

**If not:** repeat step 1 with `PT0M`, then `P0D`. Record which one Graph accepts. If one does,
change `Duration::iso8601` in `crates/opentide-schema/src/objects/platform/microsoft_defender.rs`
(the `NearRealTime` arm) and the spec's `schedule` table. If none does, Graph cannot create an NRT
rule through this API: report it, and the spec makes `NRT` a `microsoft_defender_frequency` error.

## 2. 404 and 409

The specification assumes `404` for an id the tenant does not have, on `PATCH` and on `DELETE`,
and `409` for a `POST` whose `id` exists.

a. Unknown id on `PATCH`:
   `g -X PATCH "$BASE/opentide-$(uuidgen | tr A-Z a-z)" -d '{"status":"disabled"}'`

b. Existing id on `POST`: `ID=opentide-$(uuidgen | tr A-Z a-z); g -X POST "$BASE" -d "$(body $ID)"`, then the
   same `POST` again.

c. `DELETE`: `g -X DELETE "$BASE/$ID"` (expect `204`), then the same `DELETE` again.

**Expected:** a: `404`. b: `201`, then `409`. c: `204`, then `404`.

**If not:** record the status and the `error.code` of each answer. opentide treats only `404` as
"absent" (`crates/opentide-connectors/src/microsoft_defender.rs`: `upsert`, `disable`, `delete`). If Graph answers `400`
or `403` for an unknown id, the deployer must `GET {base}/opentide-<uuid>` first and decide on its `404`; if
the second `POST` is not `409`, the concurrent-create path changes. Either is a spec change
(microsoft-defender-1.0, Deploy).

## 3. PATCH on nested objects

Graph's [update page](https://learn.microsoft.com/en-us/graph/api/security-detectionrule-update?view=graph-rest-beta)
says properties not in the body "maintain their previous values", and the
[`incidentConfiguration`](https://learn.microsoft.com/en-us/graph/api/resources/security-incidentconfiguration?view=graph-rest-beta)
page says an omitted value on update "leaves the existing value unchanged" (the default is `false`).
The [`alertTemplate`](https://learn.microsoft.com/en-us/graph/api/resources/security-alerttemplate?view=graph-rest-beta)
page names `alertPerEvent` as `eventGroupingKind`'s default. So an update sends an explicit value for
every property a key of the block can set (#1891, `body_with_warnings`): `isExcludedFromIncidentCorrelation`
`false`, `alertPerEvent`, the lookback Defender applies to the frequency (`PT4H` at `PT1H`, `PT12H`,
`PT48H`, `PT720H`; only for a query that reads Defender XDR data, none for a Sentinel-only
query, at NRT or at a custom frequency), `customDetails` `{}`, `deviceGroups` `[]`, and `[]` for
every entity mapping and automated action kind the block does not set. A create omits them. This is right
whether Graph replaces or merges, except that a merged dictionary or collection may ignore an empty
value: this check says which.

1. Create a rule with everything that can be removed later:

   ```bash
   ID=$(uuidgen | tr A-Z a-z)
   g -X POST "$BASE" -d "$(body $ID | jq '.schedule.lookback="PT8H"
     | .detectionAction.alertTemplate.customDetails={"Name":"DeviceName"}
     | .detectionAction.alertTemplate.eventGroupingKind="singleAlert"
     | .detectionAction.alertTemplate.entityMappings.files=[{"sha1Column":"SHA1"}]
     | .detectionAction.organizationalScope={"deviceGroups":["<a device group of yours>"]}
     | .detectionAction.incidentConfiguration={"isExcludedFromIncidentCorrelation":true}')"
   ```

2. `PATCH` the minimal body (no lookback, custom details, grouping, files mapping, scope or
   incident): `g -X PATCH "$BASE/$ID" -d "$(body $ID | jq 'del(.id)')"`
3. `g "$BASE/$ID" | jq '{schedule, t: .detectionAction.alertTemplate, s: .detectionAction.organizationalScope, i: .detectionAction.incidentConfiguration}'`

**Expected (the position opentide relies on):** after step 2 the rule has no lookback (or the
default), no custom details, `eventGroupingKind` `alertPerEvent` (or absent), only the `hosts`
mapping, no scope, and incident correlation unchanged (`true`, as documented).

4. What opentide sends on an update (#1891): `PATCH` the same body with
   `.schedule.lookback="PT4H"` (the lookback Defender applies to `PT1H`, the body's frequency),
   `.detectionAction.alertTemplate.customDetails={}`,
   `.detectionAction.alertTemplate.eventGroupingKind="alertPerEvent"`,
   `.detectionAction.alertTemplate.entityMappings.files=[]`,
   `.detectionAction.organizationalScope={"deviceGroups":[]}` and
   `.detectionAction.incidentConfiguration={"isExcludedFromIncidentCorrelation":false}`, then read
   the rule as in step 3. **Expected:** the lookback at the default, no custom details, `alertPerEvent`,
   no `files` mapping, every device in scope and `false`: each reset by the explicit value.

**If not:** list each property that kept its step-1 value after step 4. An empty dictionary or
collection that Graph merges instead of replacing cannot be cleared by this body; record which, and the
way Graph does clear it (a `null`, a `PUT`, a delete and create), so the change is one table in
`crates/opentide-compile/src/microsoft_defender.rs` (`body_with_warnings`, `alert_template`). If an
empty `deviceGroups` means "no device" rather than "all devices", send nothing for `organizationalScope`
and record how the portal's "all devices" scope reads back.

## 4. Tactic values

opentide sends ATT&CK tactic names without spaces (`InitialAccess`, `DefenseEvasion`,
`CommandAndControl`), and technique ids as the `att&ck` vocabulary resolves them (ATT&CK v19).

1. Create a rule whose alert template has these tactics:

   ```json
   "tactics": [
     {"tactic": "DefenseEvasion", "techniques": [{"technique": "T1078", "subTechniques": ["T1078.004"]}]},
     {"tactic": "CommandAndControl", "techniques": [{"technique": "T1071"}]}
   ]
   ```

2. Read it back, and open it in the portal (Hunting > Custom detection rules).

**Expected:** `201`; the read-back holds both tactics as sent; the portal shows Defense Evasion
and Command and Control with their techniques.

**If not:** try `"Defense Evasion"` (display name) and `"TA0005"` (id) in turn and record which
Graph accepts and the portal shows. The mapping is `TACTICS` in
`crates/opentide-compile/src/microsoft_defender.rs`. Also try a v19-only technique id (one the
`att&ck` vocabulary marks as added in v19) and record whether Graph accepts it; if not, Defender
needs Sentinel's v18 fallback (`crates/opentide-compile/src/sentinel.rs`, `v18_replacement`).

## 5. Technique nesting

opentide sends the parent in `technique` and the sub-technique in `subTechniques`
(`{"technique": "T1059", "subTechniques": ["T1059.001"]}`); Graph's create example puts
`T1059.001` in `technique`.

1. Create a rule with `{"tactic": "Execution", "techniques": [{"technique": "T1059", "subTechniques": ["T1059.001"]}]}`.
2. Create another with `{"tactic": "Execution", "techniques": [{"technique": "T1059.001"}]}`.
3. Read both back and compare them in the portal.

**Expected:** both are accepted; the first shows T1059.001 under T1059.

**If not:** if only the second form is accepted, or the first loses the sub-technique, record it:
the tree is built in `tactics` in `crates/opentide-compile/src/microsoft_defender.rs`.

## 6. Which entity mappings Defender honours

All seventeen kinds are on one Graph type. The specification accepts every kind, requires a
mapping to name at least one column (an opentide rule), and only warns
(`microsoft_defender_no_entities`) when a block maps none.

1. In a tenant with Defender for Endpoint only, create one rule per kind with one mapping of one
   column (the complete example's columns:
   `tests/fixtures/microsoft_defender/microsoft-defender-complete.yaml`). Use a query that projects
   that column, for example `DeviceProcessEvents | project Timestamp, DeviceId, ReportId, AccountSid`.
2. Create a rule with no `entityMappings` at all.
3. Repeat step 1 in a tenant with the other Defender products, if you have one.

**Expected:** every kind is accepted at create (`201`) in both tenants; the rule with no mapping is
accepted too.

**If not:** list the kinds refused, with Graph's message, and whether a rule without a mapping is
refused. A refused kind on an Endpoint-only tenant becomes an advisory; a required mapping makes
`microsoft_defender_no_entities` an error. Both are spec changes (Constraints, Advisories). Note
which columns each kind needed to show an entity in the alert: the docs list none.

## 7. Frequencies and lookback bounds

`validate` accepts any `NRT`, `<n>H` or `<n>D`, and checks that `lookback` is at least
`frequency`, at most 30 days and absent with NRT. The probes of 2026-12-11 (#3500) found Graph
accepting `PT2H`, `PT6H` and `P2D` on a Defender XDR table (stored as `period: Custom`) and refusing
`P31D` at the enable, so the warning `microsoft_defender_xdr_schedule` (#1890) is retired and the
30-day bound is an error.

1. Create rules with frequency `PT1H`, `PT3H`, `PT12H`, `PT24H`, `P1D`, then `PT2H`, `PT6H`, `P2D`.
2. Create rules with `frequency: PT1H` and lookback `PT1H`, `P7D`, `P14D`, `P30D`, `P31D`.
3. Create a rule with `frequency: PT3H, lookback: PT1H` (shorter than the frequency).

**Expected:** step 1: the first five are accepted (Defender's documented 1, 3, 12 and 24 hours;
`P1D` is 24 hours); record the answer for the others. Step 2: record the largest lookback Graph
accepts. Step 3: refused (`400`), which opentide refuses before the call
(`microsoft_defender_lookback`).

**If not / to record:** the accepted frequencies and the largest lookback, and for step 2 whether
Graph refuses or ignores a lookback other than the fixed one on a Defender XDR table (4 hours at
`PT1H`; the rule's `schedule.lookback` in the read-back shows which). If Graph accepts only the
documented frequencies, the spec can tighten `microsoft_defender_frequency`; the check is
`schedule` in `crates/opentide-schema/src/objects/platform/microsoft_defender/checks.rs`. If it
refuses a frequency, `microsoft_defender_frequency` can say so. Answered on 2026-12-11: the
warning went and the upper bound came.

## 8. The client id

opentide uses `opentide-` and the rule's lowercase canonical `metadata.uuid` as `id`, and compares ids
exactly. Graph refuses an id that does not begin with a letter (HTTP 400, "Rule ID must be either
numeric or consist of letters, numbers, dashes, and underscores only, and begin with a letter";
[#1886](https://github.com/opentidehq/opentide/issues/1886)), so a bare uuid fails ten times in
sixteen. Step 4 checks that the prefix passes where a bare uuid does not.

1. Create a rule with `opentide-` and an upper-case uuid as `id`, then `GET` it with the lower-case form.
2. Create a rule whose `id` is not a uuid (`opentide-test-1`).
3. `GET "$BASE?\$filter=id eq '$ID'"` for a rule you created, and list `$BASE` to see how ids are
   returned.
4. Create a rule whose `id` is a bare uuid that begins with a digit, then one whose `id` is
   `opentide-` and that uuid.

**Expected:** a lower-case id round-trips unchanged; step 4's bare uuid is refused (`400`) and
`opentide-<uuid>` is created; record whether Graph folds case (step 1) and
whether it takes a non-uuid id (step 2).

**If not:** if Graph rewrites the id (case, braces, its own id instead of ours), deploy cannot
address the rule by uuid and the platform needs deployment state: report it at once, as it changes
the identity model (RFC 0021, Identity).

## 9. Custom detail limits

1. Create a rule with 20 custom details (`Detail1` … `Detail20`, each a projected column), then one
   with 21.
2. Create rules with a detail name holding a space, a dot, a non-ASCII letter, and a 100-character
   name.
3. Create a rule whose `alert.title` references four columns (`{{A}} {{B}} {{C}} {{D}}`), let it
   alert, and read the alert's title.

**Expected:** record the largest count accepted, and which names are refused, with Graph's message.
Microsoft documents 20 details per rule and three columns per field (#1890). Graph refuses a 21st
detail at the create and a fourth column at the enable (2026-12-11, #3500), so `validate` reports
`microsoft_defender_custom_details_limit` and `microsoft_defender_placeholder_limit` as errors.

**If not / to record:** limits found become `microsoft_defender_custom_details` constraints in the
spec and in `checks.rs` (`custom_details`).

## 10. Name and alert title conflicts

Graph's `409` says "A detection rule with this name, title, or rule ID already exists." opentide
reads a `409` on create, when no rule has the id, as another rule holding the display name or the
alert title (`microsoft_defender_rule_conflict`), and tells users upgrading from 1.0.0 to delete the
old rule, or to rename both its name and its alert title. Check what Graph compares:

1. Create rule A (`opentide-<uuid A>`, display name `N`, alert title `T`).
2. Create rule B with another id, display name `N` and alert title `T2`.
3. Create rule C with another id, display name `N2` and alert title `T`.
4. Disable A, then repeat steps 2 and 3.
5. Rename A to `N3` (its alert title still `T`), then repeat step 3; then change A's alert title
   to `T3` and repeat it again.
6. Delete A, then repeat steps 2 and 3.

**Expected:** steps 2 and 3 answer `409` while A holds `N` or `T`, disabled or not (step 4); in
step 5 the create is refused until A's alert title changes too; after step 6 both are created.

**If not:** record which of name and title Graph compares, and whether a disabled or renamed rule
keeps them. Correct the advice in `microsoft_defender_rule_conflict`'s message
(`crates/opentide-connectors/src/microsoft_defender.rs`, `conflict`), its explain page, the
changelog's Upgrade step, `docs/cli/deploy.md` and the opentidehq/skills Defender skill.

## 11. Which identifiers each entity kind requires

Graph's entity mapping types list their columns, not which are required. Graph checks a rule's
mappings when it creates the rule and each time it enables it, but not on an update to a disabled
rule (#1884); a rule **created** disabled is checked at its enable, not at the create (2026-12-11,
#3500). One rule is enforced: a mapping sets at most four fields (`Entity 'Machine' must be mapped
with between 1 and 4 identifiers, but has 5.`), as `microsoft_defender_entity_identifier`. A
`registryValues` mapping with `valueNameColumn` and no `keyColumn`, refused in #1884, was created
and enabled in the newer probe, so no kind requires a field now (the table `ENTITY_IDENTIFIERS` in
`crates/opentide-schema/src/objects/platform/microsoft_defender.rs`); every kind needs one of its
fields.

1. Create a **disabled** rule whose `registryValues` mapping sets `valueNameColumn` alone, and
   record whether the create is refused (the known 400) or accepted; if accepted, enable it and
   record the refusal. This says whether Graph checks a rule created disabled.
2. For each kind with more than one field (`hosts`, `accounts`, `files`, `processes`, `ips`,
   `dns`, `registryValues`, `mailMessages`, `mailClusters`, `cloudApplications`,
   `securityGroups`), create a **disabled** rule whose only mapping sets one column, once per
   column (`entityMappings: {"ips": [{"scopeColumn": "RemoteIPType"}]}`), with a query that
   projects it.
3. Enable each rule Graph created (`PATCH {"status": "enabled"}`), then disable it again.
4. For `registryValues`, also try `keyColumn` alone.
5. For `hosts` and `accounts`, note which mappings give the alert an impacted device or user: a
   host by `netBiosNameColumn` with `ntDomainColumn` or `dnsDomainColumn`, an account by
   `nameColumn` with `ntDomainColumn`, `dnsDomainColumn` or `upnSuffixColumn`, and each by a
   weak column alone (`nameColumn` for an account, `dnsDomainColumn` for a host).

**Expected:** step 1: record the answer (opentide assumes either). Steps 2 to 4: every
single-column mapping is accepted at create and at enable, except `registryValues` with
`valueNameColumn` alone (refused, as above).

**If not:** record each refused combination with Graph's message (its "Supported identifiers"
list names the kind's identifiers). Each becomes a row of `ENTITY_IDENTIFIERS` with
`Evidence::Observed`, the message as its reference and the date, and a case in
`crates/opentide-schema/tests/microsoft_defender.rs`; and a spec change (microsoft-defender-1.0,
Constraints). Step 5 settles `microsoft_defender_impacted_asset_identifier`: it warns, failing
`--strict` as any warning does, on a `hosts` or `accounts` mapping with none of the
columns the custom detection wizard maps to an impacted asset (`DeviceId`, `DeviceName`;
`AccountObjectId`, `AccountSid`, `AccountUpn`) and none of Sentinel's strong combinations. If the
weak mappings still show an impacted asset, drop the warning; if Graph refuses them, make it an
error with `Evidence::Observed`.

## End to end with opentide

After the curl checks, run the platform the way users will:

1. `opentide setup --platform microsoft_defender`, then fill `.opentide/configurations/platforms/microsoft_defender.toml` with one tenant whose `setup` names the three variables above.
2. `opentide doctor --live`: the tenant is reachable.
3. `opentide new rule --platform microsoft_defender`, keep the template's `schedule.frequency: 1H`,
   uncomment one `hosts` mapping, write a query (`DeviceProcessEvents | where FileName =~ "opentide-test.exe" | project Timestamp, DeviceId, ReportId`), and set `status` to a status of your
   `deployment.toml` whose strategy is `PREVIEW`.
4. `opentide validate` and `opentide validate query --platform microsoft_defender --live <file>`.
5. `opentide deploy --dry-run --platform microsoft_defender --json`: the payload is
   `PATCH {base}/opentide-<uuid>` with the body.
6. `opentide deploy --platform microsoft_defender`: the rule is **created** (`404` then `POST`).
   Deploy again: it is **updated** (one `PATCH`).
7. Set a DISABLEMENT status and deploy: `status: disabled` in the portal. Deploy the same rule with
   another uuid that the tenant does not hold: `microsoft_defender_rule_absent`, nothing created.
8. Set a DELETION status and deploy: the rule is gone. Deploy again: skipped, "no rule
   opentide-<uuid> on the tenant".
9. Delete the rule file and run `opentide deploy --prune`: a rule deployed from it is deleted by
   `opentide-<uuid>`.

**Expected:** each step as written. Any difference is a bug to file against opentide, with the
`--json` output attached.

## Results

| # | Question | Result | Graph's answer, if different | Follow-up |
|---|----------|--------|-------------------------------|-----------|
| 1 | NRT encoding (`PT0S`); an NRT query with a comment or a join (step 3) | | | |
| 2 | 404 on PATCH and DELETE, 409 on POST | | | |
| 3 | PATCH replaces nested objects | | | |
| 4 | Tactic values (`DefenseEvasion`), v19 ids | | | |
| 5 | Parent in `technique`, sub in `subTechniques` | | | |
| 6 | Every entity kind accepted; none required | | | |
| 7 | Frequencies, largest lookback | | | |
| 8 | `opentide-<uuid>` as client id, compared exactly | | | |
| 9 | Custom detail count and names; four `{{Column}}` columns in a title (step 3) | | | |
| 10 | 409 on a held name or alert title, disabled or renamed | | | |
| 11 | Required identifiers per entity kind | | | |
