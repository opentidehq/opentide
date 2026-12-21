---
title: "CIM data models and fields (detections)"
description: "The Splunk Common Information Model (CIM) data models, their datasets and field names, as the engine knows them for ES / ESCU-style `splunk.query` blocks."
---

# CIM data models and fields (detections)

The Splunk Common Information Model (CIM) data models, their datasets and field names, as the engine knows them for ES / ESCU-style `splunk.query` blocks.

Citations:

- [CIM fields](https://docs.splunk.com/Documentation/CIM/latest/User/CIMfields)
- [CIM data models](https://docs.splunk.com/Documentation/CIM/latest/User/Overview)
- Narrative field notes: [common-fields.md](common-fields.md)

After `| tstats … from datamodel=Model.Dataset`, fields are prefixed (`Processes.process_name`) until a macro such as `` `drop_dm_object_name(Processes)` `` strips the dataset prefix.

## The catalog

`data/catalogs/spl/datamodels.toml` lists every CIM data model (Alerts, Authentication, Certificates, Change, Compute_Inventory, DLP, Data_Access, Databases, Email, Endpoint, Event_Signatures, Interprocess_Messaging, Intrusion_Detection, JVM, Malware, Network_Resolution, Network_Sessions, Network_Traffic, Performance, Ticket_Management, Updates, Vulnerabilities, Web), every dataset with its lineage, and every field each dataset defines. `scripts/engine/sync_cim_datamodels.py` generates it from `splunk/pytest-splunk-addon` (`pytest_splunk_addon/data_models`, Apache-2.0), the files Splunk uses to test add-ons for CIM compliance, and adds:

- `_time`, `host`, `source`, `sourcetype` (the CIM base event) on every dataset;
- `tag` and the Enterprise Security asset and identity fields (`dest_bunit`, `dest_category`, `dest_priority`, the same for `src`, `user`, `src_user`, `dvc`, and `dest_requires_av`, `dest_should_timesync`, `dest_should_update`, `dest_is_expected`) on every root dataset of the CIM models `pytest-splunk-addon` carries;
- fields CIM 4.x defines that CIM 5 dropped (`Authentication.src_nt_domain`, `DNS.src_port`, ...), since searches written for a CIM 4.x install still read them;
- the deprecated CIM models (Application_State, Change_Analysis) and Risk by name only: their fields are never checked;
- three models Splunk documents publicly, typed from its documentation (`DOC_MODELS` in the script, each model's source recorded as a `# <Model>: <source>` comment, each dataset citing its page): `Splunk_Audit` (the CIM manual's Splunk Audit Logs page: six root datasets with their field tables and `tag=modaction`; complete, so checked like the CIM models), `Assets_And_Identities` (All_Assets, All_Identities) and `Incident_Management` (Notable_Events) from Enterprise Security's data model reference for dashboards, which names the fields its panels read rather than a field table, so their fields are never checked;
- the other Enterprise Security models (Domain_Analysis, Identity_Management, Splunk_CIM_Validation, Threat_Intelligence, UEBA) by name only: no public page lists their datasets, `pytest-splunk-addon` carries the 23 CIM models only, `splunk/security_content` no data model definitions, and the Enterprise Security app's own `datamodels.conf` and the CIM app's `Splunk_SA_CIM` ship under Splunk's proprietary licence (public copies of them are not redistributable).

Root datasets also carry `tags`, the tags that select them (see [Tag-scoped searches](#tag-scoped-searches)).

Completion offers a dataset's fields with their prefix (`Processes.process_name`, `All_Email.Filtering.filter_action`) and, after `Prefix.field=`, the values CIM expects for the field (`Authentication.action=` → `success`, `failure`, ...). Hover shows the data model.

## Checks

| Code | Severity | When |
| --- | --- | --- |
| `spl_unknown_datamodel` | error | `datamodel=`, `| datamodel M D`, `| from datamodel:M.D` or `| pivot M D` names a data model or dataset the catalog lacks that is a near miss of a CIM one (`Endpont.Processes`, `Endpoint.Process`). The suggestion is the corrected name. |
| `spl_unknown_datamodel_field` | error | `Prefix.field` names a field the dataset's root lacks that is a near miss of one it has (`Processes.proces_name` → `Processes.process_name`). |
| `spl_unknown_datamodel_field` | warning | A raw search scoped by a CIM tag names a field that is one edit from a field of the tagged dataset (`tag=authentication reason_idd=x` → `reason_id`; [Tag-scoped searches](#tag-scoped-searches)). |
| `spl_datamodel_value` | hint | After a data model reference, a literal compared with `Prefix.field` that CIM does not list for the field, when it is a near miss of a listed value (`Authentication.action=sucess` → `success`) or the field is one of a few narrow enumerations ([Expected values](#expected-values)). |

Precision over recall: sites add fields and datasets to their CIM models, and apps add data models, so a name the catalog lacks is **not** an error by itself. A near miss is one edit away for a name of up to five characters and two for a longer one (a swapped pair of letters counts as one); names shorter than four characters are never misses. Field names are case-sensitive; data model and dataset names are not.

Where the check applies:

- A data model reference brings its root dataset's prefix into scope (`datamodel=Network_Traffic` brings `All_Traffic`; `datamodel=Endpoint` brings all five Endpoint roots). A child dataset (`Authentication.Failed_Authentication`) brings its root and its own name.
- A field a child dataset defines is named by its lineage (`All_Changes.Account_Management.src_user`, `All_Email.Filtering.filter_action`).
- The prefix stops applying after `` `drop_dm_object_name(Processes)` `` (quoted or not) or `| rename Processes.* as *`. `process_name` without a prefix is never checked.
- Not checked: names in strings, macros and comments, values (`x=Processes.y`), `nodename=` dataset paths, the target of `as`, an `eval` assignment target, wildcards (`Processes.*`), and a prefix of a data model the search does not read. A subsearch has its own data model.
- Expected values are never a warning or an error: CIM lists them as recommendations, and real add-ons emit others (`DNS.reply_code=NXDOMAIN`). They are a hint ([Expected values](#expected-values)).

`splunk/security_content`'s detections are the false-positive corpus: at commit `70e15c6`, its 2,207 detections (about 21,000 `Prefix.field` references in the 1,100 that read a data model) and 404 removed detections and baselines give no `spl_unknown_datamodel` or `spl_unknown_datamodel_field` error. Dropping one letter from one CIM field in each of the 1,084 data model searches is caught in 1,081; the three it misses are rename targets (`as Processes.original_file_name`).

## Expected values

`spl_datamodel_value` is a **hint** (`Severity::Hint`), never a warning, because add-ons emit values CIM does not list. It reads `Prefix.field=value` and `Prefix.field!=value` in the stages that carry a prefix (`tstats`, `search`, `where`), for a field whose values the catalog lists, and reports the literal when it is not one of them (case apart) and either:

- it is a near miss of a listed value (the shared rule, `sucess` for `success`): the suggestion is that value; or
- the field is a narrow enumeration, where any other value is worth a second look and the hint has no suggestion: `action` of `Authentication.Authentication`, `Network_Traffic.All_Traffic`, `Endpoint.Filesystem` and `Endpoint.Registry`, and `severity` of `Alerts.Alerts` and `Intrusion_Detection.IDS_Attacks`. CIM's manual also lists `action` values for `Change.All_Changes` and `Endpoint.Processes`, but the pinned `pytest-splunk-addon` files do not, so those two are not narrow enumerations until the source lists them.

A wildcard, a token (`$x$`), a macro, a list (`IN (...)`), `==`, `<` and `>` are not checked. A prefix `drop_dm_object_name` dropped, and a plain search (`action=x`), are not checked either.

## Tag-scoped searches

CIM selects the events of a dataset by tags: `tag=process tag=report` is Endpoint.Processes, `tag=network tag=resolution tag=dns` Network_Resolution. The catalog records them as `tags` on each root dataset (`scripts/engine/sync_cim_datamodels.py`, from the search constraints of `pytest-splunk-addon`'s data model files), 28 roots of the 23 models.

A base search (before the first pipe, or a leading `| search`; each subsearch has its own) that names the tags of **exactly one** root dataset reads that dataset. The tags count only when ANDed at the top of the search: a tag that is an `OR` operand, follows `NOT`, is compared with `!=`, holds a wildcard, sits inside parentheses, a string, a macro or a subsearch selects nothing, and tags that fit two roots (`tag=change tag=ticketing`) select nothing.

The names then checked are `field=value`, `field!=value`, `field<value` and `field IN (...)` in the base search, the same in a `search` stage, the bare names of a `where` expression, and the `by` fields of `stats`, `eventstats`, `streamstats`, `chart` and `timechart`. They are checked while no stage could have made or renamed a field: `search`, `where`, `head`, `tail`, `reverse`, `dedup`, `sort`, `table`, `fields`, `regex` and `uniq` keep the scope (the last five are not read); a `stats`-family stage ends it after its `by` clause, and every other stage (`eval`, `rex`, `rename`, `lookup`, a macro, ...) ends it before.

A name is `spl_unknown_datamodel_field`, a **warning** with the field as the suggestion, when it is not a field of the dataset's tree, not a default field of an event (`_time`, `host`, `index`, `eventtype`, ...), not a column a Splunk log source of `visibility.toml` declares, and one edit (a swapped pair counts as one) from a field of the tree. A raw sourcetype has fields of its own, so the rule is stricter than the one for prefixed names: the name is lower case and six letters or more; it is not a plural or a singular of a field (`actions`, `comment` for `comments`), nor a participle or its verb (`enable` for `enabled`), nor a field spelt without its underscores (`useragent`), nor the HTTP header's spelling (`http_referer` for `http_referrer`), nor a field with one letter replaced in a word of four letters or fewer (`role_id` for `rule_id`; a swapped pair there is still a typo); and the suggestion is never a field every event has (`time` is not `_time`).

`splunk/security_content` writes no raw tag searches (3 of its 2,248 searches name a tag, none is a miss), so its false-positive figure for this check is a proxy: the 1,108 distinct lower-case field names its searches compare or group by, each tried as `tag=<tags> <name>=x` against every one of the 28 datasets, gave four names with a near miss (`comment`, `enable`, `http_referer`, `role_id`), each a real field of some add-on; the rules above leave none. The warning is the reason these are not errors.

## Indexes, sourcetypes and macros

`spl_dataset_not_declared` (warning) checks the sourcetypes a search reads against the `name` of the workspace's `system = "splunk"` log sources in `visibility.toml` (for Splunk, a log source's `name` is a sourcetype):

- `sourcetype=`, `sourcetype::` and `sourcetype IN (...)`, in the base search (before the first pipe, or a `search` command that starts the query; each subsearch has its own) and in a `tstats` `where` clause. Negated terms (`NOT sourcetype=x`, `sourcetype!=x`) are not checked.
- Indexes, `source=` and macros are not checked: `visibility.toml` declares sourcetypes only.
- Declared names may hold `*`; Splunk names match without regard to case.

Sourcetypes are checked only in a workspace with at least one Splunk log source, so a workspace that declares nothing sees no warning. Fields of raw sourcetypes are never checked: the `columns` a log source lists (`[logsources.columns]`, `Field = { type = "string" | "number" | "boolean", description = "..." }`) are offered in hover and completion for a search that reads its sourcetype (every declared Splunk column for a search that names none), and nothing more. A search with no index and no macro at all is the slow-query checks' concern (#56), not this one.

## `tstats` prefix map

| `datamodel=…` | Prefix before drop macro |
| --- | --- |
| `Endpoint.Processes` | `Processes.*` |
| `Endpoint.Filesystem` | `Filesystem.*` |
| `Endpoint.Registry` | `Registry.*` |
| `Authentication.Authentication` | `Authentication.*` |
| `Network_Traffic.All_Traffic` | `All_Traffic.*` |
| `Web.Web` | `Web.*` |
| `Intrusion_Detection.IDS_Attacks` | `IDS_Attacks.*` |
| `Malware.Malware_Attacks` | `Malware_Attacks.*` |
| `Change.All_Changes` | `All_Changes.*` |
| `Network_Resolution.DNS` | `DNS.*` |
| `Email.All_Email` | `All_Email.*` |

## Critical field set (always recognize)

### Default Splunk

`index` `sourcetype` `source` `host` `_time` `_raw` `_indextime` `splunk_server` `linecount` `punct` `eventtype` `tag` `date_hour` `date_mday` `date_month` `date_year` `date_wday` `date_zone`

### Identity / asset

`user` `src_user` `user_id` `user_name` `user_role` `user_type` `user_group` `src_nt_domain` `dest_nt_domain` `src_bunit` `dest_bunit` `user_bunit` `src_category` `dest_category` `user_category` `src_priority` `dest_priority` `user_priority`

### Network

`src` `dest` `dvc` `src_ip` `dest_ip` `src_port` `dest_port` `src_mac` `dest_mac` `src_translated_ip` `dest_translated_ip` `transport` `protocol` `bytes` `bytes_in` `bytes_out` `packets` `packets_in` `packets_out` `rule` `action` `vendor_product` `app` `duration` `ttl`

### Endpoint / process

`process` `process_name` `process_exec` `process_path` `process_id` `process_guid` `process_hash` `process_current_directory` `process_integrity_level` `parent_process` `parent_process_name` `parent_process_path` `parent_process_id` `parent_process_guid` `parent_process_exec` `original_file_name` `os`

### Raw Windows / Sysmon (not CIM, but detection-critical)

`CommandLine` `Process_Command_Line` `EventCode` `EventID` `Logon_Type` `TargetUserName` `SubjectUserName` `Image` `ParentImage` `TargetFilename` `ImageLoaded` `Hashes` `QueryName`

### File / malware / web / DNS / registry

See tables in [common-fields.md](common-fields.md). Highlights: `file_name` `file_path` `file_hash` `url` `http_method` `http_user_agent` `query` `answer` `registry_path` `registry_value_name` `service_name` `signature` `signature_id` `severity`

### ES notable / risk conventions

`firstTime` `lastTime` `count` `risk_score` `risk_object` `risk_object_type` `search_name` `normalized_risk_object`

## Related

- [common-fields.md](common-fields.md) — detailed notes / alias cheat-sheet
- [macros.md](macros.md) — `` `drop_dm_object_name` `` / CIM index macros
- [IMPLEMENTATION-GAPS.md](IMPLEMENTATION-GAPS.md)
