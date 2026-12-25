---
title: Models
description: "Read rules, objectives and threats as typed Python objects with opentide.models."
---

# Models

`opentide.models` gives you a typed class for each kind of object you author. Use it when you want attributes and validation instead of plain dictionaries.

## Read an object file

Pick the class that matches the file's `metadata.schema`. opentide does not read YAML for you, so use `pip install pyyaml` or any YAML 1.2 reader:

```python
import yaml
from opentide.models import DetectionRule, DetectionRule_v1_1

REVISIONS = {"rule::1.0": DetectionRule, "rule::1.1": DetectionRule_v1_1}
with open("objects/rules/ci-key-used-outside-ci.yaml", encoding="utf-8") as file:
    document = yaml.safe_load(file)
rule = REVISIONS[document["metadata"]["schema"]].model_validate(document)
```

To read the whole workspace at once, use [`Workspace`](./workspace.md) instead.

## Use a model

The YAML you write maps one to one onto attributes:

```python
rule.name
# schema_id is the YAML `metadata.schema`, and schema a read-only alias
rule.metadata.schema_id         # "rule::1.0"
rule.metadata.schema            # "rule::1.0"
# an objective UUID, or a signal UUID under one
rule.detection_model
rule.configurations.sentinel.query
```

The classes have the usual Pydantic methods: `model_validate`, `model_validate_json`, `model_dump`, `model_dump_json`, `model_copy` and `model_json_schema`. Equality, hashing, `repr` and pickling work too.

- They are frozen. Setting an attribute raises. Use `model_copy(update=...)` for a changed, validated copy.
- Importing `opentide.models` does not load Pydantic.
- `__tide_fields__` lists a class's fields, with attribute and serialised names.
- There is no `model_fields`, `model_construct`, `model_rebuild` or `model_post_init`. Use `__tide_fields__` for fields, and `model_validate` to build an object.

### Handle a validation error

`model_validate` raises `opentide.models.ValidationError`, a `ValueError`. Read `errors()`, not the text: each entry has `type`, `loc` and `msg`.

```python
from opentide.models import DetectionRule, DetectionRule_v1_1, ValidationError
DetectionRule_v1_1.__schema_identifier__  # "rule::1.1"
DetectionRule.__module__                   # "opentide._native.models"
issubclass(ValidationError, ValueError)    # True
```

## Classes

| Class | Schema ID | Module |
|-------|-----------|--------|
| [`DetectionRule`](/docs/specifications/specs/objects/rule-1.0/) | `rule::1.0` | `opentide.models.rule` |
| [`DetectionRule_v1_1`](/docs/specifications/specs/objects/rule-1.1/) | `rule::1.1` | `opentide.models.rule` |
| [`DetectionObjective`](/docs/specifications/specs/objects/objective-1.0/) | `objective::1.0` | `opentide.models.objective` |
| [`DetectionObjective_v1_1`](/docs/specifications/specs/objects/objective-1.1/) | `objective::1.1` | `opentide.models.objective` |
| [`ThreatVector`](/docs/specifications/specs/objects/threat-1.0/) | `threat::1.0` | `opentide.models.threat` |
| [`ThreatVector_v1_1`](/docs/specifications/specs/objects/threat-1.1/) | `threat::1.1` | `opentide.models.threat` |

```python
from opentide.models.rule import DetectionRule
DetectionRule.__schema_identifier__  # "rule::1.0"
```

Each class name links to its specification, which lists every key.

## Rule fields

| Attribute | Type | Notes |
|-----------|------|-------|
| `name` | `str` | Display name |
| `metadata` | `ObjectMetadata` | `uuid`, `schema_id`, `version`, `tlp` |
| `description` | `str` | What the rule detects |
| `status` | `str \| None` | Read by no command. See the note below |
| `severity` | `str \| None` | Severity vocabulary |
| `techniques` | `list[str]` | ATT&CK technique ids |
| `configurations` | `RuleConfigurations` | One typed block per platform (preferred) |
| `platforms` | `dict` | Legacy flat platform dictionary |
| `detection_model` | `str \| None` | UUID of the objective, or signal, this rule implements |
| `response` | `RuleResponse \| None` | Alert and response playbook |

A rule deploys, and is promoted, by each platform block's `status` (`platform_statuses`), not by the top-level `status`. Deploy sends `response.alert_severity`, and `displayed_severity` is that value, else `severity`.

### Schema fields

`ObjectMetadata.schema_id` holds the YAML `metadata.schema`. Validation accepts either key, and `model_dump(by_alias=True)["schema"]` writes it back as `schema`.

On a platform block, `platform_schema` holds the block's `schema`, and `.schema` reads it (`None` if the block declares none).

## Platform blocks

`rule.configurations` is a `RuleConfigurations` (`opentide.models.platform`). Every block has `enabled`, `name`, `platform_schema`, `status`, `flags`, `tenants` and `contributors`. Nested objects are in `opentide.models.platform_configs`.

```python
rule.configurations.sentinel.query
# the block's YAML `schema`, or None
rule.configurations.sentinel.schema
rule.configurations.sentinel.scheduling.frequency  # "PT1H"
```

### Platform configuration models

| Class | YAML key | Spec |
|-------|----------|------|
| `SentinelConfig` | `sentinel` | [sentinel-1.0](/docs/specifications/specs/platforms/sentinel-1.0/) |
| `MicrosoftDefenderConfig` | `microsoft_defender` | [microsoft-defender-1.0](/docs/specifications/specs/platforms/microsoft-defender-1.0/) |
| `SplunkConfig` | `splunk` | [splunk-1.0](/docs/specifications/specs/platforms/splunk-1.0/) |
| `SentinelOneConfig` | `sentinel_one` | [sentinel-one-1.0](/docs/specifications/specs/platforms/sentinel-one-1.0/) |
| `CrowdstrikeConfig` | `crowdstrike` | [crowdstrike-1.0](/docs/specifications/specs/platforms/crowdstrike-1.0/) |
| `HarfangLabConfig` | `harfanglab` | [harfanglab-1.0](/docs/specifications/specs/platforms/harfanglab-1.0/) |
| `CarbonBlackConfig` | `carbon_black_cloud` | [carbon-black-cloud-1.0](/docs/specifications/specs/platforms/carbon-black-cloud-1.0/) |
| `ElasticConfig` | `elastic` | [elastic-1.0](/docs/specifications/specs/platforms/elastic-1.0/) |
| `SysdigConfig` | `sysdig` | [sysdig-1.0](/docs/specifications/specs/platforms/sysdig-1.0/) |
| `BitdefenderConfig` | `bitdefender` | [bitdefender-1.0](/docs/specifications/specs/platforms/bitdefender-1.0/) |
| `GraylogConfig` | `graylog` | [graylog-1.0](/docs/specifications/specs/platforms/graylog-1.0/) |
| `ExabeamConfig` | `exabeam` | [exabeam-1.0](/docs/specifications/specs/platforms/exabeam-1.0/) |
| `GoogleSecopsConfig` | `google_secops` | [google-secops-1.0](/docs/specifications/specs/platforms/google-secops-1.0/) |
| `DatadogConfig` | `datadog` | [datadog-1.0](/docs/specifications/specs/platforms/datadog-1.0/) |

The schema id of each block is `platform::<key>::1.0`.

## Objective fields

| Attribute | Type | Notes |
|-----------|------|-------|
| `name` | `str` | Display name |
| `metadata` | `ObjectMetadata` | Shared metadata |
| `objective` | `ObjectiveBody` | `priority`, `type`, `composition` (the strategy), `signals`, `threats` and more |

```python
# obj is a DetectionObjective, read as the rule above
# threat UUIDs
obj.objective.threats
[s.name for s in obj.objective.signals]
```

### Reused signals in objective::1.1

`DetectionObjective_v1_1` has the same fields. Each entry of its `signals` is a `DetectionSignal` (a definition) or a `SignalBinding`. A binding has one attribute, `reuse`: the UUID of a signal another objective defines.

```python
from opentide.models.objective import DetectionObjective_v1_1, SignalBinding
objective = DetectionObjective_v1_1.model_validate(document)   # metadata.schema: objective::1.1
[s.reuse for s in objective.objective.signals if isinstance(s, SignalBinding)]
```

Validation refuses an entry that mixes `reuse` with definition fields (`signal_entry_mixed`). It refuses a `reuse` that is not a UUID v4 (`invalid_uuid`). `objective::1.0` has no bindings.

## Threat fields

| Attribute | Type | Notes |
|-----------|------|-------|
| `name` | `str` | Display name |
| `criticality` | `str` | Criticality vocabulary |
| `metadata` | `ObjectMetadata` | Shared metadata |
| `threat` | `ThreatBody` | `severity`, `impact`, `leverage`, `terrain`, `surface`, `att&ck`, `actors`, `cve` and more |

`impact` and `leverage` are non-empty lists of vocabulary names. `actors` is a list of `ThreatActor`.

```python
# threat is a ThreatVector, read as the rule above
threat.threat.mitre_attack      # ["T1059"]
# free-form prose
threat.threat.terrain
# vocabulary names, such as "OS::Windows::Desktop"
threat.threat.surface
# vocabulary names, such as "Data Breach"
threat.threat.impact
# a list or None: CVE, GHSA or GCVE ids
threat.threat.cve
# ThreatActor objects or None, named like "att&ck::G0006"
threat.threat.actors
```

## Coming from 0.x

The methods the old registry put on a rule are now on `Workspace` and `Connection`. See [Migrating to Workspace](./migration.md).

## Related

- [Workspace](./workspace.md)
- [Object model](../usage/concepts/object-model.md)
