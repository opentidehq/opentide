# The repository the terminal and workspace tests start from

One threat, one objective and one Sentinel rule. `tests/common/tutorial.rs` writes each
block to the path named above it. The published tutorial has its own files: these lines and
columns are what the tests assert on, so they do not follow it.

Create `objects/threats/simulated-actor.yaml`:

```yaml
name: Simulated Actor
criticality: High
metadata:
  uuid: 00000000-0000-4000-8001-000000000001
  schema: threat::1.0
  version: 1
  created: 2026-01-01
  modified: 2026-01-02
  tlp: clear
  author: Tutorial Author
  organisation:
    uuid: 00000000-0000-4000-8000-000000000099
    name: Example Corp
threat:
  description: Simulated threat actor exercising credential access
  severity: Substantial incident
  impact:
    - Data Breach
  leverage:
    - Information Gathering
  viability: Likely
  terrain: Endpoint workstations and user devices.
  surface:
    - OS::Windows::Desktop
  mitre_attack:
    - T1059
  actors:
    - name: att&ck::G0006
```

Create `objects/objectives/credential-access-objective.yaml`:

```yaml
name: Credential Access Objective
metadata:
  uuid: 00000000-0000-4000-8002-000000000001
  schema: objective::1.0
  version: 1
  created: 2026-01-01
  modified: 2026-01-02
  tlp: clear
  author: Tutorial Author
  organisation:
    uuid: 00000000-0000-4000-8000-000000000099
    name: Example Corp
objective:
  priority: High
  type: Threat
  description: Detect credential access techniques
  composition:
    strategy: Combined
    description: Compose signals for credential access detection
  threats:
    - 00000000-0000-4000-8001-000000000001   # the threat from step 3
  signals:
    - name: Suspicious logon signal
      uuid: 00000000-0000-4000-8099-000000000001
      description: Suspicious authentication activity
      severity: Medium
      methodology: Statistical
      entities: [Host::Hostname]
      data:
        availability: Complete
        requirements: Security event logs
```

Create `objects/rules/sentinel-kql-rule.yaml`:

```yaml
name: Sentinel KQL Rule
metadata:
  uuid: 00000000-0000-4000-8003-000000000001
  schema: rule::1.0
  version: 1
  created: 2026-01-01
  modified: 2026-01-02
  tlp: clear
  author: Tutorial Author
  organisation:
    uuid: 00000000-0000-4000-8000-000000000099
    name: Example Corp
description: Detects credential access via suspicious process creation
status: STAGING
severity: High
techniques: [T1059]
detection_model: 00000000-0000-4000-8002-000000000001   # the objective from step 4
response:
  alert_severity: High
configurations:
  sentinel:
    enabled: true
    name: Sentinel KQL Rule
    status: STAGING
    query: |
      SecurityEvent
      | where EventID == 4688
      | take 1
    scheduling:
      frequency: PT1H
      lookback: PT2H
    alert:
      title: Sentinel KQL Rule
      suppression: false
    grouping:
      event: SingleAlert
      alert:
        enabled: false
```
