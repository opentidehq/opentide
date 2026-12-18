[Catalogue](../README.md) / [Detection rules](README.md)

# Elastic KQL Rule

*Detection rule · `rule::1.0` · version 1 · modified 2026-01-02 · TLP:CLEAR*

Simulated Elastic rule for CLI E2E corpus.

| Property | Value |
| --- | --- |
| Severity | High |
| Detection model | [Credential Access Objective](../objectives/credential-access-objective.md) |
| ATT&CK | [`T1059`](https://attack.mitre.org/techniques/T1059) Command and Scripting Interpreter |
| Platforms | Elastic Security: `STAGING` (PREVIEW runs) |

**On this page:** [Deployment](#deployment) · [Platform configuration](#platform-configuration) · [Response](#response) · [ATT&CK techniques](#attck-techniques) · [Detection coverage](#detection-coverage) · [Metadata](#metadata)

## Deployment

What `opentide deploy` does with this rule: each platform block's status, the runs that act on it, and the tenants they reach.

| Platform | Status | Deployed by | Tenants | Block enabled |
| --- | --- | --- | --- | --- |
| Elastic Security | `STAGING` | PREVIEW runs | `staging` | yes |

- `STAGING` (strategy `PREVIEW`): Deployed in staging environment for operational testing

```mermaid
flowchart LR
    accTitle: Deployment map of Elastic KQL Rule
    accDescr: The platforms the rule deploys to, at their status, and the tenants each run reaches.
    subgraph lane1["Detection rule"]
        rul1["Elastic KQL Rule"]
    end
    subgraph lane2["Platforms"]
        plt1[("Elastic Security<br>STAGING")]
    end
    subgraph lane3["Tenants"]
        ten1[["staging"]]
    end
    rul1 --> plt1
    plt1 -->|"PREVIEW"| ten1
    classDef rule fill:#e9f7ef,stroke:#067647,color:#053321
    classDef platform fill:#f2f4f7,stroke:#475467,color:#101828
    classDef tenant fill:#f4f3ff,stroke:#5925dc,color:#21125a
    classDef focus stroke-width:3px
    class rul1 rule
    class plt1 platform
    class ten1 tenant
    class rul1 focus
    style lane1 fill:transparent,stroke:#98a2b3,stroke-dasharray:4 4
    style lane2 fill:transparent,stroke:#98a2b3,stroke-dasharray:4 4
    style lane3 fill:transparent,stroke:#98a2b3,stroke-dasharray:4 4
```

*Shapes:* rectangle = detection rule; cylinder = platform; subroutine box = tenant; bold outline = this page. *Lines:* solid line = deployed, by the runs named on the line.

### Tenant targeting

| Platform | Tenant | Reached by | Remote ID |
| --- | --- | --- | --- |
| Elastic Security | `staging` | PREVIEW runs | - |

## Platform configuration

### Elastic Security

Status `STAGING` · deployed by PREVIEW runs · tenants: `staging` · schema `platform::elastic::1.0`

**`query`** (Kibana KQL): The event query, in the language the type selects.

```kql
process.name: "powershell.exe"
```

| Setting | Value | Description |
| --- | --- | --- |
| `type` | `query` | Rule type: `query`, `eql`, `esql`, `threshold`, `new_terms`, `threat_match` or `machine_learning`. |
| `language` | `kuery` | `kuery` (KQL) or `lucene`, for the event query of `query`, `threshold`, `new_terms`, and `threat_match`. |
| `index` | `logs-*` | Index patterns. |
| `scheduling.interval` | `5m` | Runs every. |
| `scheduling.lookback` | `1m` | Additional look-back time. `0m` is valid. |
| `building_block` | `false` *(default)* | Building block rule: alerts are hidden from the default Alerts view. |

## Response

| Property | Value |
| --- | --- |
| Alert severity | High |

## ATT&CK techniques

| Technique | Name | Tactics | Summary |
| --- | --- | --- | --- |
| [`T1059`](https://attack.mitre.org/techniques/T1059) | Command and Scripting Interpreter | Execution | Adversaries may abuse command and script interpreters to execute commands, scripts, or binaries. |

## Detection coverage

```mermaid
flowchart LR
    accTitle: Detection coverage of Elastic KQL Rule
    accDescr: Threat vectors on the left are detected by the objectives, signals and rules to their right.
    subgraph lane1["Threat vectors"]
        thr1{{"Simulated Actor"}}
    end
    subgraph lane2["Detection objectives"]
        obj1(["Credential Access<br>Objective"])
    end
    subgraph lane3["Signals"]
        sig1(("Suspicious logon signal"))
    end
    subgraph lane4["Detection rules"]
        rul1["Elastic KQL Rule"]
    end
    thr1 --> obj1
    obj1 --> sig1
    sig1 --> rul1
    classDef threat fill:#fdecea,stroke:#b42318,color:#3d0c09
    classDef objective fill:#fff4e5,stroke:#b54708,color:#3d1d02
    classDef signal fill:#eaf2fd,stroke:#1d4ed8,color:#0b1f4d
    classDef rule fill:#e9f7ef,stroke:#067647,color:#053321
    classDef focus stroke-width:3px
    class thr1 threat
    class obj1 objective
    class sig1 signal
    class rul1 rule
    class rul1 focus
    style lane1 fill:transparent,stroke:#98a2b3,stroke-dasharray:4 4
    style lane2 fill:transparent,stroke:#98a2b3,stroke-dasharray:4 4
    style lane3 fill:transparent,stroke:#98a2b3,stroke-dasharray:4 4
    style lane4 fill:transparent,stroke:#98a2b3,stroke-dasharray:4 4
```

*Shapes:* hexagon = threat vector; stadium = detection objective; circle = detection signal; rectangle = detection rule; bold outline = this page.

### Related objects

| Type | Object | Direction |
| --- | --- | --- |
| Threat | [Simulated Actor](../threats/simulated-actor.md) | Upstream |
| Objective | [Credential Access Objective](../objectives/credential-access-objective.md) | Upstream |

## Metadata

| Field | Value |
| --- | --- |
| UUID | `00000000-0000-4000-8003-000000000009` |
| Schema | `rule::1.0` |
| Version | `1` |
| Created | `2026-01-01` |
| Modified | `2026-01-02` |
| TLP | clear (`TLP:CLEAR`) |

<!-- Generated by opentide (opentide generate docs). Edit the object's YAML instead: this page is rewritten on every run. -->
