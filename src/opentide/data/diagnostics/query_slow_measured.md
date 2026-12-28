# query_slow_measured

The platform says one run of the query took longer than `[queries] max_runtime` in `lint.toml`.

Severity: advisory. Reported by `opentide validate query --live` and `opentide backtest`, in the run that measured it, for the slowest run on each tenant. `opentide lint` asks no tenant, so it lists the code under `skipped`. Without a `max_runtime` nothing is reported. It never changes the exit code. A query's shape only hints at its cost; the platform knows the real run time.

opentide compares only the time the platform reports, never the time an answer took to arrive. `opentide backtest` leaves out a query that covers many runs of the rule at once, and a measurement from the cache.

| Platform | `validate query --live` | `backtest` |
|----------|-------------------------|------------|
| Datadog | A `.datadog` search or a rule's hunt | Yes |
| Elastic | The rule preview | Yes |
| Microsoft Sentinel | Yes | Yes |
| CrowdStrike Falcon | No tenant check | Yes |
| Splunk | No, the check only parses the query | Yes |

Bitdefender GravityZone, Carbon Black Cloud, Exabeam, Google SecOps, Graylog, HarfangLab, Microsoft Defender, SentinelOne and Sysdig document no run time, so they never report it.

## Example

```toml
# lint.toml: a rule whose run took two minutes is reported
[queries]
max_runtime = "30s"
```

## How to fix

Filter earlier and read fewer sources or a shorter range. Start with the performance findings beside this one. If the rule runs once a day and its cost is accepted, raise `max_runtime`, or turn the code off for that rule with an `[[overrides]]` entry.
