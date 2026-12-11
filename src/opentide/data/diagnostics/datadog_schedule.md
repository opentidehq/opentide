# datadog_schedule

A Datadog schedule's `rrule` is not an RFC 5545 recurrence rule, its `timezone` is not an IANA time zone, or its `start` is not `YYYY-MM-DDThh:mm:ss`.

Severity: error. Reported by `opentide validate` on a `datadog` block (`platform::datadog::1.0`). A block with `schedule` is a scheduled rule: Datadog runs its queries on the recurrence `rrule` (`FREQ=HOURLY`, `FREQ=MINUTELY;INTERVAL=5`, `FREQ=DAILY;BYHOUR=6`), in `timezone`, from `start` if given. Datadog refuses an `rrule` it cannot read and a `timezone` it does not know (`Europe/Paris`, `UTC`).

## Example

```yaml
configurations:
  datadog:
    schedule:
      rrule: EVERY HOUR
      timezone: Paris
```

## How to fix

Write the recurrence in RFC 5545 form (`rrule: FREQ=HOURLY`) and an IANA zone name (`timezone: Europe/Paris`).
