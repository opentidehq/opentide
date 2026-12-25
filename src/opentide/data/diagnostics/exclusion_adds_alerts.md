# exclusion_adds_alerts

An enabled, unexpired exclusion is on a rule whose form does not show that removing events can only remove alerts. An exclusion asks for fewer alerts, and on a rule that alerts because something is missing, too few or never seen before, it can raise one.

Severity: error. Reported by `opentide validate` (check `schema`), by the language server on the entry, and by a deploy, which fails the rule on that tenant before it sends anything.

The message names the entry and the rule, the text of the rule that makes the entry unsafe, what would go wrong, and what to do instead. opentide judges the form of the rule, never the entry's values, and refuses a form it cannot read.

## Which rules take an exclusion

| Platform | Taken | Refused, among others |
|---|---|---|
| `microsoft_defender`, `crowdstrike`, `sentinel_one`, `carbon_black_cloud`, `harfanglab`, `sysdig` | every rule that takes exclusions: each alerts on a row, on an event, or on at least so many | |
| `sentinel` | no `trigger`, an NRT rule, or `trigger.operator: GreaterThan` | `LessThan`, `Equal`, `NotEqual` |
| `splunk` | a trigger on every result, or on a number that is `greater than` | the other comparators (`drops by` and `rises by` compare with an earlier run, which the filter changes too); a `custom` condition, which is a search of its own |
| `elastic` | `query`, `threshold`, `threat_match` and `esql`; `eql` with no missing event (`![...]`), no `until` and no pipe; and an entry on a key | the other `eql` rules, and `new_terms` |
| `google_secops` | a `condition` that neither negates the entry's event variable nor a group in parentheses, bounds a count only from below (`#e > 5`, `#e >= 5`), and reads an outcome variable of a rule with a `match` section only so, where it is one `count`, `count_distinct` or `max` | `!$e`, `#e = 0`, `#e < 3`, an outcome that is a sum, an average or a minimum |
| `exabeam` | every threshold is a `count`, `unique_count` or `max` that is `more_than`, or a `value` | `less_than`; `min`, `sum` and `average` |
| `datadog` | `threshold`, `sequence` and `third_party`, where every condition, of a case or a step, compares a query with a number by `>` or `>=`, and no query has a `sum` | `<`, `<=`, a query compared with a query; `new_value`, `anomaly` and `impossible_travel` |
| `graylog` | no `aggregation`, or a condition of `count`, `card` and `max` by `>` or `>=` | `<`, `<=`, `==`, `NOT`, and the other functions |

**An entry on a key.** On an Elastic `eql` sequence, a key is a field of the `by` right after `sequence`, which every step shares; on `new_terms`, a field of `new_terms.fields`. An entry whose `match` conditions are all on keys takes away everything about the values it names, the missing event and the history included, so it is taken, on a field that ECS defines with one value per event. A rule with an EQL pipe takes no entry, a key's included.

## Example

The entry, refused on a rule that asks for fewer than three results:

```yaml
configurations:
  sentinel:
    query: Heartbeat | where Computer startswith "dc-"
    trigger:
      operator: LessThan
      threshold: 3
    exclusions:
      - name: lab-hosts
        reason: The lab domain controllers are switched off at night.
        owner: soc-platform
        match: [{field: Computer, starts_with: dc-lab}]
```

## How to fix

Change what the rule detects in its query, or put the entry where removing events can only remove alerts. A change to the query applies to every tenant and is reviewed as one. A `raw` filter in place of `match` is held to the same rule. For an entry of `exclusions.toml`, leaving the rule out of its `rules` or `flags` also answers the finding.

### Sentinel and Splunk triggers

Move the test into the query and alert on more than 0 results. The entry then removes result rows, on a column the query returns.

```yaml
# Before
query: Heartbeat | where Computer startswith "dc-" | distinct Computer
trigger:
  operator: LessThan
  threshold: 3
# After
query: |
  Heartbeat
  | where Computer startswith "dc-"
  | summarize Total = dcount(Computer)
  | where Total < 3
trigger:
  operator: GreaterThan
  threshold: 0
```

### EQL missing events and `until`

Write the exception on a step that has to happen, or exclude on a key.

```yaml
# Before: exclusions on source.ip
query: |
  sequence by user.name with maxspan=1h
    [any where event.action == "user.mfa.factor.deactivate"]
    ![any where event.action == "user.mfa.factor.activate"]
# After
query: |
  sequence by user.name with maxspan=1h
    [any where event.action == "user.mfa.factor.deactivate" and not cidrMatch(source.ip, "192.0.2.0/24")]
    ![any where event.action == "user.mfa.factor.activate"]
```

### EQL pipes

A pipe such as `tail` picks other events in place of the excluded ones. Remove it.

```yaml
# Before
query: process where process.name == "cmd.exe" | tail 5
# After
query: process where process.name == "cmd.exe"
```

### `new_terms`

The history loses the excluded events too, so a value seen only in them looks new. Exclude on a field of `new_terms.fields`.

```yaml
type: new_terms
new_terms:
  fields: [host.name]
exclusions:
  # Before: {field: source.ip, is: 192.0.2.7}
  - name: build-host
    reason: The build host runs new tools every day.
    owner: soc-platform
    match: [{field: host.name, is: build-01}]
```

### Google SecOps negated and bounded events

Exclude on an event variable the condition needs, not on the missing one.

```yaml
condition: $off and not $on
exclusions:
  # Before: {field: $on.principal.ip, is: 192.0.2.7}
  - name: office
    reason: The office network is expected.
    owner: soc-platform
    match: [{field: $off.principal.ip, is: 192.0.2.7}]
```

### Counts from above, two counts compared, and `NOT`

Fewer events is what such a rule can alert on. Take the source out of the rule's query, if the rule is not to watch it at all.

```yaml
# Before: exclusions on source
query: source:vpn
aggregation:
  condition: count() == 0
# After, with no exclusion
query: source:vpn AND NOT source_host:lab
aggregation:
  condition: count() == 0
```

### Averages, minimums and sums

The statistic can rise when an event is taken away. Alert on a count or a maximum, or write the condition in the query.

```yaml
# Before
aggregation:
  condition: avg(bytes) > 1000000
# After
aggregation:
  condition: max(bytes) > 1000000
```

### Datadog `new_value`, `anomaly` and `impossible_travel`

What is normal is learned without the excluded events, so normal events can look new. Write the condition in the query, if the rule is not to learn from those events at all.

```yaml
# Before: exclusions on @usr.id
queries:
  - query: source:auth
    new_value: ['@network.client.ip']
# After, with no exclusion
queries:
  - query: source:auth -@usr.id:svc_scanner
    new_value: ['@network.client.ip']
```
