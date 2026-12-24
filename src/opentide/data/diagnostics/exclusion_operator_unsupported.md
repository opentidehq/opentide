# exclusion_operator_unsupported

An exclusion has an operator, a value or a `raw` that its platform cannot compile, or cannot compare without case.

Severity: error. Reported by `opentide validate` (check `schema`), and by a deploy for the rule on that tenant.

opentide never compiles a filter that excludes more or less than the entry says. Splunk takes `cidr` for IPv4 networks only, and no value with `*` or a backtick: `search` cannot escape them.

## Example

```yaml
exclusions:
  - name: scanner
    reason: The vulnerability scanner signs in from these hosts
    owner: soc-platform
    match:
      - field: CommandLine
        contains: "scan*"
```

## How to fix

Use an operator and a value the platform compares (its spec's "Exclusions" section), or write a `raw` filter in the rule.
