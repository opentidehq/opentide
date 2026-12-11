# datadog_rule_reference

A Datadog signals query's `rules` names no rule of the workspace with a `datadog` block, the rule itself, or a rule with no Datadog id on the tenant; or `rules` is on a query that is not `from: signals`.

Severity: error. Reported by `opentide validate` on a `datadog` block (`platform::datadog::1.0`), and by `opentide deploy` and `validate query --live` for the tenant they reach. A query `from: signals` counts other rules' signals; `rules` lists those rules by their UUID, and opentide sends the ids Datadog gave them on the tenant (`@workflow.rule.id`). Deploy sends the rules named first, in one run, and reads each id from the deployment state: a rule not yet deployed to the tenant is refused before any request. A dry run with no tenant shows each id as `<rule:UUID>`.

## Example

```yaml
configurations:
  datadog:
    queries:
      - name: brute_force
        from: signals
        rules: [00000000-0000-4000-8003-000000000999]
```

## How to fix

Name a rule of the workspace that has a `datadog` block, and deploy it to the tenant first (or in the same run).
