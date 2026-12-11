# datadog_query_name

A query name is not `[a-z][a-z0-9_]*`, or is a duplicate.

Severity: error. Reported by `opentide validate` on a `datadog` block (`platform::datadog::1.0`). Conditions call queries by name. An unnamed query is called `a`, `b`, … by its position, so a query named `a` after an unnamed first query clashes with it. A `new_value` query may be named, as Datadog's own are; it is sent without a name when it has none.

## Example

```yaml
configurations:
  datadog:
    queries:
      - name: Failed-Logins
        query: source:okta @evt.outcome:FAILURE
```

## How to fix

Use lower-case letters, digits and underscores, starting with a letter (`failed_logins`), and give each query its own name.
