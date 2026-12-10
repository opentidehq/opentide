# datadog_condition_mixed

A condition mixes `&&` and `||` without parentheses, and Datadog does not document their precedence in a condition.

Severity: warning. Reported by `opentide validate` and `opentide lint` (its `queries` check) on a `datadog` block (`platform::datadog::1.0`). Datadog documents both operators but not which binds tighter in a case condition, so `a > 1 || b > 1 && c > 1` may not mean what it reads as. Parentheses settle it: `(a > 1 || b > 1) && c > 1` is not reported, nor are two sides of `THEN` that each keep to one operator. It is an advisory: the rule validates and deploys.

## Example

```yaml
configurations:
  datadog:
    cases:
      - condition: a > 1 || b > 1 && c > 1
```

## How to fix

Add parentheses (`a > 1 || (b > 1 && c > 1)`), split the condition into two cases, which Datadog tests in order, or keep to one operator.
