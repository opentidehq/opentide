# datadog_tag

A tag Datadog would refuse.

Severity: error. Reported by `opentide validate` on a `datadog` block (`platform::datadog::1.0`). Also reported by `opentide deploy` for a tenant's `tags`. A tag starts with a letter or a digit, holds only ASCII letters, digits, `_`, `-`, `:`, `.` and `/`, does not end with `:`, and is at most 200 characters. Datadog refuses any other (`a b`, `env:`, `:x`, `é:x`). Upper case is allowed: Datadog keeps a rule tag as written (`Team:SecOps`), and only signals show it in lower case.

## Example

```yaml
configurations:
  datadog:
    tags: ["team identity"]
```

## How to fix

Write the tag with the allowed characters, and give a `key:` its value: `team:identity`.
