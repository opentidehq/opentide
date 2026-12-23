# exclusion_invalid

An entry of a platform block's `exclusions` is not written as an exclusion, so nothing is compiled from the list.

Severity: error. Reported by `opentide validate` (check `schema`) and the language server.

An entry is refused when:

- **A key is missing or unknown.** `name`, `reason`, `owner` and one of `match` and `raw` are required.
- **`name` does not match `^[a-z0-9][a-z0-9_-]{0,62}$`.**
- **It has both `match` and `raw`, or neither;** or both a legacy key and its new one (`query` and `raw`, `tenant` and `tenants`).
- **A condition does not have exactly one of `is`, `contains`, `starts_with`, `ends_with` and `cidr`,** or a value or list is empty.
- **`let` stands without `raw`,** or on a block whose language is not KQL.
- **`expires` is not a `YYYY-MM-DD` date,** or `tenants` is an empty list.

## Example

```yaml
exclusions:
  - name: scanner
    reason: The vulnerability scanner signs in from these hosts
    owner: soc-platform
    match:
      - field: Account
        is: scanner
        contains: svc   # two operators
```

## How to fix

Follow the message: give each condition one operator and the entry exactly one of `match` and `raw`. A Sentinel or Defender entry written with `query` or `tenant` needs `name` and `owner` added.
