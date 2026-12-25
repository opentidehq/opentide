# exclusion_invalid

An entry of a platform block's `exclusions` is not written as an exclusion, so nothing is compiled from the list.

Severity: error. Reported by `opentide validate` (check `schema`) and the language server.

An entry is refused when:

- **A key is missing or unknown.** `name`, `reason`, `owner` and one of `match` and `raw` are required.
- **`name` does not match `^[a-z0-9][a-z0-9-]{0,62}$`.**
- **It has both `match` and `raw`, or neither.**
- **It is written in the form before exclusions 1.0,** with `query` or `tenant`. Neither key is read, and the rule does not deploy while it holds one.
- **A condition does not have exactly one of `is`, `contains`, `starts_with`, `ends_with` and `cidr`,** or a value or list is empty. A string value holds no control character.
- **A `cidr` network has host bits set (`10.20.0.7/24`) or is a `/0`.**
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

Follow the message: give each condition one operator and the entry exactly one of `match` and `raw`.

Rewrite a Sentinel or Defender entry that has `query` or `tenant`. `opentide migrate` does it for every rule; it is a dry run unless you add `--apply`:

```bash
opentide migrate --exclusions-owner <team> --exclusions-expire-in <n>d --apply
```

By hand:

| Before | After |
|--------|-------|
| `query` | `raw`, the same text |
| `tenant: a` | `tenants: [a]` |
| `let` | `let`, unchanged |
| no `name`, `owner` | add both (`migrate` writes `legacy-<n>` and the owner you give) |
| no `expires` | add one when the entry has `tenants` |
