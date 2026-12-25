# exclusion_unsupported

An enabled, unexpired exclusion is on a platform, or a kind of rule, that compiles none, so its rule would deploy without it.

Severity: error. Reported by `opentide validate` (check `schema`).

The message says why: the platform cannot take exclusions (Bitdefender, HarfangLab YARA rules, Elastic `machine_learning` rules), or this opentide does not compile the platform's exclusions yet. `opentide info --json` prints each platform's mode and state in `platforms[].exclusions`: `available` where this opentide compiles it, `pending` where it does not yet.

## Example

```yaml
exclusions:
  - name: scanner
    reason: The vulnerability scanner signs in from these hosts
    owner: soc-platform
    match: [{field: user, is: scanner}]
```

## How to fix

Write the filter in the block's `query`, or set `enabled: false` on the entry to keep it as a record.
