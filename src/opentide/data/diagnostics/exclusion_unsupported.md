# exclusion_unsupported

An enabled, unexpired exclusion is on a platform that does not compile exclusions yet, so its rule would deploy without it.

Severity: error. Reported by `opentide validate` (check `schema`).

Exclusions are compiled for Microsoft Sentinel and Microsoft Defender.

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
