# harfanglab_block_not_stable

A HarfangLab block blocks or quarantines, but its maturity is not `Stable`, so the agent only alerts.

Severity: warning. Reported by `opentide validate` and `opentide lint` (its `queries` check) on a `harfanglab` block (harfanglab-1.0), at `configurations.harfanglab.action`. HarfangLab blocks or quarantines only with a stable rule; a rule deployed as testing or experimental never does. The warning fires when `action` is `Alert & Block` or `Alert, Block & Quarantine` and `maturity` is anything but `Stable`, including the default `Experimental` when the key is left out. Any other `action` deploys as an alert and earns no warning. It is an advisory: the rule validates and deploys.

## Example

```yaml
configurations:
  harfanglab:
    action: Alert & Block
    # maturity is left out: it defaults to Experimental
```

## How to fix

Set `maturity: Stable` when the rule should block or quarantine, or set `action: Alert` when it should only alert. Then run `opentide lint --check queries` again.

```yaml
configurations:
  harfanglab:
    action: Alert & Block
    maturity: Stable
```
