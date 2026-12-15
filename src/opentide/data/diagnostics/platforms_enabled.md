# platforms_enabled

Which platforms the workspace enables.

Reported by `opentide doctor`, each platform with its `backtest` capability: `no, target <fidelity>` while a backtest is planned but none has shipped, plain `no` where no backtest exists, the fidelity itself once one has shipped. Warns when none is enabled: rules validate but nothing deploys.

## Example

```text
✓ Enabled: sentinel (backtest no, target replayed) · platforms_enabled
```

## How to fix

Enable one with `opentide setup platforms --<platform>` (`--sentinel`, `--splunk`, …).
