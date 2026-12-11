# sysdig_source_managed_only

The Sysdig block's `source` is one only Sysdig-managed policies hold.

Severity: error. Reported by `opentide validate` (its `schema` check) on a Sysdig rule (`sysdig`), at `configurations.sysdig.source`, and shown by an editor running `opentide lsp start`. Sysdig's `observation` rules (`obs.occurs`, `obs.link`) belong to the policies Sysdig maintains; Sysdig refuses to create or change a custom rule of that source (`400 Rules with a source=observation can not be created in or modified by individual updates`), so the deploy would fail.

## Example

```yaml
configurations:
  sysdig:
    source: observation
    condition: obs.occurs["..."]
```

## How to fix

Write the rule against a source a custom rule may name, usually `syscall` (its process, file and network fields), and leave Sysdig's managed `observation` rules to Sysdig.
