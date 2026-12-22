# harfanglab_rule_name_duplicate

Two HarfangLab rules of one kind share a `name`.

Severity: warning. Reported by `opentide validate` on the later rule's `name`, in index order (harfanglab-1.0); never fails a rule. Two rules whose `harfanglab` blocks are both `sigma`, or both `yara`, have the same `name`, compared exactly as written. HarfangLab lets two rules of one kind share a name, so both live on the tenant and nothing tells them apart. A Sigma rule and a YARA file of one name do not count. The check reads the whole workspace, so a run narrowed to one rule reports it when the earlier rule is outside the run.

## Example

```yaml
# rules/a.yaml and rules/b.yaml, both:
name: Command shell started
configurations:
  harfanglab:
    sigma:
      logsource:
        category: process_creation
        product: windows
      selections:
        - name: selection
          field: Image
          value: cmd.exe
          modifiers: [endswith]
      condition: selection
```

## How to fix

Rename one of the two rules.
