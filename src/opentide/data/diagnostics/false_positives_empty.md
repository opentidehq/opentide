# false_positives_empty

A rule does not say what harmless activity sets it off. Whoever wrote the rule usually knows one harmless cause. The analyst who gets the alert does not.

Severity: info, a note. Reported by `opentide lint` (its `rules` check) and by the editor (`opentide lsp start`, `opentide tui`), at the field, or at the platform's block when the field is missing.

It reads `configurations.elastic.false_positives` and `configurations.harfanglab.sigma.false_positives`, the fields a rule has for this. A rule with neither block gets no finding, because it has nowhere to write the answer. One cause in either field is enough for the rule.

The field counts as empty when it holds nothing but one of these, in any letter case and with or without a full stop: `unknown`, `none`, `none known`, `unlikely`, `n/a`, `na`, `tbd`, `todo`, `-`.

## Example

```yaml
configurations:
  elastic:
    false_positives:
      - Unknown
```

## How to fix

Name one harmless cause, and how to recognise it:

```yaml
configurations:
  elastic:
    false_positives:
      - Backup agents that read the registry hive each night, started by svc_backup
```

If the behaviour has no harmless cause, say that in a sentence of your own.
