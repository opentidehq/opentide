# harfanglab_unknown_setting

A HarfangLab `action`, `maturity` or `confidence` is not a word opentide knows, so the rule deploys with another one.

Severity: warning. Reported by `opentide validate` and `opentide lint` (its `queries` check) on a `harfanglab` block (harfanglab-1.0), at the key it is about. The words are matched exactly, capitals included. Any other string deploys as the last column says, so `action: Block` only alerts.

| Key | Words | Any other string deploys as |
|---|---|---|
| `action` | `Alert`, `Alert & Block`, `Alert, Block & Quarantine` | `Alert` |
| `maturity` | `Stable`, `Testing`, `Experimental` | `Experimental` |
| `confidence` | `Weak`, `Moderate`, `Strong` | `Moderate` |

It is an advisory: the rule validates and deploys.

## Example

```yaml
configurations:
  harfanglab:
    action: Block
    maturity: stable
```

## How to fix

Write one of the words in the table. Then run `opentide lint --check queries` again.

```yaml
configurations:
  harfanglab:
    action: Alert & Block
    maturity: Stable
```
