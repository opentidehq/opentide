# harfanglab_sigma_condition

A HarfangLab Sigma `condition` names a selection the block does not define, or a `1 of`/`all of` pattern that matches none.

Severity: error. Reported by `opentide validate` (its `schema` check), `opentide lint` and the editor on a HarfangLab rule (`harfanglab`) with a `sigma` block, at its `condition`. Each name in the condition (`selection`, `filter`), and each `1 of <pattern>` or `all of <pattern>` pattern (`selection_*`), must be the `name` of an entry of `sigma.selections`; `1 of them` and `all of them` need at least one selection. `and`, `or`, `not` and parentheses are read in any case, and an aggregation after a `|` is not read. HarfangLab refuses a rule whose condition names a selection it does not define, at deploy. The message names the selection and, when one is close to it, the one it may mean.

## Example

```yaml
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
          modifiers:
            - endswith
      condition: selection and not filter   # no selection named filter
```

## How to fix

Define the selection under `sigma.selections` with the same `name`, or correct the name in `condition` (names are case-sensitive). A pattern such as `filter_*` needs at least one selection whose name matches. Then run `opentide validate` again.

```yaml
      selections:
        - name: selection
          field: Image
          value: cmd.exe
          modifiers:
            - endswith
        - name: filter
          field: ParentImage
          value: explorer.exe
          modifiers:
            - endswith
      condition: selection and not filter
```
