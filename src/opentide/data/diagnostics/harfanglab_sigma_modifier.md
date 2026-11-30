# harfanglab_sigma_modifier

A HarfangLab Sigma selection uses a modifier the Sigma specification does not define.

Severity: warning. Reported by `opentide lint` (its `queries` check) and `opentide validate` on a HarfangLab rule (`harfanglab`) with a `sigma` block, at the entry of `sigma.selections.<N>.modifiers`. `opentide validate` does not fail on it. The modifiers are checked against the Sigma specification's list: `all`, `base64`, `base64offset`, `cased`, `cidr`, `contains`, `endswith`, `exists`, `expand`, `fieldref`, `gt`, `gte`, `lt`, `lte`, `neq`, `re` with its flags `i`, `m` and `s`, `startswith`, `utf16`, `utf16be`, `utf16le`, `wide`, `windash`, and the time parts `minute`, `hour`, `day`, `week`, `month` and `year`. They are lowercase. An entry written as `contains|all` is read as two modifiers. No HarfangLab document lists the modifiers it takes, so a modifier outside the specification may still be one HarfangLab accepts; a misspelling such as `contians` is not, and it deploys as part of the field name (`CommandLine|contians`).

## Example

```yaml
configurations:
  harfanglab:
    sigma:
      selections:
        - name: selection
          field: CommandLine
          value: mimikatz
          modifiers:
            - contians   # not a modifier
      condition: selection
```

## How to fix

Write the modifier as the Sigma specification does, in lowercase. The message names the nearest one when there is one. Then run `opentide lint --check queries` again.

```yaml
          modifiers:
            - contains
```
