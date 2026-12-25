# technique_removed

A rule, a threat or an objective names an ATT&CK technique that ATT&CK has removed. It drops off a coverage map drawn for the current version.

Severity: advisory. Reported by `opentide lint` (its `rules` check) and by the editor (`opentide lsp start`, `opentide tui`), at the technique. `opentide validate` accepts the id: an object may name a technique of an older version.

It reads the object's own techniques: `techniques` of a rule, `threat.mitre_attack` and `objective.mitre_attack`. It does not read a platform's own field, such as `configurations.sentinel.alert.techniques`, which follows the version that platform is on.

## Example

```yaml
threat:
  mitre_attack:
    - T1562.001   # T1685 replaced it
```

## How to fix

Name the replacement, which the message gives. `opentide lint --fix` writes it when ATT&CK gives exactly one, and the editor has a quick fix:

```yaml
threat:
  mitre_attack:
    - T1685
```

- If the object already names the replacement, delete the old technique. `--fix` leaves this to you.
- `T0807` and `T0853` have no replacement. Name the technique that describes the behaviour now, or delete them.

If your coverage map is pinned to an older ATT&CK version, set `technique_removed = "off"` under `[codes]` in `lint.toml`.
