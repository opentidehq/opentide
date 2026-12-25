---
title: Reusing signals
description: Let several objectives share one signal, instead of describing the same evidence twice.
---

# Reusing signals

The same evidence often serves two objectives. A key used from an unknown address matters to "Stolen CI key in use" and to "Cloud account takeover". With `objective::1.1`, the second objective points at the first one's signal.

## Point at a signal

Add an entry with `reuse` and the signal's UUID:

```yaml
name: Cloud account takeover
metadata:
  uuid: 00000000-0000-4000-8002-000000000002
  schema: objective::1.1
  version: 1
  created: 2026-01-01
  modified: 2026-01-02
  tlp: clear
objective:
  priority: High
  type: Threat
  description: See someone take over a cloud account.
  composition:
    strategy: Combined
    description: The stolen key, then a new administrator.
  signals:
    - reuse: 00000000-0000-4000-8099-000000000001
    - name: New administrator
      uuid: 00000000-0000-4000-8099-000000000002
      description: An account gets administrator rights.
      severity: High
      methodology: Behavioural
      entities:
        - Cloud::Account
      data:
        availability: Complete
        requirements: CloudTrail management events
```

A `reuse` entry holds nothing else. Its name, severity and data come from the objective that defines the signal. You can mix both kinds of entry in any order, or have only `reuse` entries.

A rule that implements a shared signal covers every objective that includes it: see [Indirect coverage](./indirect-coverage.md).

## Move an objective to `objective::1.1`

Change `metadata.schema`. Nothing else changes, except that each signal's `uuid` must now be a UUID v4. `objective::1.0` is still supported.

## When `validate` refuses it

| Code | Why | What to do |
|------|-----|------------|
| `binding_requires_1_1` | The objective is still `objective::1.0` | Set `metadata.schema` to `objective::1.1` |
| `signal_entry_mixed` | The entry has `reuse` and other fields, or neither | Keep one kind |
| `invalid_uuid` | The value is not a UUID v4 | Copy the signal's `uuid` |
| `invalid_ref` | No signal has this UUID. It may be an objective's, a rule's or a threat's | Point at a signal |
| `self_signal` | The objective reuses its own signal | Remove the entry |
| `duplicate_signal` | The objective reuses the signal twice | Remove one |
| `signal_tlp` | The objective may be shared more widely than the signal | Raise this objective's `tlp` |
| `duplicate_id` | Two signals have the same `uuid` | Give the later one its own |

A change to one objective can break another: deleting a signal, or raising its objective's `tlp`, fails every objective that reuses it. A narrowed run such as `--file` reads the whole repository to resolve signals, but reports only on the objects you asked for. Run `opentide validate` with no filter before you merge.

## Related

- [Object model](./object-model.md)
- [Indirect coverage](./indirect-coverage.md)
- [Diagnostic codes](../../cli/diagnostics.md)
