# signal_tlp

An `objective::1.1` binds a signal whose owning objective has a more restrictive `metadata.tlp` than its own. A binding may not widen the signal's distribution.

Severity: error. Reported by `opentide validate` (schema check), at `objective.signals[i].reuse`. The context holds `owner` (the owning objective's UUID), `tlp` and `owner_tlp`.

TLP is ranked `clear` < `green` < `amber` < `amber+strict` < `red`. The check reads the two objectives' `metadata.tlp`, not `sharing.toml`. When either value is not a `tlp` vocabulary value, the vocabulary error is the one reported.

## Example

```yaml
metadata:
  schema: objective::1.1
  tlp: clear                                         # the owner is green
objective:
  signals:
    - reuse: 00000000-0000-4000-8099-00000000020a   # signal_tlp
```

## How to fix

Raise the consumer's `metadata.tlp` to the owner's or above, lower the owner's if it may be shared as widely, or define the signal on this objective instead of reusing it. Note that raising an owner's TLP can make an objective that binds its signals invalid without touching that objective: a full `opentide validate` reports it on the consumer.
