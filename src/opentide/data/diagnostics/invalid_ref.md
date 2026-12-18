# invalid_ref

A reference names an object that does not exist.

Severity: error. Reported by `opentide validate` (schema check).

## Example

```yaml
detection_model: 00000000-0000-4000-8002-DEADBEEF0000   # no such objective
```

## How to fix

Point the field at an object that exists: `detection_model` takes an objective or signal UUID (`opentide info objectives`), `objective.threats` and `threat.chaining[].vector` take threat UUIDs (`opentide info threats`). When the value is close to the name of an object, `help` names that object's UUID. On an `objective::1.1`, `reuse` of a binding takes the UUID of a signal definition in the workspace, and a definition's `parent` takes one too: a UUID found nowhere, or first used by an objective, a rule, a threat or an earlier definition, is this code, at `objective.signals[i].reuse` or `.parent`. A UUID in a reference compares without regard to the case of its ASCII letters (RFC 0011): `detection_model: 00000000-0000-4000-8002-00000000ABCD` finds the objective written in lower case, and is this code only when no object has the UUID in any case. A reference field is also a vocabulary field, but a dangling value is reported once, under this code.
