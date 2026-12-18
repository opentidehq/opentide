# splunk_macro_cycle

Search macros call each other in a cycle.

Severity: error. Reported by `opentide validate` (its `configuration` check) at the first entry of the cycle, when the enabled entries on a tenant call each other in a cycle (a call in a definition resolves in the entry's own app). Also reported by the analysis engine at a rule's outermost call when expanding it reaches a macro that is already being expanded: Splunk refuses such a search.

## Example

```text
splunk_macro_cycle: the macros on tenant 'prod' call each other in a cycle: `a` → `b` → `a`
```

## How to fix

Break the cycle: inline what one of the macros needs instead of calling the other.
