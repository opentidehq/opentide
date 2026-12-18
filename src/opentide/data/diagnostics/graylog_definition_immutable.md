# graylog_definition_immutable

Graylog refuses to change or delete an event definition outside the default scope.

Severity: error. Reported by `opentide deploy` on a `graylog` block (graylog-1.0). The definition's `_scope` is not `DEFAULT` (a content pack or Illuminate installed it). Deploy reads the scope before an update and stops there, sending nothing; Graylog's own answer to a change ("Immutable entity cannot be modified", 7.x's HTTP 500 "Entity scope cannot be modified.") and to a delete ("Non-deletable entity cannot be deleted") is this error too. Deploy always sends `_scope: DEFAULT` and never changes a scope.

## Example

```text
graylog_definition_immutable: Immutable entity cannot be modified; deploy never changes a definition's scope
```

## How to fix

Point the rule's binding in `.opentide/states/deployment/<uuid>.json` at a definition opentide created, or remove it so deploy creates one.
