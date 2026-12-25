# leql_keyword_in_rule

A Rapid7 detection rule's query or exception searches by keyword: a word, a string or a regular expression with no key.

Severity: error. Reported by the `opentide-leql` engine on a LEQL query, in profiles `rule` and `exception`. No opentide command reports it yet: the command line and the editors read LEQL once the Rapid7 wiring lands (#5159).

A detection rule tests keys. A word, a string or a regular expression on its own searches the whole entry, which a rule cannot do.

## Example

```leql
from(event_type = asset_auth) where("mimikatz")
```

## How to fix

Name the key to test: `where(process.cmd_line ICONTAINS "mimikatz")`.
