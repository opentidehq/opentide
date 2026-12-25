# leql_bad_regex

A LEQL regular expression is one RE2 refuses, or has a flag other than `i`.

Severity: error. Reported by the `opentide-leql` engine on a LEQL query, in every profile. No opentide command reports it yet: the command line and the editors read LEQL once the Rapid7 wiring lands (#5159).

LEQL's regular expressions are RE2's, between slashes, with the one flag `i`. RE2 has no lookaround and no backreference.

## Example

```leql
where(user = /(?=a)/)
where(user = /admin/g)
```

## How to fix

Rewrite the pattern without what RE2 refuses, and keep only `/i`.
