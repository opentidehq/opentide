# kuery_mixed_operators

`and` and `or` are mixed without parentheses in the string of `KQL()`, and Elasticsearch groups them otherwise than Kibana.

Elasticsearch reads the string of `KQL("…")` with a grammar of its own. There `and` and `or` bind equally and group to the right, so `a:1 and b:2 or c:3` is `a:1 and (b:2 or c:3)`. Kibana's search bar and a `language: kuery` rule read the same text as `(a:1 and b:2) or c:3`. In a list of values they group to the left: `a:(1 or 2 and 3)` is `a:((1 or 2) and 3)`. Only a query the two read differently is reported.

Reported by the analysis engine in an ES|QL query, at the operator: as a warning, by `opentide lint` (its `queries` check). An editor running `opentide lsp start` shows it too.

## Example

```esql
FROM logs-* METADATA _id
| WHERE KQL("host.name:a and user.name:b or user.name:c")
```

## How to fix

Add parentheses around the clauses that belong together: `KQL("host.name:a and (user.name:b or user.name:c)")` or `KQL("(host.name:a and user.name:b) or user.name:c")`. Then run `opentide lint --check queries` again.
