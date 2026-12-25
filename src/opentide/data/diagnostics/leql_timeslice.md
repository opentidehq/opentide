# leql_timeslice

A LEQL `timeslice` is neither 1 to 200 intervals nor a positive number of `s`, `m`, `h` or `d`.

Severity: error. Reported by the `opentide-leql` engine on a LEQL query, in every profile. `opentide validate` reports it on a `rapid7` block's `query`; `validate query` and the editors read LEQL once the Rapid7 wiring lands (#5159).

`timeslice` takes a number of intervals from 1 to 200, or the length of each: a positive whole number of `s`, `m`, `h` or `d`, in lower case.

## Example

```leql
where(a = 1) calculate(count) timeslice(201)
where(a = 1) calculate(count) timeslice(1w)
```

## How to fix

Write `timeslice(60)` or `timeslice(7d)`.
