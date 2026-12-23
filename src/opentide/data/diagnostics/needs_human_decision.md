# needs_human_decision

`migrate` cannot finish a rewrite without a decision of yours: `migrate vocab-scope` left values that only a person can place, or an old exclusion entry needs an owner or an end.

Exit 2, as `failure.code`. The document lists the values, or the options in `missing_options`.

## Example

```text
opentide migrate vocab-scope
opentide migrate
```

## How to fix

For `vocab-scope`, edit each listed value by hand, then run the migration again. For exclusions, run `opentide migrate` with `--exclusions-owner <team>` and, where a tenant's entry has no `expires`, `--exclusions-expire-in <n>d`; nothing is written until both are there.
