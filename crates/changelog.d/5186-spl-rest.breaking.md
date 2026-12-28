#### `opentide-spl`
- **The AST of `join`, the lookups and catalog commands changes** ([#5186](https://github.com/opentidehq/opentide/issues/5186)).
  - `ArgumentList`: `identifiers`, `strs`, `numbers`, `function_calls`, `macro_calls` and `subsearches` give way to `exprs`, `assignments` and `search_expressions`.
  - `JoinCommand`: `field_names` and `join_dataset` replace `identifiers` and `strs`.
  - `LookupField::field` is a `LookupName`; `LookupAlias` has `lookup_name` and `macro_call`.
  - `OutputlookupCommand` and `InputlookupCommand` list their names with `lookup_words`.
