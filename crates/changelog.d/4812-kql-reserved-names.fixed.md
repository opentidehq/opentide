#### `opentide-kql`
- **A reserved word used as a bare name is an error in every position.** Only a column read in an expression was checked. An assignment (`extend project = 1`), a `let`, a table, a member (`a.where`), a declared column and the names operators take are too, each with the words Kusto refuses there. The error (`kql_parse_error`) says to bracket the word ([#4812](https://github.com/opentidehq/opentide/issues/4812)).
- **`sort` and `order` need their `by`**, as in Kusto ([#4812](https://github.com/opentidehq/opentide/issues/4812)).
- **Four words are names where Kusto reads them:** `kind` in `mv-expand kind`, `toscalar` in an assignment, and the tables `range` and `let` ([#4812](https://github.com/opentidehq/opentide/issues/4812)).
- **`compile_kql_query` refuses a `let` named by any reserved word.** `string` or `first` was written as it came, and the query failed ([#4812](https://github.com/opentidehq/opentide/issues/4812)).
