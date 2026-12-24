#### `opentide-kql`
- **`not` without parentheses is an error.** `where not Account == "x"` passed, and Kusto refuses it: `not` is a function there. The error (`kql_parse_error`) says to write `not(...)`. A column named `not` is read as one, and `not(a) == b` compares the result of `not(a)` ([#4788](https://github.com/opentidehq/opentide/issues/4788)).
- **A keyword called as a function is an error.** `where(a)` and `sort by asc (a)` passed, and Kusto refuses them ([#4788](https://github.com/opentidehq/opentide/issues/4788)).
#### `opentide-kuery`
- **A field named `not` is accepted.** `not:a` and `not<5` were errors. Kibana reads `not` as the operator only when white space follows it ([#4789](https://github.com/opentidehq/opentide/issues/4789)).
#### `opentide-lucene`
- **An empty group is an error.** `a AND ( )` passed, and Elasticsearch fails the query ([#4790](https://github.com/opentidehq/opentide/issues/4790)).
- **`~` after a regular expression is a warning.** `/r/~2` was a syntax error. Lucene reads it and ignores the `~2`, which the warning (`lucene_fuzzy`) says ([#4790](https://github.com/opentidehq/opentide/issues/4790)).
#### `opentide-esql`
- **A no-break space is an error.** It passed as white space, and Elasticsearch refuses it. The error names the character. In an index name it is a warning, since Elasticsearch looks for an index with that character in its name ([#4808](https://github.com/opentidehq/opentide/issues/4808)).
#### `opentide-eql`
- **A form feed or vertical tab is an error**, as in Elasticsearch ([#4808](https://github.com/opentidehq/opentide/issues/4808)).
