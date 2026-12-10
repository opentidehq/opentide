- **`opentide validate` reports KQL names written in the wrong case, which Kusto rejects** ([#3405](https://github.com/opentidehq/opentide/issues/3405)). KQL is case-sensitive, but the engine looked up operators, functions, aggregations and plugins ignoring case. So `| WHERE`, `ToLower(…)`, `summarize TAKE_ANY(…)`, `DateTime(2024-01-01)` and `evaluate BAG_UNPACK(…)` passed with no finding, and Kusto fails the query. Each is now an error that names the correct spelling:
  - `kql_unknown_operator` for an operator. A hyphenated one (`Project-Away`) is fixed as a whole word.
  - `kql_unknown_function` for a function, an aggregation, a typed literal or a plugin.
  - `kql_table_misspelt` for a table or ASIM parser in another case (`securityevent`, `_im_networksession`), including a name that starts with a lowercase letter. Before, such a name was skipped as a possible workspace function.

  A name that the query binds with `let`, or that the workspace declares exactly in `visibility.toml`, is still not reported.
