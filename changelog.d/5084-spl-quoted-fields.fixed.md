- **SPL: a field in double quotes, and extra commas in a list.** `opentide validate` no longer reports a
  syntax error for `sort "Display Name"`, for a quoted field in `join`, `makemv`, `regex` and
  `fieldformat`, or for a comma too many between fields (`dedup a, b,`, `sort a,, b`,
  `stats count by , a`). Checked against Splunk 10.6.1.
  ([#5084](https://github.com/opentidehq/opentide/issues/5084))
