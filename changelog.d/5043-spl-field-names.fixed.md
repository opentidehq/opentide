- **SPL field names may hold any character.** `opentide validate` no longer reports a syntax error for
  letters outside ASCII (`| fields größe`), a backslash, `%`, `#` and other characters in the field names
  of `fields`, `table`, `stats`, `rename`, `sort`, `lookup` and the like. Checked against Splunk 10.6.1.
  ([#5043](https://github.com/opentidehq/opentide/issues/5043))
