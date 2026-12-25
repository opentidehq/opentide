- **SPL: a backslash before `)`, `]`, `|` or another punctuation character is read as Splunk reads it.**
  Splunk takes the character into the word, so `(path=C:\dir\)` is never closed and
  `path=C:\dir\| stats count` has no `stats`. `opentide validate` now reports the first and no longer
  sees a command in the second; write the last backslash of a path twice (`C:\dir\\`).
  Valid searches such as `x\|y` and `a\=b` no longer fail. Checked against Splunk 10.6.1.
  ([#5099](https://github.com/opentidehq/opentide/issues/5099))
