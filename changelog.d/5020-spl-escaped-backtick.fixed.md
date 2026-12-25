- **SPL searches with an escaped backtick no longer fail.** `opentide validate` reads `` \` `` in a
  search or in a macro's arguments as text, as Splunk does. An escaped quote or backtick also no longer
  hides the commands after it from the lints. Checked against Splunk 10.6.1.
  ([#5020](https://github.com/opentidehq/opentide/issues/5020))
