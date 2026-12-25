- **SPL macros, comments and strings are read as Splunk reads them.** `opentide validate` no longer
  refuses a macro used as an assignment (`` | eval `set_risk` ``), spaces inside a macro's backticks,
  a string with a backslash at the end of a line, or a comment that touches a macro or another
  comment. It now reports a no-break space, or other white space outside ASCII, used between the
  words of a query: Splunk refuses it or reads it as part of a name. Checked against Splunk 10.6.1.
  ([#5018](https://github.com/opentidehq/opentide/issues/5018))
