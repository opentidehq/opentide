- **SPL: `error,fatal` and `"a","b"` no longer fail validation.** In a search, Splunk reads a comma
  between two words as a space. `user=a,b` stays an error, and now says why: Splunk reads no list
  there, but `user=a` and the word `b`. Write `user IN (a, b)`. Checked against Splunk 10.6.1.
  ([#5116](https://github.com/opentidehq/opentide/issues/5116))
