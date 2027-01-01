- **ES|QL: `AND` and `OR` beside a boolean field that holds a list give what Elasticsearch gives.**
  Of `b` = `[true, false]` and `n` = 1, `WHERE b OR n == 1` kept the row, and `NOT (b AND n == 2)`
  was `true`. Elasticsearch gives null for both, whatever the other side is, and so does `opentide`
  now. In a longer chain it reads two sides at a time from the left, so `b OR n == 1 OR s == "x"` is
  `true` where `s` is `"x"`. ([#5961](https://github.com/opentidehq/opentide/issues/5961))
