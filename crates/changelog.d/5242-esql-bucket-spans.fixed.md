#### `opentide-lower`
- **ES|QL: `BUCKET` of a number gives what Elasticsearch gives.** `BUCKET(f, 0.1)` of `12.0` was
  `11.9`, and is `12.0`: the quotient is rounded to a double before its floor is taken, as
  Elasticsearch's `Bucket.java` does. A negative width (`BUCKET(n, -5)`) and a width of 0 (null) are
  lowered, where they were an engine call ([#5242](https://github.com/opentidehq/opentide/issues/5242)).
- **ES|QL: a span in a text may have a sign.** `TO_DATEPERIOD("-3 days")` and
  `TO_TIMEDURATION("+3 hours ")` are spans, as in Elasticsearch, where they were an engine call
  ([#5242](https://github.com/opentidehq/opentide/issues/5242)).
