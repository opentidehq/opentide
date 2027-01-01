- **CQL: `head()` and `tail()` read an assigned `@timestamp` after a query dropped the field.** The call was left to
  the vendor. After a stage that changes the rows, each event now goes by `@timestamp`, or by `@ingesttimestamp`
  where it has none.
  ([#5245](https://github.com/opentidehq/opentide/issues/5245))
