**CQL `head()` and `tail()` after `split()`, `select()` or an assigned `@timestamp` order each event by `@timestamp`, or by `@ingesttimestamp` where it has none.**
Where a query had dropped `@timestamp` and then set it, the call was left to the vendor; it is now evaluated.
