- **CQL's `split()` keeps each event's `@id` when an earlier stage changed the rows.** Split of a list built
  after another `split()` lost the `@id` of each piece unless the query named it. So did `split()` of
  a list as the first stages, which could lose `@ingesttimestamp` too.
  ([#5245](https://github.com/opentidehq/opentide/issues/5245))
