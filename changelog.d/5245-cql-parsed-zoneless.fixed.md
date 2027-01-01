- **CQL: `parseTimestamp()` of a pattern without a `timezone` asks the vendor only where an event has `@timezone`.** Every
  other event has no time there, as LogScale does not parse a text without a zone. It asked for every event before.
  ([#5245](https://github.com/opentidehq/opentide/issues/5245))
