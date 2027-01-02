- **CQL: `array:filter()` asks LogScale about a long array of an event.** Of an array with more than 16
  elements only the first 16 were filtered, and the rest were dropped without a word. `opentide explain`
  now says that LogScale has to be asked for the result.
  ([#5245](https://github.com/opentidehq/opentide/issues/5245))
