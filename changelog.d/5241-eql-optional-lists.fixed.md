- **EQL:** an optional field in a list that no index has is read as `null`, as Elasticsearch reads it:
  `not 5 in (?gone)` no longer finds every event.
