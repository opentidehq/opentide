- **CQL: `kvParse(excludeEmpty=true)` takes a repeated key from a pair that has a value.** An empty pair of the same key,
  such as `a=1 a=""`, left the field without a value.
  ([#5245](https://github.com/opentidehq/opentide/issues/5245))
