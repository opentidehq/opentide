- **CQL's `kvParse()` fills a field whose name starts with `$`.** With a prefix such as `as="$p"`, the value
  was written under another name than later stages read, so the field came back empty.
  ([#5245](https://github.com/opentidehq/opentide/issues/5245))
