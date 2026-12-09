#### `opentide-highlight`
- **The Tide grammar colours the Elastic `type` and `language` values as enumeration members** ([opentide#1809](https://github.com/opentidehq/opentide/issues/1809)). The values of an Elastic block (`esql`, `eql`, `kuery`, `lucene`, the event types) match the server's semantic tokens; a `language:` that is none of the field's values stays a plain string.
