#### Across crates
- **Cassette redaction masks secrets that overlap one another whole** ([#2632](https://github.com/opentidehq/opentide/issues/2632)). With the secrets `12345678AB` and `ABCDEFGH`, `12345678ABCDEFGH` was recorded as `REDACTEDCDEFGH`, the tail of the second in clear; it is now `REDACTED`. The crate depends on `opentide-core` for the masking kernel.
