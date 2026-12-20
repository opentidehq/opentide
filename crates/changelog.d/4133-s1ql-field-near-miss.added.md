#### `opentide-s1ql`
- **`s1ql_field_near_miss`** (a hint, `suggests Replacement`) for a field that is not catalogued and is one edit (two from 16 characters) from a catalogued one under the same first segment when the name's first segment is catalogued ([#4133](https://github.com/opentidehq/opentide/issues/4133), specs/languages/s1ql-1.0.md 1.1). It is not reported for a field with an accessor, an escape or a hyphen join, nor for a one-segment name outside the left side of a comparison and the arguments of `any()` and `all()`. `Finding` gains a `suggestion` field. The fields catalogue gains the OS-source process role (`osSrc.process.*`) and `src.process.netConnCount`, 123 fields.
#### `opentide-core`
- **API: `codes::S1QL_FIELD_NEAR_MISS`**, the 25th `s1ql_*` code.
