#### `opentide`
- **`models::TideObject` gains `FalcoV1_0` and is `#[non_exhaustive]`** ([#3493](https://github.com/opentidehq/opentide/issues/3493)). A `falco::1.0` object (an organisation's Falco macro or list) reads as `TideObject::FalcoV1_0`. A `match` on `TideObject` outside the crate needs a wildcard arm; object families and revisions are an open set from now on.
