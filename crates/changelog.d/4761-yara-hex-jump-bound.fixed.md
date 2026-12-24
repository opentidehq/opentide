#### `opentide-yara`
- **A hex string split by a jump above 200 gets the slow-pattern warning** ([#4761](https://github.com/opentidehq/opentide/issues/4761)): `yara_slow_pattern` now follows the jump's upper bound, as libyara does, so `{ 41 42 43 44 [300] 00 00 }` and `[150-300]` warn.
