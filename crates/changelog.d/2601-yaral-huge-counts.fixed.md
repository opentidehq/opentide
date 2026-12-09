#### `opentide-yaral`
- **A count too large for `u64` saturates** ([#2601](https://github.com/opentidehq/opentide/issues/2601)). A window's unit count (`by 99999999999999999999 day`) failed to parse and fell back to 1, so the window passed `yaral_match_window`; a `#e` bound (`#e >= 99999999999999999999`) fell back to 0 and was classed unbounded. Both now read as `u64::MAX`.
