#### `opentide-yaral`
- **YARA-L searches take `left join` and `right join`** ([#5218](https://github.com/opentidehq/opentide/issues/5218)). `left join $e1.principal.hostname = %hosts.name` was reported as two unknown UDM fields. A detection rule has no such keyword, and says how to write the join instead.
- **A condition may count a data table** ([#5220](https://github.com/opentidehq/opentide/issues/5220)). `$e and #hosts >= 0` was refused as `yaral_undefined_variable`, though `events` reads `%hosts.name`.
- **Arithmetic after `nocase` or `in %list` is an error** ([#5219](https://github.com/opentidehq/opentide/issues/5219)). `$e.principal.hostname = "x" nocase + 1` had no finding.
- **A join outside the events is an error** ([#5218](https://github.com/opentidehq/opentide/issues/5218)). Nothing read a `cross join` in `outcome` or `condition`, and `yaral_parse_error` now says where it belongs.
