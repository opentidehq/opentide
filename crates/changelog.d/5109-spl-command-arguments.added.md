#### `opentide-spl`
- **`analyze` checks the arguments of commands** ([#5109](https://github.com/opentidehq/opentide/issues/5109)): the error `spl_command_arguments` is what Splunk 10.6.1 refuses in `stats` and its family, `chart`, `timechart`, `tstats`, `dedup`, `rename`, `sort`, `head`, `tail` and four others. `opentide_core::codes::SPL_COMMAND_ARGUMENTS` names it.
