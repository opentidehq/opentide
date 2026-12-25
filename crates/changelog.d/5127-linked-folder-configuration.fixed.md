#### `opentide-workspace`
- **What a linked folder does not hold is missing, not broken** ([#5127](https://github.com/opentidehq/opentide/issues/5127)): `FileSystem::kind_if_present` and `read_if_present` returned an error for a path whose nearest existing folder was a symbolic link, so the configuration of a workspace opened through one did not load.
