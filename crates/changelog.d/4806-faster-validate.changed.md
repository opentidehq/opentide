#### `opentide-analysis`
- **`validate`'s queries check reads the tree the workspace loaded** ([#4806](https://github.com/opentidehq/opentide/issues/4806)), instead of parsing each object's text again. The findings are the same.
#### `opentide-workspace`
- **The vocabulary check reads each schema once per process** ([#4806](https://github.com/opentidehq/opentide/issues/4806)), into a table of the fields it checks, instead of once per object.
