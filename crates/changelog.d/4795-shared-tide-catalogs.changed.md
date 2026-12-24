#### `opentide-highlight`
- **API: `installed_tide_fields`** ([#4795](https://github.com/opentidehq/opentide/issues/4795)): keeps the installed Tide catalog built while the returned `TideFieldsHold` lives, for a host that installs several in turn.
#### `opentide-lsp`
- **Folders with the same configuration usually share one field catalog** ([#4795](https://github.com/opentidehq/opentide/issues/4795)): it is generated once for those that ask one after another.
