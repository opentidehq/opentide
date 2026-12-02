#### `opentide`
- **`Sharer`, `StateMigrator`, `Platform::sharer()` and `Platform::state_migrator()` are removed** ([opentide#2038](https://github.com/opentidehq/opentide/issues/2038)). They were deprecated in this release's development ([#1961](https://github.com/opentidehq/opentide/issues/1961)) and never released as such: no platform implemented either trait and no command called them, so `sharer()` and `state_migrator()` always returned `None`. `opentide::plugins::Platform` loses both methods, and `opentide_connectors::connector` both traits.
  - a plugin platform that overrides `sharer()` or `state_migrator()` no longer compiles: delete the override
  - nothing replaces them: `opentide share` speaks to MISP through `opentide_connectors::misp`
