#### `opentide-lsp`
- **A key in an object's name checks only the objects that read it** ([#4697](https://github.com/opentidehq/opentide/issues/4697)): the diagnostics after it no longer check every object of the workspace. The findings are those of a full run. A key in one file also no longer checks everything while two other files share a UUID.
- **Replies are written as JSON directly and requests are read in one pass** ([#4697](https://github.com/opentidehq/opentide/issues/4697)): completion, `workspace/symbol`, `workspace/diagnostic` and hover build no JSON tree on the way out. The bytes sent are the same.
#### `opentide-workspace`
- **API: `Invalidation::renamed` and `Renamed`** ([#4697](https://github.com/opentidehq/opentide/issues/4697)): when an edit changes names alone, `renamed` holds the files whose expected file name moved, and `Renamed::may_word` says whether a finding may hold an object's name. `Workspace::held` returns which of some paths the workspace holds.
#### `opentide-core`
- **API: `codes::marks_deprecated`** ([#4697](https://github.com/opentidehq/opentide/issues/4697)): whether a code reports something deprecated, from the table of codes.
