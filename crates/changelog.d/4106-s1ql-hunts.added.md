#### `opentide-s1ql`
- **The profile `search`: a hunt, which is a PowerQuery pipeline** ([#4106](https://github.com/opentidehq/opentide/issues/4106)). `Engine` reads a setting's `Profile::Search` as one, in the analysis, hover, completion and signature help; `File` and `Rule` stay a rule body, whose trees and findings are unchanged. `Context::SEARCH` is the same for `analyze_with`, and `parses_search` for `parses`. `functions.toml` gains a `kind` for each function, and `commands.toml` is new.
#### `opentide-analysis`
- **A hunt with `system: sentinel_one` is S1QL** ([#4106](https://github.com/opentidehq/opentide/issues/4106)). `hunt_query_language` answers `LanguageId::S1ql` for it, and the editor's hooks read every hunt under the profile `search`.
#### `opentide-core`
- **API: 12 codes for a hunt's pipeline** ([#4106](https://github.com/opentidehq/opentide/issues/4106)), from `codes::S1QL_UNKNOWN_COMMAND` to `codes::S1QL_SUBQUERY_POSITION`.
