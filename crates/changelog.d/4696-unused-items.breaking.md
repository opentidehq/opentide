#### `opentide-analysis`
- **Entry points nothing used are gone** ([#4696](https://github.com/opentidehq/opentide/pull/4696)). The facade (`opentide`) never exported them.
  - `analyze_tide_parsed` and `tide::analyze_parsed`: call `analyze` or `tide::analyze` with the text
  - `elastic_tenants`, which took a `WorkspaceHost`: give the text of `WorkspaceHost::elastic_configuration` to `tide::elastic_tenants`
#### `opentide-compile`
- **`validate::failures` is private, and the docs `Catalog` loses `names_objective` and `rule_techniques_folded`** ([#4696](https://github.com/opentidehq/opentide/pull/4696)). `validate::Compilers` gives the failures of a workspace's rules.
#### `opentide-kql`
- **`inspect::pipeline_parts` is gone** ([#4696](https://github.com/opentidehq/opentide/pull/4696)). opentide never called it.
