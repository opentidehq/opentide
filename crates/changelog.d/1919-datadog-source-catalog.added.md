#### `opentide-datadog`
- **Datadog completion knows the integration pipelines** ([opentide#1919](https://github.com/opentidehq/opentide/issues/1919)). A new catalog of the 204 pipelines of DataDog/integrations-core (their `source:` values and the attribute paths they set) completes the value after `source:`, also inside `source:(a OR b)`, and, after `@`, the attributes of the sources the query names.
  - A second catalog holds the template and conditional variables of Datadog's notification messages (`{{severity}}`, `{{#is_match}}`, `{{eval}}`); nothing reads it yet.
