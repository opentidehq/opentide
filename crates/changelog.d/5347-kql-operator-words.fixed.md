#### `opentide-kql`
- **`has_ipv4`, `has_ipv4_prefix`, `has_any_ipv4` and `has_any_ipv4_prefix` are functions only**, as in Kusto: `where s has_ipv4 "10.0.0.1"` was accepted and failed to deploy. Write `has_ipv4(s, "10.0.0.1")` ([#5347](https://github.com/opentidehq/opentide/issues/5347)).
- **`like`, `notlike`, `likecs` and `notlikecs` are read**, as Kusto reads them: old names of `contains` and its relatives, without wildcards. `kql_deprecated_operator` warns and names the current one ([#5347](https://github.com/opentidehq/opentide/issues/5347)).
