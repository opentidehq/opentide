# drift_policy_invalid

The drift policy, `.opentide/configurations/drift.toml`, does not read, or is ambiguous.

Severity: error. Reported by `opentide validate` (its `configuration` check), by `opentide validate --watch` and in an editor running `opentide lsp start`, at the line and column of the fault in the file it is in (a layer's `drift.toml`); and by `opentide drift` and `opentide drift fix`, which stop with exit 2 before they read a tenant (`drift.policy::1.0`). A workspace without the file has the default policy (`default = "report"`, no rules) and is never reported. The causes:

- the file cannot be read (its permissions, bytes that are not UTF-8), or is TOML that does not parse: this is `drift_policy_invalid` for this file, not the `config_parse` of the others;
- an unknown key, at the top level or in a `[[policy]]` table: the keys are `default`, `inflight_max_age` and `policy`, and `kind`, `platform`, `tenant`, `fields` and `direction`;
- a `default` or `direction` that is not `report`, `tenant` or `repository`;
- an `inflight_max_age` that is not a whole number of days, at least 1;
- a `[[policy]]` table without `kind` or `direction`, or with a `kind` that is not an object kind (`rule`, `sysdig_falco_definition`, `sysdig_policy_membership`, `sysdig_policy_name`, `splunk_search_macro`);
- a `platform` that is not a platform identifier (lower case, as `--platform` takes it, a plugin platform included), or a Sysdig kind on a platform other than `sysdig` (`splunk_search_macro` on one other than `splunk`);
- an empty `platform`, `tenant` or `kind`, an empty `fields`, or a `fields` entry that is empty (it would cover every path) or is not a path pattern (`queries[].query`, `action.*`);
- a kind that supports one direction given the other: `sysdig_policy_name` is `repository` only, since opentide never renames a policy;
- two rules that overlap: the same kind and the same specificity (`fields`, then `tenant`, then `platform`, then `kind` alone), and each of `platform` and `tenant` unset in either rule or equal in both, and, for rules with `fields`, a pattern of one and a pattern of the other that both cover some path (`items[]` and `items[0]`, `a.*` and `a.b`, `queries` and `queries[0].query`). The direction would depend on the order of the file, so the file is refused before anything is compared.

## Example

```text
drift_policy_invalid: drift.toml: policy 1 and policy 2 overlap: both can match one difference of kind `rule` at the same specificity, so the direction is ambiguous
```

## How to fix

Read the message: it names the rule (`policy 1` is the first `[[policy]]` table of the file) and the key at fault, and the diagnostic points at it. For an overlap, narrow one of the two rules (`platform`, `tenant` or `fields`) so that they no longer match one difference, or delete one. Rules of different specificity may overlap: the most specific one wins, so a `fields` rule can carve an exception out of a `platform` rule, and a `platform` rule out of a `kind` rule.
