# spl_command_arguments

An argument of a command that Splunk refuses, such as a field listed twice.

Reported by the analysis engine in an SPL query (`splunk`), at the argument. It is an error, a query the platform would reject: `opentide validate` (its `queries` check) and `opentide validate query` fail on it, and an editor running `opentide lsp start` shows it. Splunk checks these arguments before a search runs, and refuses the whole search.

These commands are checked:

- `stats`, `eventstats`, `streamstats`, `chart`, `timechart`, `tstats`, `geostats` and the summary-index forms (`sistats` and others): an aggregate that does not exist or has no field, two results with one name, a result named as a field of `by`, a field given twice in `by`, an `eval(...)` with no name after `as`, wildcards that do not match between a field and its new name, and an option the command does not take.
- `dedup`, `rename` and `sort`: a field twice, wildcards that do not match, two numbers of results, an option value that is no boolean.
- `head` and `tail`: a number of results below 1, a condition split by a space outside parentheses.
- `accum`, `delta`, `autoregress` and `reverse`: more arguments than they take.
- `rex`: a pattern with no named group, and with `mode=sed` an expression that is not `s/from/to/` or `y/abc/xyz/`.

Nothing is reported about an argument that comes from a macro or a `$token$`.

### Example

```spl
index=main | stats count(eval(action="failure")) by user
```

### How to fix

The message says what Splunk refuses and, where there is one way to write it, how. Here the aggregate needs a name: `stats count(eval(action="failure")) as failures by user`. Remove a field or an option given twice, and give each result a name of its own (`stats count as events, dc(host) as hosts by user`).
