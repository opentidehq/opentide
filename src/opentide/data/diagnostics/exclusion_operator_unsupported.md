# exclusion_operator_unsupported

An exclusion has an operator, a value or a `raw` that its platform cannot compile, or cannot compare without case.

Severity: error. Reported by `opentide validate` (check `schema`), and by a deploy for the rule on that tenant.

opentide never compiles a filter that excludes more or less than the entry says.

| Platform | Refused |
|---|---|
| Splunk | an IPv6 `cidr`; a value with `*` or a backtick, which `search` cannot escape |
| Graylog | `cidr`; the analysed fields `message` and `full_message`; a value whose regular expression is longer than 1,000 characters |
| Carbon Black Cloud | every string comparison (`is` with text, `contains`, `starts_with`, `ends_with`); `cidr` on a field that is no netconn address field (`netconn_ipv4`, `netconn_ipv6` and their `local`, `remote` and `proxy` forms), or of the other IP version |
| SentinelOne | an IPv6 `cidr`, and `cidr` on a number, boolean or time field; a string compared with a number or a boolean field (write `is: 443`, without quotes) |
| CrowdStrike | `cidr` beside another condition: CQL joins no function to a filter, so a network is the one condition of its entry |
| Datadog | a string that has a letter: attributes compare case-sensitively |
| Elastic | `raw` on a rule that is not `esql`; on such a rule, a field ECS types as `text`; on an `esql` rule, `cidr` on an ECS field that is no `ip`, a number or boolean `is` on a field of another type, and a string its ECS type cannot hold |
| Exabeam | an IPv6 `cidr`, and `cidr` on a field that holds no IP address; a number or a boolean without quotes on a text field, which `:` matches as one word of the value (write `is: "4625"`); a string on a number, boolean or time field |
| HarfangLab | `raw`; a boolean in a list of values |
| Google SecOps | `is: 0` and `is: false`, which a missing field equals |
| Sysdig | `raw`; `cidr` on a field that is no network field (write `fd.snet`, not `fd.sip`); a number the field cannot hold, or an unquoted `1.10` on a text; on `evt.type`, all but `is` with the name of an event; on a `windows` rule, and on a tuning of a rule whose event source is not known (run `opentide sync sysdig`), a text with a letter except through `contains` |

## Example

```yaml
exclusions:
  - name: scanner
    reason: The vulnerability scanner signs in from these hosts
    owner: soc-platform
    match:
      - field: CommandLine
        contains: "scan*"
```

## How to fix

Use an operator and a value the platform compares (its spec's "Exclusions" section), or write a `raw` filter in the rule.
