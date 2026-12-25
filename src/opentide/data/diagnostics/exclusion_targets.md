# exclusion_targets

An entry of `.opentide/configurations/exclusions.toml` names no rule: its `conditions` has neither `rules` nor `flags`. An exclusion for every rule of a platform would name a field many of their queries do not have.

Severity: error. Reported by `opentide validate` (checks `configuration` and `schema`). A deploy fails every rule while the file has an error.

## Example

```toml
[[exclusions]]
name = "qualys-scanner"
reason = "The vulnerability scanner"
owner = "soc"
expires = 2027-03-31

[exclusions.conditions]
tenants = ["lab"]

[[exclusions.match.sentinel]]
field = "SourceIP"
cidr = "10.20.0.0/24"
```

## How to fix

Name the rules (`rules`, their UUIDs) or a flag they carry (`flags`):

```toml
[exclusions.conditions]
flags = ["network-scan"]
```
