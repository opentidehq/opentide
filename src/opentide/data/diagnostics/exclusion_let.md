# exclusion_let

A `let` of an exclusion cannot be written into the query.

Severity: error. Reported by `opentide validate` (check `schema`).

A binding is refused when:

- its name is not a KQL identifier;
- its value is not a string, number or boolean;
- two entries that can apply to the same tenant bind the name to different values;
- the query already declares the name.

## Example

```yaml
exclusions:
  - name: scanner
    reason: The vulnerability scanner signs in from these hosts
    owner: soc-platform
    let: {Limit: [1, 2]}
    raw: "| where Count > Limit"
```

## How to fix

Give each binding one name and one scalar value.
