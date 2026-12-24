# datadog_cidr_as_value

A detection rule's query writes a CIDR block as a value (`@ip:10.0.0.0/8`), which is compared as text and never matches an address: use `CIDR(@ip, 10.0.0.0/8)`.

Severity: warning. Reported by the analysis engine on a `datadog` block's queries (profile `rule`), in `opentide validate` and the editor; a `.datadog` file or a `system: datadog` hunt (profile `search`, Logs Search) does not report it.

A value is compared as text: `@network.client.ip:192.168.0.0/16` matches only the text `192.168.0.0/16`, never an address in that block (probe `cidr_as_value`, #1918). The `CIDR()` function tests the block: `CIDR(@network.client.ip, 192.168.0.0/16)` matches `192.168.1.10` (probe `cidr_function`).

## Example

```datadog
@network.client.ip:192.168.0.0/16
```

## How to fix

Use `CIDR()`: `CIDR(@network.client.ip, 192.168.0.0/16)`. It takes several blocks: `CIDR(@network.client.ip, 10.0.0.0/8, 192.168.0.0/16)`.
