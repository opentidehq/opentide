#### `opentide-datadog`
- **An attribute with an escaped space is read in `CIDR(…)`** ([#5019](https://github.com/opentidehq/opentide/issues/5019)). `CIDR(@net\ ip, 10.0.0.0/8)` was a syntax error.
