#### `opentide-datadog`
- **A field with no value before `CIDR(…)` is an error** ([#4821](https://github.com/opentidehq/opentide/issues/4821)). `@a: CIDR(@ip, 10.0.0.0/8)` was read as the value `CIDR` and a group. As before `@a: @b:c`, the message is that a value is expected after `:`.
