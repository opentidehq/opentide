#### `opentide-kql`
- **KQL: a function takes a piped table whose source stands in parentheses** ([#5450](https://github.com/opentidehq/opentide/issues/5450)). `f(((T) | take 1))` was reported as a parse error, where `f((T | take 1))` was read.
