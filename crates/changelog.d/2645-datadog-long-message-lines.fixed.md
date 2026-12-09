#### `opentide-datadog`
- **`template::tokens` searches for a line's end once per line, not once per tag** ([#2645](https://github.com/opentidehq/opentide/issues/2645)). A long line of tags cost the square of its length.
