#### `opentide-datadog`
- **Datadog messages with many raw tags check in linear time.** ([#2711](https://github.com/opentidehq/opentide/issues/2711)) Each `{{{{raw}}}}` tag searched the rest of the message for its close, so `n` of them with no close cost `n` reads of the message; a search that finds none is now not repeated.
