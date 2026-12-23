#### `opentide-sigma`
- **A file of many broken documents is reported in linear time** ([#4491](https://github.com/opentidehq/opentide/issues/4491)). Placing each document's `sigma_parse_error` walked the file's tree from its start, so the time grew with the square of the number of broken documents. It now goes straight to the token. No finding changes.
