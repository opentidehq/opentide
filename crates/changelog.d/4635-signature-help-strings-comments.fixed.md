#### `opentide-kql`, `opentide-eql`, `opentide-yara`
- **Signature help reads no string and no comment** ([#4635](https://github.com/opentidehq/opentide/issues/4635)). A comma or a parenthesis in a string, a comment or a YARA regular expression no longer moves the highlighted argument or picks another function. In KQL, an operator's help is the current step's: a `|` in a string starts no step.
