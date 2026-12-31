#### `opentide-lucene`
- **A large repeat of the empty string in a regular expression no longer stalls the check** ([#5467](https://github.com/opentidehq/opentide/issues/5467)). `(((()){0}){28332})` took over two seconds; it takes milliseconds, with the same findings.
- **A regular expression that repeats complements is checked in under half the time** ([#5467](https://github.com/opentidehq/opentide/issues/5467)), with the same findings.
