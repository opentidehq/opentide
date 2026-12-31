#### `opentide-lower`
- **ES|QL: `KEEP` and `DROP` with a star in backquotes** ([#5242](https://github.com/opentidehq/opentide/issues/5242)). In ``KEEP id, `a*`*`` the first star is a character, so Elasticsearch 9.5.6 keeps `a*` and not `ab`. The module's pattern took both; where the columns of the index are not known, the command is now asked of the engine.
