#### `opentide-eql`
- **A block comment ends where Elasticsearch ends it, however many `/*` it holds** ([#5466](https://github.com/opentidehq/opentide/issues/5466)). Past a limit, a comment with nested openers ended at its first `*/`, so text added further down could change how the lines above it were read.
#### `opentide-esql`
- **A block comment ends where Elasticsearch ends it, however many `/*` it holds** ([#5466](https://github.com/opentidehq/opentide/issues/5466)). Past a limit, a comment with nested openers ended at its first `*/` and the rest of the comment was read as the query.
