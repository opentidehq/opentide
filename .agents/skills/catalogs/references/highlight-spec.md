# HighlightSpec

`highlights/spec.toml` is the frozen map from a capture name to TextMate, Monaco, and Helix scopes. `HighlightSpec::load` parses it once and rejects a legend entry that has no `[captures.<name>]` table.

## Versions

`[meta].version` is `0.3.4` (every generated grammar carries it, so a grammar change bumps the patch too) (0.3.0 added the embedded query regions in the Tide grammar, #171; 0.3.3 the Elastic ones, #1809; 0.3.4 the YAML scopes, #1809). Policy:

- Renaming or removing a capture is a **major** break. Editors and the highlight zip key off the name. Do not rename.
- Changing a capture's `tm` scope is a change consumers keyed on scopes see, so it bumps the version and needs a Breaking note in the changelog.
- Adding a capture is a **minor**. Bump the patch or minor in `[meta].version` when you add one (`markdown.*` and `macro` were the 0.2.0 additions). Appending to `legend` is the compatible direction. Inserting in the middle changes semantic-token type indexes, which is a break for clients that cached the legend. Append.

Every legend string has a `[captures."<name>"]` table with `tm`, `monaco`, and `helix`. Dotted names are quoted TOML keys (`[captures."operator.pipe"]`).

## Generated artifacts

`opentide-lsp generate-highlights` writes:

- `highlights/generated/kql.tmLanguage.json`
- `highlights/generated/spl.tmLanguage.json`
- `highlights/generated/tide.tmLanguage.json`
- `highlights/generated/monaco.json`
- `highlights/generated/helix.toml`
- `highlights/generated/legend.json`

CI runs `generate-highlights --check`. After a spec or `KEYWORDS` table change:

```bash
cargo run -p opentide-lsp -- generate-highlights
cargo run -p opentide-lsp -- generate-highlights --check
```

Commit the generated files. Do not hand-edit them. Editor repos copy the zip produced from these files; they do not author a second grammar.

## Rules beyond the `KEYWORDS` table

`crates/opentide-highlight/src/tm_extras.rs` adds the grammar's function, field, boolean-operator and leading-table rules, so the first paint (before semantic tokens) is not monochrome. Their scopes are spec captures' `tm` (plus the standard `keyword.operator.logical.opentide`); never a colour. The built-in names come from the catalogs' `functions.toml` through `scripts/engine/sync_highlight_functions.py` (`--check` compares). `highlights/test/coverage.mjs` measures the share of real queries a grammar leaves in the default foreground (`npm test` there holds every language to 30%).

## The Tide grammar's scopes

A Tide construct's TextMate scope is generated, not hand-picked (`crates/opentide-highlight/src/tide_grammar.rs`): the base scope of the LSP token type of its capture (`lsp_token_type_index`, `LSP_TYPE_SCOPES`) plus a suffix, so a theme colours the grammar's text as it colours the server's token for it and nothing recolours when the tokens land. Three types take the scopes of a YAML file instead, the ones the VS Code extension's `semanticTokenScopes` lists first, because themes such as GitHub, Dracula and Monokai leave `variable.other.property` and `string` plain: a key is `entity.name.tag.yaml.tide`, a plain value `string.unquoted.plain.out.yaml.tide` (a quoted value adds it to its quote scope, block text is `string.unquoted.block.yaml.tide`), an enumeration member `variable.other.enummember.tide support.constant.enum.tide`. The grammar's innermost scope is that first scope or under one of the type's. The `tm` of the `tide.*` and `markdown.*` captures in `spec.toml` is that same string (`crates/opentide-highlight/tests/tide_scopes.rs` checks it). A key's colon and a list dash have no semantic token (`lsp_capture_has_semantic_token`) and a YAML punctuation scope. `highlights/test/tide_alignment.test.mjs` holds the grammar to the `opentide-yaml` token-type scopes of the VS Code extension (copied to `highlights/test/fixtures/`), and `crates/opentide-analysis/tests/tide_alignment.rs` holds the fixture to the server.

## Captures

A capture a language uses must be a legend member: each language crate colours its tree with HighlightSpec captures (its `highlight`), and its `KEYWORDS` table (`crates/opentide-highlight/src/keywords/<lang>.rs`, which the TextMate grammar is generated from) names spec captures only (`keyword_tables_name_spec_captures`). There are no `.scm` queries (#1231).

A new capture needs all of:

1. A legend entry appended in `spec.toml`.
2. A `[captures."..."]` table with three scopes.
3. The language crate's highlighter giving it to the tokens it colours, and, for a keyword or punctuation the TextMate grammar lists, a `KEYWORDS` row.
4. Regenerated files under `highlights/generated/`.
5. A corpus or highlight test that the token is present (`capture == "keyword"` style assertions in the language crate and `opentide-analysis`).

## Markdown and Tide

`markdown.heading`, `markdown.emphasis`, `markdown.strong`, `markdown.code`, `markdown.link`, `markdown.list`, `markdown.quote` highlight Tide markdown bodies. They are not a Markdown grammar. `tide.keyword`, `tide.property`, `tide.uuid`, and `tide.schema` are the YAML object layer. `macro` is the SPL macro capture.

Do not reuse `keyword` for a Tide YAML key. The Tide scopes exist so editors can theme object structure separately from query keywords.

Elastic's query is embedded by the keys above it (`ELASTIC_QUERY_LANGUAGES` in `crates/opentide-highlight/src/lib.rs`): `type: esql|eql` or `language: kuery|lucene`, and an event query type (`query`, `threshold`, `new_terms`, `threat_match`) reads Kibana KQL as the server does until `language:` says otherwise. A TextMate grammar reads lines in order, so a `query` written above its `type` is left to the server's tokens; `highlights/test/embedded.test.mjs` holds the cases.
