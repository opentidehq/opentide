//! The corpus format's one rule, shared by everything that reads
//! `crates/testdata/corpus/<language>/` (the corpus gate, the parser baseline,
//! the throughput bench): a fixture's first line is its `prod:<rule> valid|invalid`
//! tag, never query text. In some languages the tag is a comment (`// prod:…`,
//! `# prod:…`), in SPL it is an unclosed ```` ``` ```` opener the lexer reads as stray
//! characters: reading a fixture whole put it into the analysis (#2828).
//!
//! `tests/corpus_tag_lines.rs` holds the rule to the files.

/// A corpus fixture without its tag line (its lines joined by `\n`, so a trailing newline and
/// a CRLF do not matter).
pub fn body(text: &str) -> String {
    text.lines().skip(1).collect::<Vec<_>>().join("\n")
}
