//! The lexemes of every corpus query tile it, on char boundaries, with no token the lexer could
//! not read in a valid one.


mod support;

use opentide_leql::{SyntaxKind, debug_lex};

#[test]
fn the_lexemes_tile_every_query() {
    for query in support::queries() {
        let mut at = 0;
        for (kind, range) in debug_lex(&query) {
            assert_eq!(range.start, at, "{query}");
            assert!(range.end > range.start, "{query}");
            query.get(range.clone()).expect("char boundaries");
            assert_ne!(kind, SyntaxKind::ERROR_TOKEN, "{query}");
            at = range.end;
        }
        assert_eq!(at, query.len(), "{query}");
    }
}
