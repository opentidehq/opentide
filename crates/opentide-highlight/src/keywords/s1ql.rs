//! S1QL 2.0 (specs/languages/s1ql-1.0.md, "Highlighting"): the word operators, which the lexer
//! reads in any case (and with a `:matchcase` or `:anycase` modifier touching them), `and`,
//! `or` and `not`, `&&` and `||`; the comparison, arithmetic and ternary symbols; `any` and
//! `all`; the brackets and the comma of a list or a call. The functions of the catalogue are
//! `function.builtin` too, and the TextMate grammar takes their names from
//! `function_names.rs`, not from this table.

use super::{Capture, Keywords};

pub(super) const KEYWORDS: Option<Keywords> = Some(&[
    ("and", Capture::KEYWORD),
    ("or", Capture::KEYWORD),
    ("not", Capture::KEYWORD),
    ("in", Capture::KEYWORD),
    ("contains", Capture::KEYWORD),
    ("matches", Capture::KEYWORD),
    ("starts_with", Capture::KEYWORD),
    ("ends_with", Capture::KEYWORD),
    ("&&", Capture::KEYWORD),
    ("||", Capture::KEYWORD),
    ("any", Capture::FUNCTION_BUILTIN),
    ("all", Capture::FUNCTION_BUILTIN),
    ("=", Capture::OPERATOR),
    ("==", Capture::OPERATOR),
    ("!=", Capture::OPERATOR),
    ("<", Capture::OPERATOR),
    ("<=", Capture::OPERATOR),
    (">", Capture::OPERATOR),
    (">=", Capture::OPERATOR),
    ("+", Capture::OPERATOR),
    ("-", Capture::OPERATOR),
    ("*", Capture::OPERATOR),
    ("/", Capture::OPERATOR),
    ("%", Capture::OPERATOR),
    ("!", Capture::OPERATOR),
    ("?", Capture::OPERATOR),
    (":", Capture::OPERATOR),
    ("(", Capture::BRACKET),
    (")", Capture::BRACKET),
    ("[", Capture::BRACKET),
    ("]", Capture::BRACKET),
    (",", Capture::DELIMITER),
]);
