//! Sigma (sigma-1.0, "Highlighting"): the condition keywords, the YAML booleans and null as the
//! lexer cuts them, the field key's pipe and the wildcards, and the brackets and delimiters of
//! YAML's flow collections.
//!
//! The quantifier `1` of `1 of` is a keyword to the engine's highlight and not listed: the
//! TextMate grammar cannot tell it from any other `1`. The dash of a block sequence, the
//! `---` and `...` document markers are delimiters to the engine and not listed for the same
//! reason (a hyphen, three of them in a word).

use super::{Capture, Keywords};

pub(super) const KEYWORDS: Option<Keywords> = Some(&[
    ("and", Capture::KEYWORD),
    ("or", Capture::KEYWORD),
    ("not", Capture::KEYWORD),
    ("of", Capture::KEYWORD),
    ("them", Capture::KEYWORD),
    ("all", Capture::KEYWORD),
    ("any", Capture::KEYWORD),
    ("true", Capture::BOOLEAN),
    ("false", Capture::BOOLEAN),
    ("yes", Capture::BOOLEAN),
    ("no", Capture::BOOLEAN),
    ("on", Capture::BOOLEAN),
    ("off", Capture::BOOLEAN),
    ("null", Capture::CONSTANT),
    ("~", Capture::CONSTANT),
    ("|", Capture::PIPE),
    ("*", Capture::OPERATOR),
    ("?", Capture::OPERATOR),
    ("<", Capture::OPERATOR),
    ("<=", Capture::OPERATOR),
    (">", Capture::OPERATOR),
    (">=", Capture::OPERATOR),
    ("(", Capture::BRACKET),
    (")", Capture::BRACKET),
    ("[", Capture::BRACKET),
    ("]", Capture::BRACKET),
    ("{", Capture::BRACKET),
    ("}", Capture::BRACKET),
    (":", Capture::DELIMITER),
    (",", Capture::DELIMITER),
]);
