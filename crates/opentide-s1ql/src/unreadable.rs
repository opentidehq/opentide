//! Why the lexer could not read the token at an offset, read off the text itself (#4746).
//!
//! The lexer gives one error token to every piece it cannot read. A message that names the
//! reason states a fact about the text ("the string is never closed"), so [`reason`] decides it
//! from the bytes, not from what the lexer did, and is proved to give each reason exactly when
//! its fact holds. The wording is the parser's (`parser::unreadable`). One call reads the rest
//! of the text at most once: ask only for the token that is reported.

use crate::lexer::{DOUBLE, SINGLE};
use opentide_parse::{Skip, quote_end};
#[cfg(verus_keep_ghost)]
use opentide_parse::{bit, closed, opt, quoted_ref};
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

/// What is wrong with the text at an offset.
#[verus_verify]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Reason {
    /// A `'` or `"` string, not `"""`, that closes nowhere.
    String,
    /// A regex shorthand `$"` that closes nowhere.
    RegexShorthand,
    /// A `"""` string that closes nowhere.
    Triple,
    /// A raw string, `r` or `R` and a quote, that closes nowhere.
    Raw,
    /// A `$` with no `"` after it.
    StrayDollar,
    /// A `\` that is the last byte of the text.
    StrayBackslash,
    /// A byte that starts none of the above.
    Character,
    /// Nothing to say: the string that opens here closes, or the offset is past the text.
    NoFault,
}

/// What is wrong with `source` at the byte offset `at`.
#[verus_spec(r =>
    ensures
        r is String <==> {
            &&& quote_at(source.spec_bytes(), at as int)
            &&& !triple_at(source.spec_bytes(), at as int)
            &&& unclosed(source.spec_bytes(), at as int)
        },
        r is RegexShorthand <==> {
            &&& regex_at(source.spec_bytes(), at as int)
            &&& unclosed(source.spec_bytes(), at + 1)
        },
        r is Triple <==> {
            &&& triple_at(source.spec_bytes(), at as int)
            &&& !triple_from(source.spec_bytes(), at + 3)
        },
        r is Raw <==> {
            &&& raw_at(source.spec_bytes(), at as int)
            &&& !byte_from(source.spec_bytes(), at + 2, source.spec_bytes()[at + 1])
        },
        r is StrayDollar <==> {
            &&& byte_at(source.spec_bytes(), at as int, b'$')
            &&& !byte_at(source.spec_bytes(), at + 1, b'"')
        },
        r is StrayBackslash <==> {
            &&& byte_at(source.spec_bytes(), at as int, b'\\')
            &&& at + 1 == source.spec_bytes().len()
        },
        r is Character <==> {
            &&& at < source.spec_bytes().len()
            &&& !quote_at(source.spec_bytes(), at as int)
            &&& !raw_at(source.spec_bytes(), at as int)
            &&& !byte_at(source.spec_bytes(), at as int, b'$')
            &&& !(byte_at(source.spec_bytes(), at as int, b'\\')
                && at + 1 == source.spec_bytes().len())
        },
)]
pub(crate) fn reason(source: &str, at: usize) -> Reason {
    let b = source.as_bytes();
    let len = b.len();
    if at >= len {
        return Reason::NoFault;
    }
    let first = b[at];
    // The bytes after it; 0, which is none of the ones looked for, past the end.
    let second = if len - at > 1 { b[at + 1] } else { 0 };
    let third = if len - at > 2 { b[at + 2] } else { 0 };
    if first == b'"' && second == b'"' && third == b'"' {
        if has_triple(b, at + 3) {
            Reason::NoFault
        } else {
            Reason::Triple
        }
    } else if first == b'"' || first == b'\'' {
        if closes(source, at) {
            Reason::NoFault
        } else {
            Reason::String
        }
    } else if (first == b'r' || first == b'R') && (second == b'"' || second == b'\'') {
        if has_byte(b, at + 2, second) {
            Reason::NoFault
        } else {
            Reason::Raw
        }
    } else if first == b'$' {
        if second != b'"' {
            Reason::StrayDollar
        } else if closes(source, at + 1) {
            Reason::NoFault
        } else {
            Reason::RegexShorthand
        }
    } else if first == b'\\' && len - at == 1 {
        Reason::StrayBackslash
    } else {
        Reason::Character
    }
}

/// Whether the string whose quote is at `quote` closes: the shared scanner under the lexer's
/// rule for that quote.
#[verus_spec(r =>
    requires
        quote_at(text.spec_bytes(), quote as int),
    ensures
        r == !unclosed(text.spec_bytes(), quote as int),
)]
fn closes(text: &str, quote: usize) -> bool {
    let rule = if text.as_bytes()[quote] == b'"' {
        DOUBLE
    } else {
        SINGLE
    };
    proof! {
        assert(!bit(0u128, 34u128) && !bit(0u128, 39u128)) by (compute);
        assert(rule.wf());
    }
    let mut memo = Skip::new();
    quote_end(text, quote, rule, &mut memo).is_some()
}

/// Whether three `"` start at `from` or later.
#[verus_spec(r =>
    requires
        from <= b@.len(),
    ensures
        r == triple_from(b@, from as int),
)]
fn has_triple(b: &[u8], from: usize) -> bool {
    let len = b.len();
    let mut i = from;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            len == b@.len(),
            from <= i <= len,
            forall|k: int| from <= k < i ==> !#[trigger] triple_at(b@, k),
        decreases len - i,
    ))]
    while len - i > 2 {
        if b[i] == b'"' && b[i + 1] == b'"' && b[i + 2] == b'"' {
            proof! { assert(triple_at(b@, i as int)); }
            return true;
        }
        i += 1;
    }
    false
}

/// Whether `byte` stands at `from` or later.
#[verus_spec(r => ensures r == byte_from(b@, from as int, byte))]
fn has_byte(b: &[u8], from: usize, byte: u8) -> bool {
    let mut i = from;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= i,
            forall|k: int| from <= k < i ==> !#[trigger] byte_at(b@, k, byte),
        decreases b@.len() - i,
    ))]
    while i < b.len() {
        if b[i] == byte {
            proof! { assert(byte_at(b@, i as int, byte)); }
            return true;
        }
        i += 1;
    }
    false
}

// The facts the reasons state. Ghost only, erased from a normal build.
verus! {

/// Whether `b` holds `byte` at `k`.
pub(crate) open spec fn byte_at(b: Seq<u8>, k: int, byte: u8) -> bool {
    0 <= k < b.len() && b[k] == byte
}

/// Whether `byte` stands at `from` or later.
pub(crate) open spec fn byte_from(b: Seq<u8>, from: int, byte: u8) -> bool {
    exists|k: int| from <= k && #[trigger] byte_at(b, k, byte)
}

/// Whether a `'` or a `"` stands at `k`.
pub(crate) open spec fn quote_at(b: Seq<u8>, k: int) -> bool {
    byte_at(b, k, b'"') || byte_at(b, k, b'\'')
}

/// Whether `"""` stands at `k`.
pub(crate) open spec fn triple_at(b: Seq<u8>, k: int) -> bool {
    byte_at(b, k, b'"') && byte_at(b, k + 1, b'"') && byte_at(b, k + 2, b'"')
}

/// Whether `"""` stands at `from` or later.
pub(crate) open spec fn triple_from(b: Seq<u8>, from: int) -> bool {
    exists|k: int| from <= k && #[trigger] triple_at(b, k)
}

/// Whether a raw string opens at `k`: `r` or `R`, then a quote.
pub(crate) open spec fn raw_at(b: Seq<u8>, k: int) -> bool {
    (byte_at(b, k, b'r') || byte_at(b, k, b'R')) && quote_at(b, k + 1)
}

/// Whether a regex shorthand opens at `k`: `$"`.
pub(crate) open spec fn regex_at(b: Seq<u8>, k: int) -> bool {
    byte_at(b, k, b'$') && byte_at(b, k + 1, b'"')
}

/// Whether the string whose quote is at `quote` closes nowhere: the plain scan of its body,
/// under the rule the lexer reads that quote by, finds no end.
pub(crate) open spec fn unclosed(b: Seq<u8>, quote: int) -> bool {
    quoted_ref(b, if b[quote] == b'"' {
        DOUBLE
    } else {
        SINGLE
    }, quote + 1) is Err
}

} // verus!

#[cfg(test)]
mod tests {
    use super::{Reason, reason};
    use crate::lexer;
    use crate::syntax::SyntaxKind as K;

    /// Every text of up to `len` characters over `alphabet`.
    fn texts(alphabet: &[&str], len: usize) -> Vec<String> {
        let mut all = vec![String::new()];
        let mut last = 0;
        for _ in 0..len {
            let end = all.len();
            for at in last..end {
                for c in alphabet {
                    let longer = format!("{}{c}", all[at]);
                    all.push(longer);
                }
            }
            last = end;
        }
        all
    }

    /// The lexer and [`reason`] read the text alike: where the lexer gives an error token there
    /// is something wrong to say, a string it reads closes, and no other token is said to be an
    /// unclosed string, a stray `$` or a stray `\`.
    #[test]
    fn the_lexer_s_error_tokens_and_the_reasons_agree() {
        let every = [
            "'", "\"", "\\", "$", "r", "R", "a", "1", "#", "&", "/", " ", "\n", "@", "é",
        ];
        let quoting = ["'", "\"", "\\", "$", "r", "a"];
        let mut seen = Vec::new();
        for text in texts(&every, 4).into_iter().chain(texts(&quoting, 6)) {
            for lexeme in lexer::lex(&text) {
                let at = usize::from(lexeme.range.start());
                let why = reason(&text, at);
                match K::from_raw(lexeme.kind) {
                    K::ERROR_TOKEN => {
                        assert_ne!(why, Reason::NoFault, "{text:?} at {at}");
                        if !seen.contains(&why) {
                            seen.push(why);
                        }
                    }
                    K::STRING | K::TRIPLE_STRING | K::RAW_STRING | K::REGEX_STRING => {
                        assert_eq!(why, Reason::NoFault, "{text:?} at {at}");
                    }
                    _ => assert_eq!(why, Reason::Character, "{text:?} at {at}"),
                }
            }
        }
        // `Reason` has seven faults, and the texts hold each.
        assert_eq!(seen.len(), 7, "{seen:?}");
    }

    #[test]
    fn there_is_nothing_to_say_past_the_text() {
        for (text, at) in [("", 0), ("'", 1), ("@", 9)] {
            assert_eq!(reason(text, at), Reason::NoFault, "{text:?} at {at}");
        }
    }
}
