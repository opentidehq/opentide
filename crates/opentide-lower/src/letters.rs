//! A regular expression that the index reads with no regard to the case of
//! letters: it ignores that of a letter and not that of a range of them. Lucene
//! folds a letter by Unicode there: `s` is `ſ` too, and `k` the Kelvin sign.
//!
//! Verus: pending #5242

/// A regular expression that ignores the case of its letters one by one, written
/// out: the index does so for a letter and not for a range of them. `None` where
/// that is the same, since each range has both cases.
// unproved(pending #5242)
pub fn letters_folded(pattern: &str) -> Option<String> {
    let (out, differs) = spelled(pattern);
    differs.then_some(out)
}

/// A pattern with every case of each letter, and whether a range has only one.
// unproved(pending #5242)
fn spelled(pattern: &str) -> (String, bool) {
    let mut out = String::new();
    let mut chars = pattern.chars().peekable();
    // The ranges of the class it is in.
    let mut class: Option<Vec<(char, char)>> = None;
    let (mut within_quotes, mut differs) = (false, false);
    let both = |out: &mut String, c: char| {
        out.extend([c.to_ascii_lowercase(), c.to_ascii_uppercase()]);
        out.extend(beyond_ascii(c));
    };
    while let Some(c) = chars.next() {
        match (c, &mut class) {
            ('"', None) => within_quotes = !within_quotes,
            // The index reads a bare `<1-9>` as the numbers between.
            (c @ ('<' | '>'), None) if within_quotes => out.extend(['\\', c]),
            (c, None) if within_quotes && !c.is_ascii_alphabetic() => quoted(&mut out, c),
            ('\\', _) => {
                out.push(c);
                out.extend(chars.next());
            }
            ('[', None) => {
                class = Some(Vec::new());
                out.push(c);
                out.extend(chars.next_if_eq(&'^'));
            }
            (']', Some(ranges)) => {
                let other = |c: char| {
                    if c.is_ascii_lowercase() {
                        c.to_ascii_uppercase()
                    } else {
                        c.to_ascii_lowercase()
                    }
                };
                differs |= ranges.iter().any(|(low, high)| {
                    low.is_ascii_alphabetic()
                        && high.is_ascii_alphabetic()
                        && !ranges.contains(&(other(*low), other(*high)))
                });
                class = None;
                out.push(c);
            }
            (c, Some(ranges)) => {
                let mut ahead = chars.clone();
                if ahead.next() == Some('-')
                    && let Some(high) = ahead.next().filter(|c| !matches!(c, ']' | '\\'))
                {
                    ranges.push((c, high));
                    out.extend([c, '-', high]);
                    chars = ahead;
                } else if c.is_ascii_alphabetic() {
                    both(&mut out, c);
                } else {
                    out.push(c);
                }
            }
            (c, None) if c.is_ascii_alphabetic() => {
                out.push('[');
                both(&mut out, c);
                out.push(']');
            }
            (c, None) => out.push(c),
        }
    }
    (out, differs)
}

/// The letter past ASCII that an ASCII letter folds with, where it has one.
// unproved(pending #5242)
fn beyond_ascii(of: char) -> Option<char> {
    match of {
        's' | 'S' => Some('\u{17f}'),
        'k' | 'K' => Some('\u{212a}'),
        _ => None,
    }
}

/// The same where no range differs, for a pattern beside one where some does.
pub fn in_both_cases(pattern: &str) -> String {
    spelled(pattern).0
}

/// A character of a text, as a script's regular expression says it. There `<` and
/// `>` mean nothing by themselves, and a module reads no `\<`, the edge of a word
/// to some dialects.
// unproved(pending #5242)
pub(crate) fn quoted(out: &mut String, c: char) {
    if c.is_ascii_punctuation() && c != '<' && c != '>' {
        out.push('\\');
    }
    out.push(c);
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn both_cases_are_written_where_a_pattern_has_one_letter() {
        assert_eq!(in_both_cases(r#""<1"-"9>"[a-c]"#), r"\<1-9\>[a-c]");
    }

    #[test]
    fn s_and_k_fold_with_a_letter_past_ascii() {
        assert_eq!(
            letters_folded("[a-c]s[K]t").as_deref(),
            Some("[a-c][sS\u{17f}][kK\u{212a}][tT]")
        );
        assert_eq!(in_both_cases("[^s]"), "[^sS\u{17f}]");
    }

    #[test]
    fn letters_fold_and_ranges_do_not() {
        assert_eq!(letters_folded("[a-z]b1").as_deref(), Some("[a-z][bB]1"));
        assert_eq!(
            letters_folded(r"[^x-zq]\w\.").as_deref(),
            Some(r"[^x-zqQ]\w\.")
        );
        assert_eq!(
            letters_folded(r#""a.b"[c-d]"#).as_deref(),
            Some(r"[aA]\.[bB][c-d]")
        );
        // Every letter of these folds as the node says.
        for same in ["abc", "[abc]", "[a-zA-Z0-9]", "[0-9]x", r"[\w-]a"] {
            assert_eq!(letters_folded(same), None, "{same}");
        }
    }
}
