//! The suggestions whose edit is not "write this over the finding" (#4681).
//!
//! A finding underlines what is wrong, which is not always what a fix
//! replaces.
//!
//! Verus: out of scope (rule 4): where an edit goes is `place`'s, proved there
//! (#4735); this writes it as an editor range.

mod place;

use opentide_core::{Range, codes, offset_to_position, position_to_offset};

/// What a finding's suggestion is to the editor.
pub(crate) enum Rewrite {
    /// Written over its range, as any other.
    Usual,
    /// There is no edit to offer.
    Words,
    /// This edit.
    Edit(Range, String),
}

/// The edit of `suggestion` for a `code` finding at `range` of `text`.
pub(crate) fn edit(code: &str, range: Range, suggestion: &str, text: &str) -> Rewrite {
    plan(code, range, suggestion, text).unwrap_or(Rewrite::Words)
}

/// [`edit`], `None` when the edit cannot be placed.
fn plan(code: &str, range: Range, suggestion: &str, text: &str) -> Option<Rewrite> {
    let start = position_to_offset(text, range.start);
    let found = text.get(start..)?;
    let at = |from: usize, to: usize| {
        Range::new(offset_to_position(text, from), offset_to_position(text, to))
    };
    match code {
        // Without a `METADATA` clause the finding covers `FROM`, and the
        // clause goes after the command's last source.
        codes::ESQL_METADATA_ID => {
            if !found
                .get(..4)
                .is_some_and(|word| word.eq_ignore_ascii_case("FROM"))
            {
                // The finding covers the clause it rewrites, or it is of a
                // text that changed since.
                let clause = found.starts_with('[')
                    || found
                        .get(..8)
                        .is_some_and(|word| word.eq_ignore_ascii_case("METADATA"));
                return clause.then_some(Rewrite::Usual);
            }
            let end = place::sources_end(text.as_bytes(), position_to_offset(text, range.end))?;
            Some(Rewrite::Edit(at(end, end), format!(" {suggestion}")))
        }
        // The finding covers the value; `like` is written over the `==`
        // before it. `:` for a list, and a negation, are advice.
        codes::EQL_LITERAL_WILDCARD => {
            if suggestion != "like" {
                return None;
            }
            let operator = place::equals_before(text.as_bytes(), start)?;
            let space = |c: Option<char>| c.is_none_or(char::is_whitespace);
            let before = text.get(..operator)?.chars().next_back();
            let after = text.get(operator + 2..)?.chars().next();
            let written = format!(
                "{}like{}",
                if space(before) { "" } else { " " },
                if space(after) { "" } else { " " }
            );
            Some(Rewrite::Edit(at(operator, operator + 2), written))
        }
        // The fix of an invalid escape is the whole string with its
        // backslashes doubled; the finding covers the first bad escape.
        codes::ESQL_PARSE_ERROR if suggestion.ends_with('"') && found.starts_with('\\') => {
            let (from, to) = place::string_around(text.as_bytes(), start)?;
            place::only_adds_backslashes(text.get(from..to)?.as_bytes(), suggestion.as_bytes())
                .then(|| Rewrite::Edit(at(from, to), suggestion.to_owned()))
        }
        _ => Some(Rewrite::Usual),
    }
}

#[cfg(test)]
mod tests {
    use super::{Rewrite, edit};
    use opentide_core::{Range, codes, offset_to_position};

    /// `like` takes a space only on a side of the `==` that has none, whatever
    /// stands further off.
    #[test]
    fn like_is_spaced_from_what_touches_the_operator() {
        let text = r#"process where a=="x*""#;
        let value = offset_to_position(text, 17);
        let found = edit(
            codes::EQL_LITERAL_WILDCARD,
            Range::new(value, value),
            "like",
            text,
        );
        let Rewrite::Edit(range, written) = found else {
            panic!("the `==` is rewritten");
        };
        assert_eq!(range.start, offset_to_position(text, 15));
        assert_eq!(range.end, offset_to_position(text, 17));
        assert_eq!(written, " like ");
    }
}
