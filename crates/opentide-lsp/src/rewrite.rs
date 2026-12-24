//! The suggestions whose edit is not "write this over the finding" (#4681).
//!
//! A finding underlines what is wrong, which is not always what a fix
//! replaces.
//!
//! Verus: pending #4735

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
            let end = sources_end(text, position_to_offset(text, range.end))?;
            Some(Rewrite::Edit(at(end, end), format!(" {suggestion}")))
        }
        // The finding covers the value; `like` is written over the `==`
        // before it. `:` for a list, and a negation, are advice.
        codes::EQL_LITERAL_WILDCARD => {
            if suggestion != "like" {
                return None;
            }
            let operator = equals_before(text.get(..start)?)?;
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
            let (from, to) = string_around(text, start)?;
            only_adds_backslashes(text.get(from..to)?, suggestion)
                .then(|| Rewrite::Edit(at(from, to), suggestion.to_owned()))
        }
        _ => Some(Rewrite::Usual),
    }
}

/// Where the last source of the list after `FROM` (at byte `from`) ends.
/// Sources are separated by commas, with comments and line breaks between
/// them. It stops at the first thing that is not part of the list, so it
/// never leaves a query written in a Tide file.
fn sources_end(text: &str, from: usize) -> Option<usize> {
    let mut at = from;
    loop {
        at = after_trivia(text, at)?;
        let end = at + source_length(text.get(at..)?)?;
        at = after_trivia(text, end)?;
        let rest = text.get(at..)?;
        // `cluster : index` is one source, in as many words.
        if rest.starts_with(':') || text.get(..end)?.ends_with(':') {
            return None;
        }
        if !rest.starts_with(',') {
            return Some(end);
        }
        at += 1;
    }
}

/// The byte after the whitespace and comments at `at`. `None` for a comment
/// that is not closed, or holds another.
fn after_trivia(text: &str, mut at: usize) -> Option<usize> {
    loop {
        let rest = text.get(at..)?;
        let trimmed = rest.trim_start();
        at += rest.len() - trimmed.len();
        if trimmed.starts_with("//") {
            at += trimmed.find('\n').unwrap_or(trimmed.len());
        } else if trimmed.starts_with("/*") {
            let body = trimmed.get(2..)?;
            let inner = body.get(..body.find("*/")?)?;
            // Comments nest: with another inside, this is not its end.
            if inner.contains("/*") {
                return None;
            }
            at += inner.len() + 4;
        } else {
            return Some(at);
        }
    }
}

/// The length of the source at the start of `text`: a quoted string, a
/// subquery in parentheses or an index pattern.
fn source_length(text: &str) -> Option<usize> {
    if text.starts_with('"') {
        let quote = if text.starts_with("\"\"\"") { 3 } else { 1 };
        let body = text.get(quote..)?;
        let closing = body.find(text.get(..quote)?)?;
        // The first closing quote may be the string's own text: escaped, or
        // one more before the closing three. The end is then not known.
        let unread = if quote == 1 {
            body.get(..closing)?.contains('\\')
        } else {
            body.get(closing + quote..)?.starts_with('"')
        };
        return (!unread).then_some(closing + 2 * quote);
    }
    if text.starts_with('(') {
        let mut depth = 0_usize;
        let mut quoted = false;
        for (at, c) in text.char_indices() {
            match c {
                '"' => quoted = !quoted,
                '(' if !quoted => depth += 1,
                ')' if !quoted => {
                    depth = depth.checked_sub(1)?;
                    if depth == 0 {
                        // This count reads no escape, triple quote or
                        // comment: with one of them, the end is not known.
                        let inner = text.get(..=at)?;
                        let unread = ["\\", "\"\"\"", "//", "/*"];
                        return (!unread.iter().any(|mark| inner.contains(mark))).then_some(at + 1);
                    }
                }
                _ => {}
            }
        }
        return None;
    }
    // `<logs-{now/d}>` is one pattern, braces included.
    let ends = |c: char| c.is_whitespace() || ",|\"'()[]=\\".contains(c);
    let (mut pattern, after) = text.split_at(text.find(ends).unwrap_or(text.len()));
    // A quote or a backslash ends the pattern only as the YAML scalar's own:
    // its closing quote, or an escaped line break or tab.
    let mut next = after.chars();
    let ended = match next.next() {
        Some('\'') => next.next().is_none_or(char::is_whitespace),
        Some('\\') => next.next().is_some_and(|c| "nrt".contains(c)),
        _ => true,
    };
    if !ended {
        return None;
    }
    for comment in ["//", "/*"] {
        pattern = pattern.split(comment).next()?;
    }
    (!pattern.is_empty()).then_some(pattern.len())
}

/// Where the `==` that ends `before` is, block comments after it aside.
/// `None` for another operator, or behind a line comment.
fn equals_before(before: &str) -> Option<usize> {
    let mut rest = before.trim_end();
    while let Some(inner) = rest.strip_suffix("*/") {
        rest = inner.get(..inner.rfind("/*")?)?.trim_end();
    }
    let code = rest.strip_suffix("==")?;
    let line = code.rsplit('\n').next().unwrap_or(code);
    (!line.contains("//")).then_some(code.len())
}

/// The `"…"` string of one line around byte `inside`, quotes included.
fn string_around(text: &str, inside: usize) -> Option<(usize, usize)> {
    let bytes = text.as_bytes();
    let escaped = |at: usize| {
        bytes
            .get(..at)
            .is_some_and(|b| b.iter().rev().take_while(|&&c| c == b'\\').count() % 2 == 1)
    };
    let open = (0..inside)
        .rev()
        .take_while(|&i| bytes.get(i) != Some(&b'\n'))
        .find(|&i| bytes.get(i) == Some(&b'"') && !escaped(i))?;
    let close = (inside..bytes.len())
        .take_while(|&i| bytes.get(i) != Some(&b'\n'))
        .find(|&i| bytes.get(i) == Some(&b'"') && !escaped(i))?;
    Some((open, close + 1))
}

/// Whether `fixed` is `literal` with backslashes added and nothing else
/// changed: the check that the string found is the one the engine fixed. A
/// scalar that writes the query with escapes of its own fails it.
fn only_adds_backslashes(literal: &str, fixed: &str) -> bool {
    let mut old = literal.chars().peekable();
    for c in fixed.chars() {
        if old.peek() == Some(&c) {
            old.next();
        } else if c != '\\' {
            return false;
        }
    }
    old.next().is_none() && fixed.len() > literal.len()
}
