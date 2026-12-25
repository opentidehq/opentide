//! A list of keywords, which a rule searches for in the whole event, as a predicate.
use opentide_core::ByteSpan;
use opentide_sigma::rule::{Value, Word};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::comes::{comes, keywords_say};
use super::entry::put;
use super::given::{Said, said};
#[cfg(verus_keep_ghost)]
use super::meaning::keywords_have_meaning;
#[cfg(verus_keep_ghost)]
use super::modifier::modifiers;
use super::modifier::{Modifier, Reading, read as read_modifiers};
use super::sort::{Kind, as_shown, case_in, constants, letter_case, operator, shape_in};
use super::unknown;
use super::value::Pattern;
use super::what::{Cannot, Made, read, unsupported};
use crate::form::{Argument, Boxed, Choice, Op, Predicate, Term, Why};
use crate::session::Session;
#[cfg(verus_keep_ghost)]
use crate::words::Dialect;
use crate::words::{As, Truth, WordPart};

/// What each keyword stands for.
fn patterns(
    values: &[Value],
    words: &[Word],
    ms: &[Modifier],
) -> Result<Vec<Vec<Pattern>>, Cannot> {
    let mut out = Vec::with_capacity(values.len());
    let mut n = 0;
    while n < values.len() {
        let (all, parted) = read(&values[n].of, words, ms, Reading::Flags)?;
        // Both readings of a dash would be one of six.
        if parted {
            return Err(unsupported("windash"));
        }
        out.push(texts(&all)?);
        n += 1;
    }
    Ok(out)
}

/// The texts among some values, which all have to be.
fn texts(all: &[Made]) -> Result<Vec<Pattern>, Cannot> {
    let mut out = Vec::with_capacity(all.len());
    let mut n = 0;
    while n < all.len() {
        match &all[n] {
            Made::Text(p) if !p.is_empty() => out.push(p.again()),
            Made::Number(of) => out.push(Pattern::plain(&as_shown(of))),
            _ => return Err(unsupported("keywords")),
        }
        n += 1;
    }
    Ok(out)
}

/// One of some texts anywhere in a value of the event.
fn anywhere(all: &[Pattern], exact: bool) -> Predicate {
    let mut opened = Vec::with_capacity(all.len());
    let mut n = 0;
    while n < all.len() {
        opened.push(Made::Text(all[n].again().open_start().open_end()));
        n += 1;
    }
    let shape = shape_in(&opened);
    let op = operator(shape, !exact && case_in(&opened));
    let terms = constants(&opened, Kind::Texts, shape);
    Predicate::test(Term::row(), op, terms, Truth::False).converted(As::Str)
}

/// One of some texts as a word of a value of the event; nothing where one has a wildcard.
fn as_word(all: &[Pattern], exact: bool) -> Option<Predicate> {
    let mut terms = Vec::with_capacity(all.len());
    let mut cased = false;
    let mut n = 0;
    while n < all.len() {
        let text = all[n].as_plain()?;
        cased = cased || all[n].has_case();
        terms.push(Term::text(text));
        n += 1;
    }
    let case = letter_case(!exact && cased, false);
    let op = Op::Word(
        case,
        Choice::any(&unknown("keyword_words")),
        WordPart::Whole,
    );
    Some(Predicate::test(Term::row(), op, terms, Truth::False).converted(As::Str))
}

/// What only a product can say of some texts and an event.
fn asked(s: &Session<'_>, name: &str, all: &[Pattern], at: ByteSpan) -> Predicate {
    let mut args = vec![Argument::Row];
    let mut n = 0;
    while n < all.len() {
        args.push(Argument::Of(Term::text(&all[n].glob())));
        n += 1;
    }
    let term = Term::boxed(Boxed::new(name, Why::Unsupported, args)).at(s.place(at), s.via());
    put(s, Predicate::truth(term), at)
}

/// One of some keywords in the event: in a value of it, as a word of one, or in the log's text.
fn one_of(s: &Session<'_>, all: &[Pattern], says: &Said, at: ByteSpan) -> Predicate {
    let word = if says.contains {
        anywhere(all, says.cased)
    } else {
        match as_word(all, says.cased) {
            Some(word) => word,
            None => asked(s, "keyword in words", all, at),
        }
    };
    Predicate::one_of(
        &unknown("keywords"),
        vec![
            anywhere(all, says.cased),
            word,
            asked(s, "keyword in the log's text", all, at),
        ],
    )
}

/// Some keywords as a predicate: one of them, or with `all` every one.
#[verus_verify(external_body)]
#[verus_spec(r =>
    with
        Ghost(dialect): Ghost<Dialect>,
    ensures
        match r {
            Ok(p) => keywords_have_meaning(values@, modifiers(words@)) && comes(p, dialect, keywords_say(values@, modifiers(words@))),
            Err(_) => !keywords_have_meaning(values@, modifiers(words@)),
        },
)]
pub(super) fn searched(
    s: &Session<'_>,
    values: &[Value],
    words: &[Word],
    at: ByteSpan,
) -> Result<Predicate, Cannot> {
    let ms = read_modifiers(words);
    let says = said(&ms);
    if says.exists
        || says.negated
        || says.size.is_some()
        || says.part.is_some()
        || values.is_empty()
    {
        return Err(unsupported("keywords"));
    }
    let groups = patterns(values, words, &ms)?;
    if says.every && groups.len() > 1 {
        let mut all = Vec::with_capacity(groups.len());
        let mut n = 0;
        while n < groups.len() {
            let one = one_of(s, &groups[n], &says, values[n].at);
            all.push(put(s, one, values[n].at));
            n += 1;
        }
        return Ok(Predicate::all(all));
    }
    let mut all = Vec::new();
    for group in groups {
        let mut group = group;
        all.append(&mut group);
    }
    Ok(one_of(s, &all, &says, at))
}
