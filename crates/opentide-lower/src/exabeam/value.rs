//! What one field and one value of a query mean together: the column a name is,
//! the type it has, how a written value is read, and the test they make.
//!
//! Verus: out of scope (rule 4): it is driven from `rowan` trees; what comes out
//! of it is what `crate::seal` lets through

use opentide_exabeam::catalog::{Catalog, FieldKind};
use opentide_exabeam::check::{parse_ip, re2_refusal, unescape};

use crate::form::{Boxed, Choice, Constant, Op, Predicate, Term, Unknown, Why};
use crate::profile::Profile;
use crate::words::{As, Case, Dialect, Elements, Span, Truth, Wildcards, WordPart};

use super::Lowering;

// A special character is one of ASCII that is no letter or digit. The patterns
// name those and not the letters, since RE2 and PCRE differ on what `\w` is
// outside ASCII.

/// Words where `_` and `-` are part of one, as the guide says of a field.
const JOINED: (&str, &str) = (
    "exabeam_joined",
    r"[^\x00-\x2c\x2e\x2f\x3a-\x40\x5b-\x5e\x60\x7b-\x7f]+",
);
/// Words where every special character separates, as the guide's examples have
/// it.
const SPLIT: (&str, &str) = ("exabeam_split", r"[^\x00-\x2f\x3a-\x40\x5b-\x60\x7b-\x7f]+");
/// The words of free text, where `-` separates, if `_` does not.
const UNDERSCORE: (&str, &str) = (
    "exabeam_underscore",
    r"[^\x00-\x2f\x3a-\x40\x5b-\x5e\x60\x7b-\x7f]+",
);

/// What a field holds, as far as a test cares.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Holds {
    Text,
    Number,
    Bool,
    Time,
    Address,
    List,
    Unknown,
}

/// A field as a column of the rows at hand.
#[derive(Debug, Clone)]
pub(super) struct Column {
    pub name: String,
    pub holds: Holds,
    /// Why nobody says what a read of it gives, where that is so.
    pub unsaid: Option<Unknown>,
}

impl Column {
    pub fn new(name: String, holds: Holds) -> Self {
        Self {
            name,
            holds,
            unsaid: None,
        }
    }

    /// A name that the rows at hand may not have. Each has an answer of its
    /// own.
    pub fn unsaid(written: &str, why: &Unknown) -> Self {
        let mut why = why.clone();
        why.id = format!("{}:{}", why.id, written.to_ascii_lowercase());
        Self {
            unsaid: Some(why),
            ..Self::of_event(written)
        }
    }

    pub fn term(&self) -> Term {
        self.unsaid
            .as_ref()
            .map_or_else(|| Term::field(&self.name, None), Term::any)
    }

    /// Whether its values may be of a type that is no text, which a test of
    /// text reads as text.
    fn typed(&self) -> bool {
        matches!(
            self.holds,
            Holds::Number | Holds::Bool | Holds::Address | Holds::Unknown
        )
    }

    /// Its value as text, for a function that takes one.
    fn as_text(&self) -> Term {
        if self.typed() {
            Term::call("cast", vec![self.term()])
                .with("to", "string")
                .with("lists", "each")
        } else {
            self.term()
        }
    }

    /// The column a field of an event is: the catalogue's spelling and type.
    pub fn of_event(written: &str) -> Self {
        let lower = written.to_ascii_lowercase();
        let (name, holds) = match lower.as_str() {
            "approxlogtime" => ("$time".to_owned(), Holds::Time),
            "ingest_time" => ("$arrived".to_owned(), Holds::Time),
            "time" | "raw_log_time" => (lower, Holds::Time),
            _ => match Catalog::cached().field(written) {
                Some(field) => (
                    field.name.clone(),
                    match field.kind() {
                        FieldKind::String => Holds::Text,
                        FieldKind::Number => Holds::Number,
                        FieldKind::Boolean => Holds::Bool,
                        FieldKind::Datetime => Holds::Time,
                        FieldKind::Ip => Holds::Address,
                        FieldKind::Other if field.ty == "array" => Holds::List,
                        FieldKind::Other => Holds::Text,
                    },
                ),
                // "Search supports only custom fields with data type string."
                None if lower.starts_with("c_") => (written.to_owned(), Holds::Text),
                None => (written.to_owned(), Holds::Unknown),
            },
        };
        Self::new(name, holds)
    }
}

/// One character of a written value.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Glyph {
    Plain(char),
    /// `*` or `?` with no backslash.
    Wild(char),
}

/// A value as the query writes it, quoted or bare.
#[derive(Debug, Clone)]
pub(super) struct Scalar {
    pub quoted: bool,
    /// Between the quotes, as written.
    pub body: String,
    glyphs: Vec<Glyph>,
}

impl Scalar {
    pub fn read(token: &str) -> Self {
        let quoted = token.starts_with(['"', '\'']);
        let body = if quoted {
            token.get(1..token.len().saturating_sub(1)).unwrap_or("")
        } else {
            token
        };
        Self {
            quoted,
            body: body.to_owned(),
            glyphs: glyphs(body),
        }
    }

    /// The text it stands for, wildcards as themselves.
    pub fn literal(&self) -> String {
        literal(&self.glyphs)
    }

    fn wild(&self) -> bool {
        self.glyphs.iter().any(|g| matches!(g, Glyph::Wild(_)))
    }

    fn pattern(&self) -> String {
        pattern_of(&self.glyphs)
    }

    fn null(&self) -> bool {
        !self.quoted && self.body.eq_ignore_ascii_case("null")
    }

    /// The keyword between backticks, where the whole value is one.
    fn keyword(&self) -> Option<String> {
        let inner = self.body.strip_prefix('`')?.strip_suffix('`')?;
        (bare_ticks(&self.body) == 2).then(|| literal(&glyphs(inner)))
    }

    /// Whether it has backticks around a part of it. The guide has them around
    /// a whole value only.
    fn part_keyword(&self) -> bool {
        self.quoted && bare_ticks(&self.body) > 0 && self.keyword().is_none()
    }

    /// What stands between slashes, where the whole value does.
    fn slashed(&self) -> Option<&str> {
        let inner = self.body.strip_prefix('/')?.strip_suffix('/')?;
        (!inner.is_empty()).then_some(inner)
    }

    /// The parameter `@name`.
    pub fn param(&self) -> Option<&str> {
        if self.quoted {
            None
        } else {
            self.body.strip_prefix('@')
        }
    }

    fn boolean(&self) -> Option<bool> {
        if self.body.eq_ignore_ascii_case("true") {
            Some(true)
        } else if self.body.eq_ignore_ascii_case("false") {
            Some(false)
        } else {
            None
        }
    }
}

/// How many backticks have no backslash before them.
fn bare_ticks(body: &str) -> usize {
    let mut count = 0;
    let mut chars = body.chars();
    while let Some(c) = chars.next() {
        match c {
            '\\' => {
                chars.next();
            }
            '`' => count += 1,
            _ => {}
        }
    }
    count
}

fn literal(glyphs: &[Glyph]) -> String {
    glyphs
        .iter()
        .map(|g| match *g {
            Glyph::Plain(c) | Glyph::Wild(c) => c,
        })
        .collect()
}

/// A backslash before punctuation gives that character; before a letter or a
/// digit both stay.
fn glyphs(body: &str) -> Vec<Glyph> {
    let mut out = Vec::new();
    let mut chars = body.chars().peekable();
    while let Some(c) = chars.next() {
        match c {
            '\\' => match chars.peek() {
                Some(&next) if next.is_ascii_punctuation() => {
                    out.push(Glyph::Plain(next));
                    chars.next();
                }
                _ => out.push(Glyph::Plain('\\')),
            },
            '*' | '?' => out.push(Glyph::Wild(c)),
            _ => out.push(Glyph::Plain(c)),
        }
    }
    out
}

/// Glyphs as a pattern of a module, where `\` keeps a wildcard from being one.
fn pattern_of(glyphs: &[Glyph]) -> String {
    let mut out = String::new();
    for glyph in glyphs {
        match *glyph {
            Glyph::Wild(c) => out.push(c),
            Glyph::Plain(c) => {
                if matches!(c, '*' | '?' | '\\') {
                    out.push('\\');
                }
                out.push(c);
            }
        }
    }
    out
}

/// The string of a `WLD`: `\\` is a backslash and `\"` a quote. A backslash
/// before `*` or `?` keeps it from being a wildcard where `escapes`, and is
/// else a character before one.
fn wld_tokens(written: &str, escapes: bool) -> Vec<Glyph> {
    let mut out = Vec::new();
    let mut chars = written.chars().peekable();
    while let Some(c) = chars.next() {
        match c {
            '\\' => match chars.peek() {
                Some(&next @ ('\\' | '"' | '\'' | '`')) => {
                    out.push(Glyph::Plain(next));
                    chars.next();
                }
                Some(&next @ ('*' | '?')) if escapes => {
                    out.push(Glyph::Plain(next));
                    chars.next();
                }
                _ => out.push(Glyph::Plain('\\')),
            },
            '*' | '?' => out.push(Glyph::Wild(c)),
            _ => out.push(Glyph::Plain(c)),
        }
    }
    out
}

/// Whether a `WLD` pattern begins and ends with `*`, so that a whole match and
/// a part match are the same.
fn anchored_nowhere(written: &str) -> bool {
    let glyphs = wld_tokens(written, true);
    matches!(glyphs.first(), Some(Glyph::Wild('*')))
        && matches!(glyphs.last(), Some(Glyph::Wild('*')))
        && glyphs == wld_tokens(written, false)
}

/// A number as a query writes one.
pub(super) fn number(text: &str) -> Option<Constant> {
    let digits = text.strip_prefix(['-', '+']).unwrap_or(text);
    if digits.is_empty() || !digits.starts_with(|c: char| c.is_ascii_digit()) {
        return None;
    }
    if let Ok(whole) = text.parse::<i64>() {
        return Some(Constant::Int(whole));
    }
    let real: f64 = text.parse().ok()?;
    real.is_finite().then_some(Constant::Real(real))
}

/// The parameter of a `FOREACH`.
const PARAM: &str = "v";

/// How a test compares, apart from what it compares. Two values tested the
/// same way are one test with two values.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum How {
    /// A loose keyword match; with whether letters are outside ASCII.
    Word(bool),
    /// The whole text, comparing case.
    Exact,
    /// Equal to a number.
    Number,
    /// Equal as a boolean.
    Bool,
    /// Equal as an address.
    Address,
    /// Has the text, comparing case.
    Contains,
}

/// What a field term comes to: a test that others may join, or one that
/// stands alone.
pub(super) enum Leaf {
    Test(How, Term),
    Other(Predicate),
}

/// The words of a text, or of each text of a list.
fn cut(of: Term, word: &str) -> Term {
    Term::call("capture", vec![of])
        .with("pattern", word)
        .with("dialect", "re2")
        .with("case", "exact")
        .with("all", true)
        .with("lists", "each")
}

/// The case a match ignores. How letters outside ASCII fold is not said.
pub(super) fn folding(profile: &Profile, unicode: bool) -> Choice<Case> {
    if unicode {
        Choice::open(&profile.unknown("folding"), Case::Simple, Case::Ascii)
    } else {
        Case::Simple.into()
    }
}

impl Lowering<'_> {
    /// The words of a field.
    fn words(&mut self) -> Choice<&'static str> {
        self.session.tokenizer(JOINED.0, JOINED.1);
        self.session.tokenizer(SPLIT.0, SPLIT.1);
        Choice::open(&self.profile.unknown("field_words"), JOINED.0, SPLIT.0)
    }

    /// The words of free text.
    fn text_words(&mut self) -> Choice<&'static str> {
        self.session.tokenizer(SPLIT.0, SPLIT.1);
        self.session.tokenizer(UNDERSCORE.0, UNDERSCORE.1);
        let why = self.profile.unknown("text_underscore");
        Choice::open(&why, SPLIT.0, UNDERSCORE.0)
    }

    /// A test of a field's text, saying what a list in it does.
    fn tested_text(&self, column: &Column, test: Predicate) -> Predicate {
        let test = if column.typed() {
            test.converted(As::Str)
        } else {
            test
        };
        self.tested(column, test)
    }

    /// A test of a field, saying what a list in it does.
    pub(super) fn tested(&self, column: &Column, test: Predicate) -> Predicate {
        if column.holds == Holds::List {
            let why = self.profile.unknown("list_elements");
            test.elements(Choice::open(&why, Elements::Any, Elements::Whole))
        } else {
            test.elements(Elements::Any)
        }
    }

    /// One test of a column against values that are compared one way.
    pub(super) fn test(&mut self, column: &Column, how: How, values: Vec<Term>) -> Predicate {
        let missing = Truth::False;
        let of = column.term();
        let test = match how {
            How::Word(unicode) => {
                let tokenizer = self.words();
                let case = folding(self.profile, unicode);
                let op = Op::Word(case, tokenizer, WordPart::AllWords);
                let test = Predicate::test(of, op, values, missing);
                return self.tested_text(column, test);
            }
            How::Exact => {
                let test = Predicate::test(of, Op::Eq(Some(Case::Exact.into())), values, missing);
                return self.tested_text(column, test);
            }
            How::Number => Predicate::test(of, Op::Eq(None), values, missing).converted(As::Number),
            How::Bool => Predicate::test(of, Op::Eq(None), values, missing).converted(As::Bool),
            How::Address => Predicate::test(of, Op::Eq(None), values, missing).converted(As::Ip),
            How::Contains => {
                let test = Predicate::test(of, Op::Contains(Case::Exact.into()), values, missing);
                return self.tested_text(column, test);
            }
        };
        self.tested(column, test)
    }

    pub(super) fn leaf(&mut self, column: &Column, leaf: Leaf) -> Predicate {
        match leaf {
            Leaf::Test(how, value) => self.test(column, how, vec![value]),
            Leaf::Other(predicate) => predicate,
        }
    }

    /// A predicate nobody here computes, at a place.
    pub(super) fn unread(
        &self,
        name: &str,
        why: Why,
        args: Vec<crate::form::Argument>,
        at: opentide_core::ByteSpan,
    ) -> Predicate {
        let call =
            Term::boxed(Boxed::new(name, why, args)).at(self.session.place(at), self.session.via());
        Predicate::truth(call)
    }

    /// The box of a term this lowering has no reading of.
    pub(super) fn unread_term(
        &self,
        name: &str,
        why: Why,
        at: opentide_core::ByteSpan,
    ) -> Predicate {
        let written = self.text(at);
        self.unread(
            name,
            why,
            vec![crate::form::Argument::Of(Term::text(written))],
            at,
        )
    }

    /// The value of `@name`, inside the `FOREACH` of that field.
    fn parameter(&self, name: &str) -> Option<Term> {
        self.each
            .as_deref()
            .is_some_and(|each| each.eq_ignore_ascii_case(name))
            .then(|| Term::param(PARAM))
    }

    /// `field == value`: the whole value, comparing case.
    pub(super) fn exactly(
        &mut self,
        column: &Column,
        value: &Scalar,
        at: opentide_core::ByteSpan,
    ) -> Leaf {
        if let Some(name) = value.param() {
            return match self.parameter(name) {
                Some(param) => Leaf::Test(How::Exact, param),
                None => Leaf::Other(self.unread_term("@", Why::Unresolved, at)),
            };
        }
        if value.null() {
            return Leaf::Other(Predicate::not(Predicate::present(column.term())));
        }
        if let Some(keyword) = value.keyword() {
            return Leaf::Test(How::Exact, Term::text(&keyword));
        }
        if value.part_keyword() {
            return Leaf::Other(self.unread_term("`", Why::Unsupported, at));
        }
        let literal = value.literal();
        if column.holds == Holds::Time {
            return Leaf::Other(self.unread_term("time value", Why::Unsupported, at));
        }
        if column.holds == Holds::Bool
            && let Some(of) = value.boolean()
        {
            return Leaf::Test(How::Bool, Term::constant(Constant::Bool(of)));
        }
        if let Some(of) = number(&literal) {
            if column.holds == Holds::Number {
                return Leaf::Test(How::Number, Term::constant(of));
            }
            if column.holds == Holds::Unknown && !value.quoted {
                let why = self.profile.unknown("unquoted_number");
                let text = Term::text(&literal);
                let text = self.test(column, How::Exact, vec![text]);
                let number = self.test(column, How::Number, vec![Term::constant(of)]);
                let (text, number) = (self.placed(text, at), self.placed(number, at));
                return Leaf::Other(Predicate::open(&why, text, number));
            }
        }
        Leaf::Test(How::Exact, Term::text(&literal))
    }

    /// `field:value` and `field=value`: the loose keyword match.
    pub(super) fn loosely(
        &mut self,
        column: &Column,
        value: &Scalar,
        at: opentide_core::ByteSpan,
    ) -> Leaf {
        if let Some(name) = value.param() {
            return match self.parameter(name) {
                Some(param) => Leaf::Test(How::Word(false), param),
                None => Leaf::Other(self.unread_term("@", Why::Unresolved, at)),
            };
        }
        if value.null() {
            return Leaf::Other(Predicate::not(Predicate::present(column.term())));
        }
        if let Some(keyword) = value.keyword() {
            return Leaf::Test(How::Contains, Term::text(&keyword));
        }
        if value.part_keyword() {
            return Leaf::Other(self.unread_term("`", Why::Unsupported, at));
        }
        if let Some(pattern) = value.slashed() {
            let why = self.profile.unknown("slash_value");
            let pattern = pattern.to_owned();
            let word = self.worded(column, value, at);
            let word = self.leaf(column, word);
            let word = self.placed(word, at);
            let regex = self.regex(column, &pattern, None, at);
            let regex = self.placed(regex, at);
            return Leaf::Other(Predicate::open(&why, regex, word));
        }
        self.worded(column, value, at)
    }

    /// A value that is neither null, a keyword nor between slashes.
    fn worded(&mut self, column: &Column, value: &Scalar, at: opentide_core::ByteSpan) -> Leaf {
        let literal = value.literal();
        let unicode = !literal.is_ascii();
        if (column.holds == Holds::Bool || (column.holds == Holds::Unknown && !value.quoted))
            && let Some(of) = value.boolean()
        {
            return Leaf::Test(How::Bool, Term::constant(Constant::Bool(of)));
        }
        if let Some(of) = number(&literal) {
            if column.holds == Holds::Number {
                return Leaf::Test(How::Number, Term::constant(of));
            }
            if !value.quoted && column.holds != Holds::Time {
                return self.either(
                    "unquoted_number",
                    column,
                    (How::Word(false), Term::text(&literal)),
                    (How::Number, Term::constant(of)),
                    at,
                );
            }
        }
        if column.holds == Holds::Time {
            return Leaf::Other(self.unread_term("time value", Why::Unsupported, at));
        }
        if !value.quoted && parse_ip(&literal).is_some() {
            return self.either(
                "unquoted_address",
                column,
                (How::Word(false), Term::text(&literal)),
                (How::Address, Term::constant(Constant::Ip(literal.clone()))),
                at,
            );
        }
        if value.wild() && !(value.quoted && value.body.contains(char::is_whitespace)) {
            return Leaf::Other(self.wildcard(column, value, at));
        }
        if !literal.chars().any(char::is_alphanumeric) {
            let why = self.profile.unknown("no_words");
            let contains = self.test(column, How::Contains, vec![Term::text(&literal)]);
            let contains = self.placed(contains, at);
            let nothing = self.placed(Predicate::literal(Truth::False), at);
            return Leaf::Other(Predicate::open(&why, contains, nothing));
        }
        if !value.quoted {
            return self.either(
                "unquoted_word",
                column,
                (How::Word(unicode), Term::text(&literal)),
                (How::Exact, Term::text(&literal)),
                at,
            );
        }
        Leaf::Test(How::Word(unicode), Term::text(&literal))
    }

    fn either(
        &mut self,
        why: &str,
        column: &Column,
        one: (How, Term),
        other: (How, Term),
        at: opentide_core::ByteSpan,
    ) -> Leaf {
        let why = self.profile.unknown(why);
        let one = self.test(column, one.0, vec![one.1]);
        let other = self.test(column, other.0, vec![other.1]);
        let (one, other) = (self.placed(one, at), self.placed(other, at));
        Leaf::Other(Predicate::open(&why, one, other))
    }

    /// A value with `*` or `?`. It matches a word; where the value has
    /// characters that separate words, the whole value may be meant.
    fn wildcard(
        &mut self,
        column: &Column,
        value: &Scalar,
        at: opentide_core::ByteSpan,
    ) -> Predicate {
        let unicode = !value.body.is_ascii();
        let pattern = value.pattern();
        let has = |separates: fn(char) -> bool| {
            value
                .glyphs
                .iter()
                .any(|g| matches!(*g, Glyph::Plain(c) if separates(c)))
        };
        let split = has(|c| !c.is_alphanumeric());
        let joined = has(|c| !(c.is_alphanumeric() || matches!(c, '_' | '-')));
        let joiners = self.profile.unknown("field_words");
        if !split {
            let of = column.as_text();
            let words = Term::open(&joiners, cut(of.again(), JOINED.1), cut(of, SPLIT.1));
            let test = self.word_glob(words, &pattern, unicode);
            return self.tested(column, test);
        }
        let read = |words: &'static str, separated: bool| {
            let test = self.word_glob(cut(column.as_text(), words), &pattern, unicode);
            let test = self.tested(column, test);
            let test = self.placed(test, at);
            if !separated {
                return test;
            }
            let whole = Predicate::test(
                column.term(),
                Op::Glob(folding(self.profile, unicode), Wildcards::StarMark),
                vec![Term::text(&pattern)],
                Truth::False,
            );
            let whole = self.tested_text(column, whole);
            let whole = self.placed(whole, at);
            let either = Predicate::open(&self.profile.unknown("wildcard_across"), test, whole);
            self.placed(either, at)
        };
        let (as_joined, as_split) = (read(JOINED.1, joined), read(SPLIT.1, true));
        Predicate::open(&joiners, as_joined, as_split)
    }

    /// Whether one of some words matches a pattern.
    fn word_glob(&self, words: Term, pattern: &str, unicode: bool) -> Predicate {
        Predicate::test(
            words,
            Op::Glob(folding(self.profile, unicode), Wildcards::StarMark),
            vec![Term::text(pattern)],
            Truth::False,
        )
    }

    /// `RGX` and `RGXi`: an RE2 pattern somewhere in the value. `case` is
    /// `None` for a pattern between slashes, whose case no page gives.
    pub(super) fn regex(
        &mut self,
        column: &Column,
        written: &str,
        case: Option<Case>,
        at: opentide_core::ByteSpan,
    ) -> Predicate {
        let mut read = patterns(written).into_iter().map(|(pattern, folds)| {
            let case = match case {
                _ if folds => Case::Simple.into(),
                Some(case) => case.into(),
                None => Choice::open(
                    &self.profile.unknown("slash_case"),
                    Case::Simple,
                    Case::Exact,
                ),
            };
            let test = Predicate::test(
                column.term(),
                Op::Regex(case, Dialect::Re2, "", Span::Part),
                vec![Term::text(&pattern)],
                Truth::False,
            );
            self.placed(self.tested_text(column, test), at)
        });
        match (read.next(), read.next()) {
            (Some(one), Some(other)) => {
                Predicate::open(&self.profile.unknown("regex_backslash"), one, other)
            }
            (Some(one), None) => one,
            _ => self.unread_term("RGX", Why::Unsupported, at),
        }
    }

    /// `WLD` and `WLDi`: a pattern of `*` and `?`, which may be meant for the
    /// whole value or for a part of it. `written` is the string's body.
    pub(super) fn wld(
        &mut self,
        column: &Column,
        written: &str,
        case: Case,
        at: opentide_core::ByteSpan,
    ) -> Predicate {
        let case = |lowering: &Self| {
            if written.is_ascii() || matches!(case, Case::Exact) {
                case.into()
            } else {
                folding(lowering.profile, true)
            }
        };
        let glob = |pattern: Term, case| {
            Predicate::test(
                column.term(),
                Op::Glob(case, Wildcards::StarMark),
                vec![pattern],
                Truth::False,
            )
        };
        let whole = glob(self.wld_pattern(written, false), case(self));
        let whole = self.tested_text(column, whole);
        if anchored_nowhere(written) {
            return whole;
        }
        let why = self.profile.unknown("wld_anchor");
        let part = glob(self.wld_pattern(written, true), case(self));
        let part = self.tested_text(column, part);
        let (whole, part) = (self.placed(whole, at), self.placed(part, at));
        Predicate::open(&why, whole, part)
    }

    /// The pattern of a `WLD` as a module's, with `*` around it for a part
    /// match. A backslash before `*` or `?` may escape it or stand for itself.
    fn wld_pattern(&self, written: &str, part: bool) -> Term {
        let made = |escapes: bool| {
            let mut out = wld_tokens(written, escapes);
            if part {
                if !matches!(out.first(), Some(Glyph::Wild('*'))) {
                    out.insert(0, Glyph::Wild('*'));
                }
                if !matches!(out.last(), Some(Glyph::Wild('*'))) {
                    out.push(Glyph::Wild('*'));
                }
            }
            Term::text(&pattern_of(&out))
        };
        if wld_tokens(written, true) == wld_tokens(written, false) {
            made(false)
        } else {
            let why = self.profile.unknown("wildcard_escape");
            Term::open(&why, made(true), made(false))
        }
    }

    /// Free text: a test of every value of the event.
    pub(super) fn free_text(&mut self, token: &str, at: opentide_core::ByteSpan) -> Predicate {
        let value = Scalar::read(token);
        let test = |of: Term, op: Op, value: &str| {
            Predicate::test(of, op, vec![Term::text(value)], Truth::False).elements(Elements::Any)
        };
        if let Some(keyword) = value.keyword() {
            return test(Term::row(), Op::Contains(Case::Exact.into()), &keyword)
                .converted(As::Str);
        }
        let literal = value.literal();
        let unicode = !literal.is_ascii();
        // The words may be in different values: join them into one text.
        let all = || Term::call("join", vec![Term::row(), Term::text(" ")]);
        if value.wild() && !(value.quoted && value.body.contains(char::is_whitespace)) {
            if value.body == "*" {
                return self.unread_term("*", Why::Unsupported, at);
            }
            let why = self.profile.unknown("text_underscore");
            let words = Term::open(
                &why,
                cut(Term::row(), SPLIT.1),
                cut(Term::row(), UNDERSCORE.1),
            );
            let test = self.word_glob(words, &value.pattern(), unicode);
            return test.elements(Elements::Any);
        }
        if value.part_keyword() {
            return self.unread_term("`", Why::Unsupported, at);
        }
        if !literal.chars().any(char::is_alphanumeric) {
            let why = self.profile.unknown("no_words");
            let contains =
                test(Term::row(), Op::Contains(Case::Exact.into()), &literal).converted(As::Str);
            let contains = self.placed(contains, at);
            let nothing = self.placed(Predicate::literal(Truth::False), at);
            return Predicate::open(&why, contains, nothing);
        }
        let tokenizer = self.text_words();
        let case = folding(self.profile, unicode);
        test(
            all(),
            Op::Word(case, tokenizer, WordPart::AllWords),
            &literal,
        )
    }
}

/// The patterns RE2 may be given for a written one, each with whether it begins
/// with `(?i)`, which is then left out. `\\\\` is one backslash once the query's
/// string is read, and nobody says whether RE2 is given the string before or
/// after that. A reading that RE2 refuses is none.
pub(super) fn patterns(written: &str) -> Vec<(String, bool)> {
    let read = unescape(written);
    let mut out = vec![read];
    if written.contains(r"\\") {
        out.push(written.to_owned());
    }
    out.into_iter()
        .filter(|pattern| re2_refusal(pattern).is_none())
        .map(|pattern| match pattern.strip_prefix("(?i)") {
            Some(rest) => (rest.to_owned(), true),
            None => (pattern, false),
        })
        .collect()
}
