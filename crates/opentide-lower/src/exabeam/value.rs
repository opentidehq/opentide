//! What one field and one value of a query mean together: the column a name is,
//! the type it has, how a written value is read, and the test they make.
//!
//! Verus: out of scope (rule 4): it is driven from `rowan` trees; what comes out
//! of it is what `crate::seal` lets through

use opentide_exabeam::catalog::{Catalog, FieldKind};
use opentide_exabeam::check::{parse_ip, re2_refusal, unescape};

use crate::form::{Boxed, Constant, Op, Predicate, Term, Why};
use crate::profile::Profile;
use crate::words::{As, Case, Dialect, Elements, Span, Truth, Wildcards, WordPart};

use super::Lowering;

/// The words of a field: runs of letters, digits, `_` and `-`.
const WORDS: (&str, &str) = ("exabeam", "[A-Za-z0-9_-]+");
/// The same, taking letters outside ASCII as letters.
const WORDS_UNICODE: (&str, &str) = ("exabeam_unicode", r"[\w-]+");
/// The words of free text, where `_` separates.
const TEXT: (&str, &str) = ("exabeam_text", "[A-Za-z0-9]+");
/// The words of free text, where `_` does not.
const TEXT_UNDERSCORE: (&str, &str) = ("exabeam_text_underscore", "[A-Za-z0-9_]+");
/// The words of free text with letters outside ASCII.
const TEXT_UNICODE: (&str, &str) = ("exabeam_text_unicode", r"[^\W_]+");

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
}

impl Column {
    pub fn term(&self) -> Term {
        Term::field(&self.name, None)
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
                None => (written.to_owned(), Holds::Unknown),
            },
        };
        Self { name, holds }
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
        Some(literal(&glyphs(inner)))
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

/// The case a match ignores. How letters outside ASCII fold is not said.
pub(super) fn folding(profile: &Profile, unicode: bool) -> crate::form::Choice<Case> {
    if unicode {
        crate::form::Choice::open(&profile.unknown("folding"), Case::Simple, Case::Ascii)
    } else {
        Case::Simple.into()
    }
}

impl Lowering<'_> {
    fn words(&mut self, unicode: bool) -> crate::form::Choice<&'static str> {
        self.session.tokenizer(WORDS.0, WORDS.1);
        if unicode {
            self.session.tokenizer(WORDS_UNICODE.0, WORDS_UNICODE.1);
            let why = self.profile.unknown("unicode_words");
            crate::form::Choice::open(&why, WORDS.0, WORDS_UNICODE.0)
        } else {
            WORDS.0.into()
        }
    }

    /// The words of free text.
    fn text_words(&mut self, unicode: bool) -> crate::form::Choice<&'static str> {
        self.session.tokenizer(TEXT.0, TEXT.1);
        if unicode {
            self.session.tokenizer(TEXT_UNICODE.0, TEXT_UNICODE.1);
            let why = self.profile.unknown("unicode_words");
            crate::form::Choice::open(&why, TEXT.0, TEXT_UNICODE.0)
        } else {
            self.session.tokenizer(TEXT_UNDERSCORE.0, TEXT_UNDERSCORE.1);
            let why = self.profile.unknown("text_underscore");
            crate::form::Choice::open(&why, TEXT.0, TEXT_UNDERSCORE.0)
        }
    }

    /// A test of a field, saying what a list in it does.
    pub(super) fn tested(&self, column: &Column, test: Predicate) -> Predicate {
        if column.holds == Holds::List {
            let why = self.profile.unknown("list_elements");
            test.elements(crate::form::Choice::open(
                &why,
                Elements::Any,
                Elements::Whole,
            ))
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
                let tokenizer = self.words(unicode);
                let case = folding(self.profile, unicode);
                let op = Op::Word(case, tokenizer, WordPart::AllWords);
                Predicate::test(of, op, values, missing)
            }
            How::Exact => Predicate::test(of, Op::Eq(Some(Case::Exact.into())), values, missing),
            How::Number => Predicate::test(of, Op::Eq(None), values, missing).converted(As::Number),
            How::Bool => Predicate::test(of, Op::Eq(None), values, missing).converted(As::Bool),
            How::Address => Predicate::test(of, Op::Eq(None), values, missing).converted(As::Ip),
            How::Contains => Predicate::test(of, Op::Contains(Case::Exact.into()), values, missing),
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
        if let Some(pattern) = value.slashed() {
            let why = self.profile.unknown("slash_value");
            let pattern = pattern.to_owned();
            let word = self.worded(column, value, at);
            let word = self.leaf(column, word);
            let word = self.placed(word, at);
            let regex = self.regex(column, &pattern, Case::Simple, at);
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
        if !literal
            .chars()
            .any(|c| c.is_alphanumeric() || c == '_' || c == '-')
        {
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
        let words = self.word_glob(column.term(), &value.pattern(), unicode);
        let words = self.tested(column, words);
        let separated = value.glyphs.iter().any(|g| match *g {
            Glyph::Plain(c) => !(c.is_alphanumeric() || c == '_' || c == '-'),
            Glyph::Wild(_) => false,
        });
        if !separated {
            return words;
        }
        let why = self.profile.unknown("wildcard_across");
        let whole = Predicate::test(
            column.term(),
            Op::Glob(folding(self.profile, unicode), Wildcards::StarMark),
            vec![Term::text(&value.pattern())],
            Truth::False,
        );
        let whole = self.tested(column, whole);
        let (words, whole) = (self.placed(words, at), self.placed(whole, at));
        Predicate::open(&why, words, whole)
    }

    /// Whether one of a text's words matches a pattern.
    fn word_glob(&mut self, of: Term, pattern: &str, unicode: bool) -> Predicate {
        let words: crate::form::Choice<&'static str> = if unicode {
            let why = self.profile.unknown("unicode_words");
            crate::form::Choice::open(&why, WORDS.1, WORDS_UNICODE.1)
        } else {
            WORDS.1.into()
        };
        let cut = Term::call("capture", vec![of])
            .with("pattern", words)
            .with("dialect", "re2")
            .with("case", "exact")
            .with("all", true)
            .with("lists", "each");
        Predicate::test(
            cut,
            Op::Glob(folding(self.profile, unicode), Wildcards::StarMark),
            vec![Term::text(pattern)],
            Truth::False,
        )
    }

    /// `RGX` and `RGXi`: an RE2 pattern somewhere in the value.
    pub(super) fn regex(
        &mut self,
        column: &Column,
        pattern: &str,
        case: Case,
        at: opentide_core::ByteSpan,
    ) -> Predicate {
        let Some((pattern, case)) = re2(pattern, case) else {
            return self.unread_term("RGX", Why::Unsupported, at);
        };
        let test = Predicate::test(
            column.term(),
            Op::Regex(case.into(), Dialect::Re2, "", Span::Part),
            vec![Term::text(&pattern)],
            Truth::False,
        );
        let test = match column.holds {
            Holds::Number | Holds::Bool => test.converted(As::Str),
            _ => test,
        };
        self.tested(column, test)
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
        let whole = self.tested(column, whole);
        if anchored_nowhere(written) {
            return whole;
        }
        let why = self.profile.unknown("wld_anchor");
        let part = glob(self.wld_pattern(written, true), case(self));
        let part = self.tested(column, part);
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
            return test(Term::row(), Op::Contains(Case::Exact.into()), &keyword);
        }
        let literal = value.literal();
        let unicode = !literal.is_ascii();
        // The words may be in different values: join them into one text.
        let all = || Term::call("join", vec![Term::row(), Term::text(" ")]);
        if value.wild() && !(value.quoted && value.body.contains(char::is_whitespace)) {
            if value.body == "*" {
                return self.unread_term("*", Why::Unsupported, at);
            }
            let words = self.word_glob(Term::row(), &value.pattern(), unicode);
            return words.elements(Elements::Any);
        }
        if !literal.chars().any(char::is_alphanumeric) {
            let why = self.profile.unknown("no_words");
            let contains = test(Term::row(), Op::Contains(Case::Exact.into()), &literal);
            let contains = self.placed(contains, at);
            let nothing = self.placed(Predicate::literal(Truth::False), at);
            return Predicate::open(&why, contains, nothing);
        }
        let tokenizer = self.text_words(unicode);
        let case = folding(self.profile, unicode);
        test(
            all(),
            Op::Word(case, tokenizer, WordPart::AllWords),
            &literal,
        )
    }

    /// A free term that is a function: `RGX("…")`, `WLD("…")`.
    pub(super) fn free_call(
        &mut self,
        name: &str,
        argument: &str,
        at: opentide_core::ByteSpan,
    ) -> Predicate {
        let case = if name.ends_with(['i', 'I']) {
            Case::Simple
        } else {
            Case::Exact
        };
        if name.eq_ignore_ascii_case("rgx") || name.eq_ignore_ascii_case("rgxi") {
            let Some((pattern, case)) = re2(argument, case) else {
                return self.unread_term("RGX", Why::Unsupported, at);
            };
            return Predicate::test(
                Term::row(),
                Op::Regex(case.into(), Dialect::Re2, "", Span::Part),
                vec![Term::text(&pattern)],
                Truth::False,
            )
            .elements(Elements::Any);
        }
        let why = self.profile.unknown("wld_anchor");
        let case = || {
            if argument.is_ascii() || matches!(case, Case::Exact) {
                case.into()
            } else {
                folding(self.profile, true)
            }
        };
        let glob = |of: Term, values: Term| {
            Predicate::test(
                of,
                Op::Glob(case(), Wildcards::StarMark),
                vec![values],
                Truth::False,
            )
            .elements(Elements::Any)
        };
        let anywhere = glob(Term::row(), self.wld_pattern(argument, true));
        let cut = Term::call("capture", vec![Term::row()])
            .with("pattern", TEXT.1)
            .with("dialect", "re2")
            .with("case", "exact")
            .with("all", true)
            .with("lists", "each");
        let word = glob(cut, self.wld_pattern(argument, false));
        let (anywhere, word) = (self.placed(anywhere, at), self.placed(word, at));
        Predicate::open(&why, anywhere, word)
    }
}

/// A pattern as RE2 reads it, with its leading `(?i)` as the case it asks for;
/// `None` where RE2 refuses it.
fn re2(written: &str, case: Case) -> Option<(String, Case)> {
    let pattern = unescape(written);
    let (pattern, case) = match pattern.strip_prefix("(?i)") {
        Some(rest) => (rest.to_owned(), Case::Simple),
        None => (pattern, case),
    };
    re2_refusal(&pattern).is_none().then_some((pattern, case))
}
