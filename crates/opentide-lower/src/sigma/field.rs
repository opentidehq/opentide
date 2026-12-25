//! An entry of a search, `Image|endswith: ['\a.exe', '\b.exe']`, as a predicate, and a list of
//! keywords.
//!
//! The modifiers are read in the order written, each over the values that the ones before it made;
//! then one test is made of the values that one operator can compare, and one for each other kind.
//!
//! Verus: out of scope (rule 5): it mirrors the specification's modifiers and the profile's rows

use opentide_core::ByteSpan;
use opentide_sigma::Dialect as Taxonomy;
use opentide_sigma::rule::{Field, Scalar, Value};

use super::value::{Encoding, Pattern, Shape, base64, base64_offsets, bytes};
use crate::form::{
    Argument, Boxed, Choice, Constant, Json, Op, Predicate, Term, Value as _, Why, list, object,
    text,
};
use crate::profile::{Lowers, Profile};
use crate::session::Session;
use crate::words::{As, Case, Dialect, Elements, Span, Truth, Wildcards, WordPart};

/// A part that has no lowering: the name of its box, and why.
pub(super) struct Cannot(pub(super) String, pub(super) Why);

type Read<T> = Result<T, Cannot>;

/// One of several values, by an open value's name.
pub(super) fn open(profile: &Profile, name: &str, candidates: Vec<Json>) -> Json {
    let why = profile.unknown(name);
    object(vec![
        ("open", list(candidates)),
        ("id", text(&why.id)),
        ("reason", text(&why.reason)),
    ])
}

/// A regular expression.
#[derive(Debug, Clone, PartialEq, Eq)]
struct Regex {
    pattern: String,
    any_case: bool,
    /// `m`, `s` and `x`, each there or not.
    flags: [bool; 3],
    /// Whether the rule itself says which part of the field it matches.
    anchored: bool,
}

/// A value, as far as the modifiers have made it.
#[derive(Debug, Clone, PartialEq)]
enum Made {
    Null,
    Number(Scalar),
    Text(Pattern, Option<Encoding>),
    Regex(Regex),
    /// Another field, and whether anything may stand before and after its value.
    Field(String, bool, bool),
    Network(String),
}

/// What a value was made into, and what else it may be.
struct Values {
    at: ByteSpan,
    /// What pySigma makes of it.
    one: Vec<Made>,
    /// What the specification says of `windash`, where that is another thing.
    other: Option<Vec<Made>>,
}

/// A comparison of size.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Size {
    Lt,
    Le,
    Gt,
    Ge,
}

impl Size {
    fn op(self) -> Op {
        match self {
            Self::Lt => Op::Lt,
            Self::Le => Op::Le,
            Self::Gt => Op::Gt,
            Self::Ge => Op::Ge,
        }
    }
}

/// What the modifiers say besides what they make of the values.
#[derive(Default)]
#[expect(
    clippy::struct_excessive_bools,
    reason = "each is a modifier that is there or not"
)]
struct Says {
    every: bool,
    negated: bool,
    cased: bool,
    exists: bool,
    size: Option<Size>,
    /// The part of a date that is compared.
    part: Option<&'static str>,
    /// Every dash of the values is a `-`, and the field's have to be too.
    one_dash: bool,
    /// A keyword may be a part of a word.
    contains: bool,
}

/// The name a flag of a regular expression also has.
fn flag(name: &str) -> &str {
    match name {
        "ignorecase" => "i",
        "multiline" => "m",
        "dotall" => "s",
        other => other,
    }
}

fn unsupported(name: &str) -> Cannot {
    Cannot(name.to_owned(), Why::Unsupported)
}

fn first(value: &Value) -> Read<Made> {
    match &value.of {
        Scalar::Null => Ok(Made::Null),
        Scalar::Bool(b) => Ok(Made::Text(
            Pattern::plain(if *b { "true" } else { "false" }),
            None,
        )),
        Scalar::Int(_) | Scalar::Real(_) => Ok(Made::Number(value.of.clone())),
        Scalar::Text(text) => Ok(Made::Text(Pattern::read(text), None)),
        Scalar::Unread => Err(unsupported("value")),
    }
}

fn read(field: &Field) -> Read<(Vec<Values>, Says)> {
    let mut says = Says::default();
    let mut values = Vec::with_capacity(field.values.len());
    for value in &field.values {
        values.push(Values {
            at: value.at,
            one: vec![first(value)?],
            other: None,
        });
    }
    // Every permutation of a value's dashes is a value of its own only where something encodes it.
    let encoded = field
        .modifiers
        .iter()
        .any(|m| matches!(m.text.as_str(), "base64" | "base64offset"));
    for modifier in &field.modifiers {
        let name = modifier.text.as_str();
        match name {
            "all" => says.every = true,
            "neq" => says.negated = true,
            "cased" => says.cased = true,
            "exists" => says.exists = true,
            "lt" => says.size = Some(Size::Lt),
            "lte" => says.size = Some(Size::Le),
            "gt" => says.size = Some(Size::Gt),
            "gte" => says.size = Some(Size::Ge),
            "minute" => says.part = Some("minute"),
            "hour" => says.part = Some("hour"),
            "day" => says.part = Some("day"),
            "month" => says.part = Some("month"),
            "year" => says.part = Some("year"),
            "windash" => {
                says.one_dash = !encoded && dashes(&values)?;
                for value in &mut values {
                    windash(value, encoded, says.one_dash)?;
                }
            }
            "re" => {
                for (value, written) in values.iter_mut().zip(&field.values) {
                    let Scalar::Text(pattern) = &written.of else {
                        return Err(unsupported(name));
                    };
                    value.one = vec![Made::Regex(regex(pattern))];
                }
            }
            _ => {
                says.contains |= name == "contains";
                for value in &mut values {
                    value.one = each(std::mem::take(&mut value.one), name)?;
                    if let Some(other) = value.other.take() {
                        value.other = Some(each(other, name)?);
                    }
                }
            }
        }
    }
    for value in &mut values {
        value.one = plain(std::mem::take(&mut value.one))?;
        if let Some(other) = value.other.take() {
            value.other = Some(plain(other)?);
        }
    }
    Ok((values, says))
}

/// A pattern whose leading `(?i)` and the like are flags of their own.
fn regex(written: &str) -> Regex {
    let mut of = Regex {
        pattern: written.to_owned(),
        any_case: false,
        flags: [false; 3],
        anchored: false,
    };
    while let Some((flags, rest)) = of
        .pattern
        .strip_prefix("(?")
        .and_then(|rest| rest.split_once(')'))
        .filter(|(flags, _)| !flags.is_empty() && flags.chars().all(|c| "imsx".contains(c)))
    {
        of.any_case |= flags.contains('i');
        for (set, c) in of.flags.iter_mut().zip(['m', 's', 'x']) {
            *set |= flags.contains(c);
        }
        of.pattern = rest.to_owned();
    }
    of
}

/// Whether some value has a dash that pySigma leaves alone.
fn dashes(values: &[Values]) -> Read<bool> {
    let mut any = false;
    for value in values {
        for made in &value.one {
            let Made::Text(pattern, None) = made else {
                return Err(unsupported("windash"));
            };
            any |= !same_dashes(pattern);
        }
    }
    Ok(any)
}

/// Whether pySigma's values are all that the specification has.
fn same_dashes(pattern: &Pattern) -> bool {
    pattern.windash(false).is_some_and(|made| {
        u32::try_from(pattern.dashes())
            .ok()
            .and_then(|n| 5_usize.checked_pow(n))
            .is_some_and(|all| made.len() == all)
    })
}

fn windash(value: &mut Values, encoded: bool, one_dash: bool) -> Read<()> {
    let mut one = Some(Vec::new());
    let mut other = Vec::new();
    let mut differs = one_dash;
    for made in std::mem::take(&mut value.one) {
        let Made::Text(pattern, None) = made else {
            return Err(unsupported("windash"));
        };
        let text = |of: Pattern| Made::Text(of, None);
        let made = pattern.windash(false);
        if one_dash {
            other.push(text(pattern.one_dash()));
        } else {
            let all = if encoded {
                pattern.windash(true)
            } else {
                made.clone()
            };
            differs |= all != made;
            other.extend(
                all.ok_or_else(|| unsupported("windash"))?
                    .into_iter()
                    .map(text),
            );
        }
        // What pySigma refuses has only the specification's reading.
        one = one.zip(made).map(|(mut one, made)| {
            one.extend(made.into_iter().map(text));
            one
        });
    }
    value.one = one.unwrap_or_default();
    value.other = differs.then_some(other);
    Ok(())
}

/// What a modifier makes of each value.
fn each(values: Vec<Made>, name: &str) -> Read<Vec<Made>> {
    let mut out = Vec::with_capacity(values.len());
    for made in values {
        match (made, name) {
            (Made::Text(p, None), "contains") => {
                out.push(Made::Text(p.open_start().open_end(), None));
            }
            (Made::Text(p, None), "startswith") => out.push(Made::Text(p.open_end(), None)),
            (Made::Text(p, None), "endswith") => out.push(Made::Text(p.open_start(), None)),
            // A text that is UTF-16 stays one: only its ends are open.
            (Made::Text(p, Some(e)), "contains" | "startswith" | "endswith") => {
                let Some(p) = wide(&p, e) else {
                    return Err(unsupported(name));
                };
                out.extend(each(vec![Made::Text(p, None)], name)?);
            }
            (Made::Field(of, start, end), "contains" | "startswith" | "endswith") => out.push(
                Made::Field(of, start || name != "startswith", end || name != "endswith"),
            ),
            (Made::Regex(mut of), "contains" | "startswith" | "endswith") => {
                let close = if of.flags[2] { "\n)" } else { ")" };
                let (start, end) = match name {
                    "startswith" => (r"\A(?:", String::new()),
                    "endswith" => ("(?:", r"\z".to_owned()),
                    _ => ("", String::new()),
                };
                if !start.is_empty() {
                    of.pattern = format!("{start}{}{close}{end}", of.pattern);
                }
                of.anchored = true;
                out.push(Made::Regex(of));
            }
            (Made::Regex(mut of), "i" | "m" | "s" | "ignorecase" | "multiline" | "dotall") => {
                match flag(name) {
                    "i" => of.any_case = true,
                    "m" => of.flags[0] = true,
                    _ => of.flags[1] = true,
                }
                out.push(Made::Regex(of));
            }
            (Made::Text(p, None), "utf16le" | "wide" | "utf16be" | "utf16") => {
                let encoding = match name {
                    "utf16be" => Encoding::BigEndian,
                    "utf16" => Encoding::Marked,
                    _ => Encoding::LittleEndian,
                };
                out.push(Made::Text(p, Some(encoding)));
            }
            (Made::Text(p, e), "base64" | "base64offset") => {
                let Some(text) = p.as_plain() else {
                    return Err(unsupported(name));
                };
                let of = bytes(text, e);
                if name == "base64" {
                    out.push(Made::Text(Pattern::plain(&base64(&of)), None));
                } else {
                    let all = base64_offsets(&of);
                    out.extend(all.iter().map(|t| Made::Text(Pattern::plain(t), None)));
                }
            }
            (Made::Text(p, None), "cidr") => match p.as_plain() {
                Some(network) => out.push(Made::Network(network.to_owned())),
                None => return Err(unsupported(name)),
            },
            (Made::Text(p, None), "fieldref") => match p.as_plain() {
                Some(field) if !field.is_empty() => {
                    out.push(Made::Field(field.to_owned(), false, false));
                }
                _ => return Err(unsupported(name)),
            },
            (made, "expand") => {
                let has = match &made {
                    Made::Text(p, _) => placeholder(&p.glob()),
                    Made::Regex(of) => placeholder(&of.pattern),
                    _ => false,
                };
                if has {
                    return Err(Cannot(name.to_owned(), Why::Unresolved));
                }
                out.push(made);
            }
            _ => return Err(unsupported(name)),
        }
    }
    Ok(out)
}

/// Whether a text has a `%name%`.
fn placeholder(text: &str) -> bool {
    let mut inside = text.split('%').skip(1).peekable();
    while let Some(name) = inside.next() {
        if inside.peek().is_some() && !name.is_empty() && !name.contains('\\') {
            return true;
        }
    }
    false
}

fn wide(pattern: &Pattern, encoding: Encoding) -> Option<Pattern> {
    match encoding {
        Encoding::Marked => None,
        other => pattern.wide(other == Encoding::BigEndian),
    }
}

/// The values when no modifier is left: a text that is still to be encoded has its bytes read as
/// characters.
fn plain(values: Vec<Made>) -> Read<Vec<Made>> {
    values
        .into_iter()
        .map(|made| match made {
            Made::Text(p, Some(encoding)) => wide(&p, encoding)
                .map(|p| Made::Text(p, None))
                .ok_or_else(|| unsupported("utf16")),
            other => Ok(other),
        })
        .collect()
}

/// Makes predicates of entries.
pub(super) struct Tests<'s, 'q> {
    pub(super) session: &'s Session<'q>,
    pub(super) dialect: Taxonomy,
}

impl Tests<'_, '_> {
    fn profile(&self) -> &'static Profile {
        self.session.profile
    }

    pub(super) fn put(&self, of: Predicate, at: ByteSpan) -> Predicate {
        of.at(self.session.place(at), self.session.via())
    }

    /// A part that is not lowered.
    pub(super) fn cannot(&self, what: Cannot, args: Vec<Argument>, at: ByteSpan) -> Predicate {
        let Cannot(name, why) = what;
        let made = match self.profile().row("modifier", &name).map(|row| &row.lowers) {
            Some(Lowers::Box(signature)) => signature.of(&name, args),
            _ => Boxed::new(&name, why, args),
        };
        let term = Term::boxed(made).at(self.session.place(at), self.session.via());
        self.put(Predicate::truth(term), at)
    }

    /// An entry of a map.
    pub(super) fn field(&self, field: &Field) -> Predicate {
        let made = if field.fault.is_some() {
            Err(fault(field))
        } else if let Some(name) = &field.name {
            read(field).and_then(|(values, says)| self.compare(&name.text, field, &values, &says))
        } else {
            read(field).and_then(|(values, says)| self.keywords(&values, &says, field.at))
        };
        made.map_or_else(
            |cannot| {
                let mut args = match &field.name {
                    Some(name) => vec![Argument::Of(Term::field(&name.text, None))],
                    None => vec![Argument::Row],
                };
                args.extend(
                    field
                        .values
                        .iter()
                        .filter_map(|v| constant(&v.of))
                        .map(Argument::Of),
                );
                self.cannot(cannot, args, field.at)
            },
            |made| self.put(made, field.at),
        )
    }

    /// A list of keywords without a key.
    pub(super) fn plain_keywords(&self, values: &[Value], at: ByteSpan) -> Predicate {
        let made: Read<Vec<Values>> = values
            .iter()
            .map(|value| {
                Ok(Values {
                    at: value.at,
                    one: vec![first(value)?],
                    other: None,
                })
            })
            .collect();
        match made.and_then(|values| self.keywords(&values, &Says::default(), at)) {
            Ok(of) => self.put(of, at),
            Err(cannot) => {
                let constants = values
                    .iter()
                    .filter_map(|v| constant(&v.of))
                    .map(Argument::Of);
                let args = std::iter::once(Argument::Row).chain(constants).collect();
                self.cannot(cannot, args, at)
            }
        }
    }

    fn compare(
        &self,
        name: &str,
        field: &Field,
        values: &[Values],
        says: &Says,
    ) -> Read<Predicate> {
        let subject = || Term::field(name, None);
        if says.exists {
            let [
                Value {
                    of: Scalar::Bool(is),
                    ..
                },
            ] = field.values.as_slice()
            else {
                return Err(unsupported("exists"));
            };
            let there = Predicate::present(subject());
            return Ok(if *is == says.negated {
                Predicate::not(there)
            } else {
                there
            });
        }
        if values.is_empty() {
            return Err(unsupported("value"));
        }
        if says.every && values.len() > 1 {
            let of = values
                .iter()
                .map(|value| {
                    let made = self.either(&subject, std::slice::from_ref(value), says, false)?;
                    Ok(self.put(made, value.at))
                })
                .collect::<Read<Vec<Predicate>>>()?;
            let all = self.put(Predicate::all(of), field.at);
            return Ok(if says.negated {
                Predicate::not(all)
            } else {
                all
            });
        }
        self.either(&subject, values, says, says.negated)
    }

    /// One of some values, for each way to read `windash`.
    fn either(
        &self,
        subject: &dyn Fn() -> Term,
        values: &[Values],
        says: &Says,
        negated: bool,
    ) -> Read<Predicate> {
        let one: Vec<&Made> = values.iter().flat_map(|v| &v.one).collect();
        if values.iter().all(|v| v.other.is_none()) {
            return self.any(subject, &one, says, negated);
        }
        let other: Vec<&Made> = values
            .iter()
            .flat_map(|v| v.other.as_ref().unwrap_or(&v.one))
            .collect();
        let dashed = || {
            if says.one_dash {
                ["/", "\u{2013}", "\u{2014}", "\u{2015}"]
                    .iter()
                    .fold(subject(), |of, dash| {
                        Term::call("replace", vec![of, Term::text(dash), Term::text("-")])
                    })
            } else {
                subject()
            }
        };
        let second = self.any(&dashed, &other, says, negated)?;
        // pySigma refuses a value with too many dashes, so then there is one reading.
        if values.iter().any(|v| v.one.is_empty()) {
            return Ok(second);
        }
        let first = self.any(subject, &one, says, negated)?;
        Ok(Predicate::open(
            &self.profile().unknown("windash"),
            first,
            second,
        ))
    }

    /// One of some values: a test for all that one operator compares, and one for each other kind.
    fn any(
        &self,
        subject: &dyn Fn() -> Term,
        values: &[&Made],
        says: &Says,
        negated: bool,
    ) -> Read<Predicate> {
        let mut texts: Vec<&Made> = Vec::new();
        let mut regexes: Vec<Vec<&Regex>> = Vec::new();
        let mut fields: Vec<((bool, bool), Vec<Term>)> = Vec::new();
        let mut networks = Vec::new();
        let (mut null, mut empty) = (false, false);
        for made in values {
            match made {
                Made::Null => null = true,
                Made::Text(p, _) if p.is_empty() => empty = true,
                Made::Text(..) | Made::Number(_) => texts.push(made),
                Made::Regex(of) => {
                    let same = |g: &&mut Vec<&Regex>| {
                        g.first().is_some_and(|r| {
                            (r.any_case, r.flags, r.anchored)
                                == (of.any_case, of.flags, of.anchored)
                        })
                    };
                    match regexes.iter_mut().find(same) {
                        Some(group) => group.push(of),
                        None => regexes.push(vec![of]),
                    }
                }
                Made::Field(of, start, end) => {
                    let term = Term::field(of, None);
                    match fields.iter_mut().find(|(ends, _)| *ends == (*start, *end)) {
                        Some((_, group)) => group.push(term),
                        None => fields.push(((*start, *end), vec![term])),
                    }
                }
                Made::Network(of) => networks.push(Term::text(of)),
            }
        }
        let kinds = usize::from(null)
            + usize::from(empty)
            + usize::from(!texts.is_empty())
            + usize::from(!networks.is_empty())
            + regexes.len()
            + fields.len();
        // The one test there is says itself that it is negated.
        let swap = negated && kinds == 1 && !null && !empty;
        let mut all = Vec::with_capacity(kinds);
        if says.size.is_some() || says.part.is_some() {
            if texts.len() != values.len() {
                return Err(unsupported("value"));
            }
            all.push(self.size(subject(), &texts, says, swap)?);
        } else if !texts.is_empty() {
            all.push(self.text(subject(), &texts, says, swap));
        }
        for group in &regexes {
            all.push(self.regex(subject(), group, swap));
        }
        for ((start, end), group) in fields {
            all.push(self.fields(subject, (start, end), &group, says, swap));
        }
        if !networks.is_empty() {
            all.push(self.test(subject(), Op::Cidr, networks, swap));
        }
        if empty {
            let there = self
                .test(subject(), Op::Eq(None), vec![Term::text("")], false)
                .converted(As::Str);
            let why = self.profile().unknown("empty");
            all.push(Predicate::open(&why, there, self.absent_or_empty(subject)));
        }
        if null {
            let absent = Predicate::not(Predicate::present(subject()));
            let why = self.profile().unknown("null");
            all.push(Predicate::open(&why, absent, self.absent_or_empty(subject)));
        }
        let made = if all.len() == 1 {
            all.pop().unwrap_or_else(|| Predicate::some_of(Vec::new()))
        } else {
            Predicate::some_of(all)
        };
        Ok(if negated && !swap {
            Predicate::not(made)
        } else {
            made
        })
    }

    fn absent_or_empty(&self, subject: &dyn Fn() -> Term) -> Predicate {
        let empty = Predicate::test(subject(), Op::Eq(None), vec![Term::text("")], Truth::False)
            .converted(As::Str)
            .with("elements", self.lists());
        Predicate::some_of(vec![Predicate::not(Predicate::present(subject())), empty])
    }

    fn lists(&self) -> Json {
        let of = [
            Elements::Any,
            Elements::All,
            Elements::Single,
            Elements::Whole,
        ];
        open(self.profile(), "lists", of.map(|e| e.json()).into())
    }

    /// The letter case of a test that ignores it, or not.
    fn case(&self, ignored: bool) -> Json {
        if ignored {
            let of = [Case::Ascii, Case::Simple, Case::Full];
            open(self.profile(), "letter_case", of.map(|c| c.json()).into())
        } else {
            Case::Exact.json()
        }
    }

    /// The letter case of a regular expression, which compares character with
    /// character: where texts are folded fully, it is folded simply.
    fn pattern_case(&self, ignored: bool) -> Json {
        if ignored {
            let of = [Case::Ascii, Case::Simple, Case::Simple];
            open(self.profile(), "letter_case", of.map(|c| c.json()).into())
        } else {
            Case::Exact.json()
        }
    }

    /// A test, with what an absent field and one of several values do.
    fn test(&self, of: Term, op: Op, values: Vec<Term>, negated: bool) -> Predicate {
        let why = self.profile().unknown("missing");
        let one = if negated { Truth::True } else { Truth::False };
        let made = Predicate::test(of, op, values, Choice::open(&why, one, Truth::Unknown))
            .with("elements", self.lists());
        if negated { made.negated() } else { made }
    }

    fn text(&self, of: Term, values: &[&Made], says: &Says, negated: bool) -> Predicate {
        let shape = shape(values);
        let mut has_case = false;
        let mut terms = Vec::with_capacity(values.len());
        for made in values {
            match made {
                Made::Text(p, _) => {
                    has_case |= p.has_case();
                    terms.push(match shape {
                        Shape::Glob => Term::text(&p.glob()),
                        _ => Term::text(p.shape().1),
                    });
                }
                Made::Number(n) if shape == Shape::Whole => terms.extend(constant(n)),
                Made::Number(n) => {
                    has_case |= matches!(n, Scalar::Real(_));
                    terms.push(Term::text(&shown(n)));
                }
                _ => {}
            }
        }
        let ignored = has_case && !says.cased;
        let exact = || Choice::of(Case::Exact);
        let made = match shape {
            Shape::Whole => self.test(of, Op::Eq(None), terms, negated),
            Shape::Prefix => self.test(of, Op::Prefix(exact()), terms, negated),
            Shape::Suffix => self.test(of, Op::Suffix(exact()), terms, negated),
            Shape::Contains => self.test(of, Op::Contains(exact()), terms, negated),
            Shape::Glob => self.test(of, Op::Glob(exact(), Wildcards::StarMark), terms, negated),
        }
        .converted(As::Str);
        if ignored || shape != Shape::Whole {
            made.with("case", self.case(ignored))
        } else {
            made
        }
    }

    fn size(&self, of: Term, values: &[&Made], says: &Says, negated: bool) -> Read<Predicate> {
        let mut terms = Vec::with_capacity(values.len());
        for made in values {
            let Made::Number(n) = made else {
                return Err(unsupported("value"));
            };
            terms.extend(constant(n));
        }
        let op = says.size.map_or(Op::Eq(None), Size::op);
        if let Some(part) = says.part {
            let zone = Choice::<&str>::any(&self.profile().unknown("time_zone"));
            let time = Term::call("cast", vec![of]).with("to", "time");
            let of = Term::call("date_part", vec![time])
                .with("part", part)
                .with("zone", zone);
            return Ok(self.test(of, op, terms, negated));
        }
        let made = self.test(of, op, terms, negated);
        let typed = made.again();
        let number = made.again().converted(As::Number);
        let auto = made.converted(As::Auto);
        let all = [number, auto, typed].map(crate::form::Value::json);
        Ok(Predicate::from_json(open(
            self.profile(),
            "conversion",
            all.into(),
        )))
    }

    fn regex(&self, of: Term, group: &[&Regex], negated: bool) -> Predicate {
        let dialect = match self.dialect {
            Taxonomy::Standard => Dialect::Pcre,
            Taxonomy::HarfangLab => Dialect::Rust,
        };
        let (any_case, [m, s, x], anchored) =
            group.first().map_or((false, [false; 3], false), |r| {
                (r.any_case, r.flags, r.anchored)
            });
        let flags = match (s, m, x) {
            (false, false, false) => "",
            (true, false, false) => "s",
            (false, true, false) => "m",
            (true, true, false) => "sm",
            (false, false, true) => "x",
            (true, false, true) => "sx",
            (false, true, true) => "mx",
            (true, true, true) => "smx",
        };
        let values = group.iter().map(|r| Term::text(&r.pattern)).collect();
        let op = Op::Regex(Choice::of(Case::Exact), dialect, flags, Span::Part);
        let made = self
            .test(of, op, values, negated)
            .with("case", self.pattern_case(any_case));
        if anchored {
            made
        } else {
            let why = self.profile().unknown("regex_span");
            made.with("span", Choice::open(&why, Span::Part, Span::Whole))
        }
    }

    fn fields(
        &self,
        subject: &dyn Fn() -> Term,
        (start, end): (bool, bool),
        group: &[Term],
        says: &Says,
        negated: bool,
    ) -> Predicate {
        let exact = || Choice::of(Case::Exact);
        let op = match (start, end) {
            (false, false) => Op::Eq(Some(exact())),
            (false, true) => Op::Prefix(exact()),
            (true, false) => Op::Suffix(exact()),
            (true, true) => Op::Contains(exact()),
        };
        let values = group.iter().map(Term::again).collect();
        let made = self
            .test(subject(), op, values, negated)
            .converted(As::Str)
            .with("case", self.case(!says.cased));
        let equal = if negated { Truth::False } else { Truth::True };
        let both = made.again().both_missing(equal);
        Predicate::open(&self.profile().unknown("fieldref"), made, both)
    }

    /// Keywords: one of them in the event, or with `all` every one.
    fn keywords(&self, values: &[Values], says: &Says, at: ByteSpan) -> Read<Predicate> {
        if says.exists || says.negated || says.size.is_some() || says.part.is_some() {
            return Err(unsupported("keywords"));
        }
        if says.every && values.len() > 1 {
            let of = values
                .iter()
                .map(|value| {
                    let made = self.keyword(std::slice::from_ref(value), says, value.at)?;
                    Ok(self.put(made, value.at))
                })
                .collect::<Read<Vec<Predicate>>>()?;
            return Ok(Predicate::all(of));
        }
        self.keyword(values, says, at)
    }

    fn keyword(&self, values: &[Values], says: &Says, at: ByteSpan) -> Read<Predicate> {
        let mut patterns = Vec::new();
        for value in values {
            if value.other.is_some() {
                return Err(unsupported("windash"));
            }
            for made in &value.one {
                patterns.push(match made {
                    Made::Text(p, _) if !p.is_empty() => p.clone(),
                    Made::Number(n) => Pattern::plain(&shown(n)),
                    _ => return Err(unsupported("keywords")),
                });
            }
        }
        if patterns.is_empty() {
            return Err(unsupported("keywords"));
        }
        let case = || self.case(!says.cased && patterns.iter().any(Pattern::has_case));
        let exact = || Choice::of(Case::Exact);
        let texts: Option<Vec<&str>> = patterns
            .iter()
            .map(|p| match p.shape() {
                (Shape::Whole | Shape::Contains, text) => Some(text),
                _ => None,
            })
            .collect();
        let terms = |of: &[&str]| of.iter().map(|t| Term::text(t)).collect::<Vec<_>>();
        let of_row = |op, values| Predicate::test(Term::row(), op, values, Truth::False);
        let anywhere = || {
            match &texts {
                Some(texts) => of_row(Op::Contains(exact()), terms(texts)),
                None => {
                    let globs: Vec<Term> = patterns
                        .iter()
                        .map(|p| Term::text(&p.clone().open_start().open_end().glob()))
                        .collect();
                    of_row(Op::Glob(exact(), Wildcards::StarMark), globs)
                }
            }
            .with("case", case())
        };
        let whole = |what: &str| {
            let args = std::iter::once(Argument::Row)
                .chain(patterns.iter().map(|p| Argument::Of(Term::text(&p.glob()))))
                .collect();
            self.cannot(unsupported(what), args, at)
        };
        let plain: Option<Vec<&str>> = patterns.iter().map(Pattern::as_plain).collect();
        let word = match plain {
            _ if says.contains => anywhere(),
            Some(texts) => {
                let tokens = Choice::any(&self.profile().unknown("keyword_words"));
                of_row(Op::Word(exact(), tokens, WordPart::Whole), terms(&texts))
                    .with("case", case())
            }
            None => whole("keyword in words"),
        };
        let all = [anywhere(), word, whole("keyword in the log's text")];
        Ok(Predicate::from_json(open(
            self.profile(),
            "keywords",
            all.map(crate::form::Value::json).into(),
        )))
    }
}

/// The box of an entry with an error: its modifiers, or what is wrong with its value.
fn fault(field: &Field) -> Cannot {
    let name = field.modifiers.last().map_or("value", |m| m.text.as_str());
    unsupported(name)
}

/// The operator that compares every one of some texts.
fn shape(values: &[&Made]) -> Shape {
    let mut all = values.iter().map(|made| match made {
        Made::Text(p, _) => p.shape().0,
        _ => Shape::Whole,
    });
    let first = all.next().unwrap_or(Shape::Whole);
    if all.all(|shape| shape == first) {
        first
    } else {
        Shape::Glob
    }
}

fn shown(number: &Scalar) -> String {
    match number {
        Scalar::Int(n) => n.to_string(),
        Scalar::Real(x) => x.to_string(),
        _ => String::new(),
    }
}

/// A value as a constant.
pub(super) fn constant(of: &Scalar) -> Option<Term> {
    Some(Term::constant(match of {
        Scalar::Null => Constant::Missing,
        Scalar::Bool(b) => Constant::Bool(*b),
        Scalar::Int(n) => Constant::Int(*n),
        Scalar::Real(x) => Constant::Real(*x),
        Scalar::Text(text) => Constant::Text(text.clone()),
        Scalar::Unread => return None,
    }))
}
