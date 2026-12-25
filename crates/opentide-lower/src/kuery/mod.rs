//! Kibana's query language: what `opentide-kuery` reads as a module.
//!
//! Kibana translates a clause to a query of the index, by the type its data view
//! has for the field, and the index answers it by the field's mapping. A clause is
//! true or false for every document.
//!
//! What it all means is the profile, `data/catalogs/kuery/mir/`.
//!
//! Verus: out of scope (rule 4): it reads a tree; `crate::seal` checks what comes
//! out

use std::sync::LazyLock;

use opentide_core::ByteSpan;
use opentide_kuery::reading::{self, Literal as Written, Part, Says};

use crate::eql::value::{Literal, Reading};
use crate::esql::value::{Ty, stored};
use crate::form::{Op, Plan, Predicate, Term, Unknown};
use crate::index::{Order, Val, any_of, equal, negated, ordered, pure, test};
use crate::profile::Profile;
use crate::seal::Connective;
use crate::session::{Lowered, Refused, Session};
use crate::words::{Case, Truth, Wildcards};

pub(crate) mod words;

pub use opentide_kuery::reading::Reader;

static PROFILE: LazyLock<Profile> = LazyLock::new(|| {
    Profile::read(&[opentide_dataset::text!(
        "data/catalogs/kuery/mir/answers.toml"
    )])
    .unwrap_or_else(|wrong| unreachable!("a test reads the profile: {wrong}"))
});

/// What the language means.
#[must_use]
pub fn profile() -> &'static Profile {
    &PROFILE
}

/// What a query is read in.
#[derive(Debug, Clone, Copy, Default)]
pub struct Context<'c> {
    /// The indices it reads; `events` when nobody says.
    pub indices: &'c [&'c str],
    /// Who reads it: Kibana, or Elasticsearch for `KQL("…")`.
    pub reader: Reader,
}

/// A query as a module.
///
/// # Errors
///
/// When it does not parse.
pub fn lower(source: &str, context: Context<'_>) -> Result<Lowered, Refused> {
    let part = reading::read(source, context.reader)
        .map_err(|unread| Refused::Syntax(Some(unread.at), unread.says))?;
    if source.len() > i32::MAX as usize {
        return Err(Refused::Long);
    }
    let mut s = Session::new(profile(), source);
    if !context.indices.is_empty() {
        s.used("index".to_owned());
    }
    if let Some(part) = &part {
        connectives(&mut s, part);
    }
    let names: Vec<String> = if context.indices.is_empty() {
        vec!["events".to_owned()]
    } else {
        context.indices.iter().map(|&n| n.to_owned()).collect()
    };
    let lower = Lower {
        s: &s,
        at: None,
        ecs: !context.indices.is_empty() && opentide_ecs::indices_are_ecs(context.indices),
        reader: context.reader,
    };
    let plan = Plan::source(&names);
    let plan = match &part {
        Some(part) => plan.filter(lower.clause(part, None)),
        None => plan,
    };
    s.finish(plan)
}

/// A query within a query of another language, which Elasticsearch reads: whether
/// an event meets it. `None` where it does not parse.
///
/// `call` is the place of what holds it, and `body` where its text begins, where
/// the other query writes that as it is.
pub fn held(
    s: &mut Session<'_>,
    source: &str,
    call: ByteSpan,
    body: Option<usize>,
    ecs: bool,
) -> Option<Predicate> {
    let Some(mut part) = reading::read(source, Reader::Elasticsearch).ok()? else {
        return Some(Predicate::literal(Truth::True));
    };
    if let Some(body) = body {
        moved(&mut part, body);
        connectives(s, &part);
    }
    let lower = Lower {
        s,
        at: body.is_none().then_some(call),
        ecs,
        reader: Reader::Elasticsearch,
    };
    let of = lower.clause(&part, None);
    // The call and what it holds are two parts, each at its own place.
    Some(Predicate::settle(of).at(lower.s.place(call), lower.s.via()))
}

/// Moves every place of a query to where its text begins in another.
fn moved(part: &mut Part, by: usize) {
    part.at = ByteSpan::new(part.at.start + by, part.at.end + by);
    match &mut part.says {
        Says::Or(of) | Says::And(of) => of.iter_mut().for_each(|p| moved(p, by)),
        Says::Not(of) | Says::Nested(_, of) => moved(of, by),
        Says::Range(..) | Says::Value(..) => {}
    }
}

/// The parts of a chain of one connective, whatever its parentheses.
fn chain<'p>(part: &'p Part, all: bool, out: &mut Vec<&'p Part>) {
    match &part.says {
        Says::And(of) if all => of.iter().for_each(|p| chain(p, all, out)),
        Says::Or(of) if !all => of.iter().for_each(|p| chain(p, all, out)),
        _ => out.push(part),
    }
}

fn parts(part: &Part, all: bool) -> Vec<&Part> {
    let mut out = Vec::new();
    chain(part, all, &mut out);
    out
}

/// Tells the session of every connective in a query.
fn connectives(s: &mut Session<'_>, part: &Part) {
    let (what, of) = match &part.says {
        Says::And(_) => (Connective::All, parts(part, true)),
        Says::Or(_) => (Connective::Any, parts(part, false)),
        Says::Not(of) => (Connective::Not, vec![&**of]),
        Says::Nested(_, of) => return connectives(s, of),
        Says::Range(..) | Says::Value(..) => return,
    };
    let places: Vec<ByteSpan> = of.iter().map(|p| p.at).collect();
    s.connective(part.at, what, &places);
    for part in of {
        connectives(s, part);
    }
}

/// The element of a nested field that a clause is asked of.
#[derive(Clone, Copy)]
struct Within<'p> {
    /// The path of the field.
    path: &'p str,
    /// The name of its element.
    element: &'p str,
    /// How many of them this one is in, itself too.
    depth: usize,
}

/// What a mapping makes of a clause.
pub(crate) enum Mapped {
    /// Compared as a value: the type, and whether a pattern of it is read as
    /// words, each a pattern of the whole value.
    Value(Ty, bool),
    /// Cut into words.
    Words,
    /// A number that the index rounds.
    Rounded,
    /// Several fields, or one this lowering does not read.
    Other,
    /// Nobody says.
    Unknown,
}

/// A field that a clause names.
struct Field {
    /// Its value.
    of: Term,
    /// Its whole name.
    name: String,
    /// How it is mapped.
    mapped: Mapped,
}

impl Field {
    fn val(&self, ty: Ty) -> Val {
        Val::new(self.of.again(), ty)
    }
}

struct Lower<'l, 'q> {
    s: &'l Session<'q>,
    /// The one place of all its parts, where they have none of their own.
    at: Option<ByteSpan>,
    /// Whether every index holds documents of ECS.
    ecs: bool,
    reader: Reader,
}

/// A box of a whole clause.
fn boxed(name: &str, args: Vec<Term>) -> Predicate {
    Predicate::settle(Predicate::truth(pure(name, args)))
}

impl Lower<'_, '_> {
    /// Why a value is open: a choice for each field.
    fn unknown(&self, name: &str, field: &str) -> Unknown {
        let mut of = profile().unknown(name);
        of.id = format!("{}:{field}", of.id);
        of
    }

    fn clause(&self, part: &Part, within: Option<Within<'_>>) -> Predicate {
        let each = |all: bool| -> Vec<Predicate> {
            let parts = parts(part, all);
            parts.into_iter().map(|p| self.clause(p, within)).collect()
        };
        let holds = match &part.says {
            Says::And(_) => Predicate::all(each(true)),
            Says::Or(_) => Predicate::some_of(each(false)),
            Says::Not(of) => negated(self.clause(of, within)),
            Says::Nested(path, of) => self.nested(path, of, within),
            Says::Range(name, order, value) => {
                let order = match order {
                    reading::Order::Lt => Order::Lt,
                    reading::Order::Le => Order::Le,
                    reading::Order::Gt => Order::Gt,
                    reading::Order::Ge => Order::Ge,
                };
                self.range(name, order, value, within)
            }
            Says::Value(name, value) => self.value(name.as_ref(), value, within),
        };
        holds.at(self.s.place(self.at.unwrap_or(part.at)), self.s.via())
    }

    /// `path:{ … }`: one element of the path meets all of it.
    fn nested(&self, path: &Written, of: &Part, within: Option<Within<'_>>) -> Predicate {
        let Some(name) = self.named(path) else {
            // The connectives in it have to be kept.
            let of = Term::bool(self.clause(of, within));
            return boxed("nested", vec![Term::text(&path.pieces.join("*")), of]);
        };
        let field = self.field(name, within);
        let depth = within.map_or(1, |w| w.depth + 1);
        let element = format!("e{depth}");
        let inner = Within {
            path: &field.name,
            element: &element,
            depth,
        };
        let meets = self.clause(of, Some(inner));
        Predicate::settle(Predicate::some(field.of, &element, meets))
    }

    /// The one field that a name is of. Elasticsearch reads a name with escapes in
    /// ways of its own.
    fn named<'n>(&self, name: &'n Written) -> Option<&'n str> {
        let odd = self.reader == Reader::Elasticsearch && name.escaped;
        name.text().filter(|text| !odd && !text.is_empty())
    }

    fn field(&self, name: &str, within: Option<Within<'_>>) -> Field {
        if let Some(within) = within {
            let mut of = Term::element(within.element);
            for key in name.split('.') {
                of = Term::call("get", vec![of, Term::text(key)]);
            }
            let name = format!("{}.{name}", within.path);
            let mapped = self.mapped(&name);
            return Field { of, name, mapped };
        }
        let column = if name == "@timestamp" {
            "$time".to_owned()
        } else {
            stored(name)
        };
        Field {
            of: Term::field(&column, None),
            name: name.to_owned(),
            mapped: self.mapped(name),
        }
    }

    fn mapped(&self, name: &str) -> Mapped {
        mapped(name, self.ecs)
    }

    /// `field:value`, or a value alone.
    fn value(
        &self,
        name: Option<&Written>,
        value: &Written,
        within: Option<Within<'_>>,
    ) -> Predicate {
        let any = !value.quoted && value.is_any();
        let written = value.pieces.join("*");
        let kibana = self.reader == Reader::Kibana;
        let one = value.pieces.len() == 2 && (within.is_none() || !kibana);
        let Some(name) = name.filter(|name| !name.is_any()) else {
            // Any field has it, whatever it is. In a group Kibana asks for a field
            // by the name of `null`.
            return if any && one {
                Predicate::literal(Truth::True)
            } else {
                boxed("multi_match", vec![Term::row(), Term::text(&written)])
            };
        };
        let Some(field) = self.named(name) else {
            let args = vec![Term::text(&name.pieces.join("*")), Term::text(&written)];
            return boxed("fields", args);
        };
        let field = self.field(field, within);
        if matches!(field.mapped, Mapped::Other) || matches!(field.mapped, Mapped::Rounded) && !any
        {
            return boxed(":", vec![field.of, Term::text(&written)]);
        }
        if any {
            // More than one `*` asks a field cut into words for any word.
            let has = Predicate::present(field.of.again());
            return match field.mapped {
                _ if value.pieces.len() == 2 => has,
                Mapped::Words => words::any(&field.of),
                Mapped::Unknown => {
                    let why = self.unknown("mapping", &field.name);
                    Predicate::open(&why, has, words::any(&field.of))
                }
                Mapped::Value(Ty::Text, _) => has,
                _ => boxed(":", vec![field.of, Term::text(&written)]),
            };
        }
        let Some(text) = value.text() else {
            return self.pattern(&field, value);
        };
        if text == "null" && !value.quoted && kibana {
            // Elasticsearch refuses what Kibana makes of it, for most types.
            return boxed(":", vec![field.of, Literal::Null.term()]);
        }
        let words = || words::found(&field.of, text, value.quoted);
        match field.mapped {
            Mapped::Words => words(),
            Mapped::Value(ty, _) => {
                let (literal, mut readings) = literal(text, value.quoted, ty);
                if matches!(ty, Ty::Int | Ty::Long) && beyond(text) {
                    // No whole number is.
                    return Predicate::literal(Truth::False);
                }
                if !kibana && !value.quoted && never(text, ty) {
                    readings.retain(|r| !matches!(r, Reading::Unread));
                }
                equal(&field.val(ty), &literal, readings)
            }
            _ => {
                let (literal, readings) = literal(text, value.quoted, Ty::Unknown);
                let exact = equal(&field.val(Ty::Unknown), &literal, readings);
                Predicate::open(&self.unknown("mapping", &field.name), exact, words())
            }
        }
    }

    /// `field:va*ue`.
    fn pattern(&self, field: &Field, value: &Written) -> Predicate {
        let written = value.pieces.join("*");
        let asked = || boxed(":", vec![field.of.again(), Term::text(&written)]);
        let globs: Vec<String> = value.pieces.iter().map(|p| literally(p)).collect();
        let strange = value.escaped || value.pieces.iter().any(|p| p.contains('?'));
        if self.reader == Reader::Elasticsearch && strange {
            // Its wildcards are `?` too, and it does not look for a character that
            // is escaped as itself.
            return asked();
        }
        let whole = || {
            let glob = Term::text(&globs.join("*"));
            let op = Op::Glob(Case::Exact.into(), Wildcards::Star);
            test(field.of.again(), op, vec![glob])
        };
        let chunks = chunks(&value.pieces);
        let each = |of: &dyn Fn(&[String]) -> Option<Predicate>| {
            let each: Option<Vec<_>> = chunks.iter().map(|c| of(c)).collect();
            each.map_or_else(asked, any_of)
        };
        // Another field than a `keyword` one is asked for each word of the pattern.
        let spaced = value.pieces.iter().any(|p| p.contains(blank));
        // An operator there, which an escape lets through: `foo \AND b*`.
        let operator = |chunk: &Vec<String>| {
            let words = ["and", "or", "not"];
            matches!(chunk.as_slice(), [only] if words.iter().any(|w| only.eq_ignore_ascii_case(w)))
        };
        let operators = chunks.len() > 1 && chunks.iter().any(operator);
        let each = |of: &dyn Fn(&[String]) -> Option<Predicate>| {
            if operators { asked() } else { each(of) }
        };
        let apart = || {
            each(&|chunk| {
                let glob: Vec<String> = chunk.iter().map(|p| literally(p)).collect();
                let op = Op::Glob(Case::Exact.into(), Wildcards::Star);
                let glob = vec![Term::text(&glob.join("*"))];
                Some(test(field.of.again(), op, glob))
            })
        };
        let words = || {
            each(&|chunk| match chunk {
                [only] => Some(words::found(&field.of, only, false)),
                _ => words::like(&field.of, chunk),
            })
        };
        match field.mapped {
            Mapped::Value(Ty::Text, true) if spaced => apart(),
            Mapped::Value(Ty::Text, _) => whole(),
            Mapped::Words => words(),
            Mapped::Unknown => {
                let kept = if spaced {
                    let why = self.unknown("patterns", &field.name);
                    Predicate::open(&why, whole(), apart())
                } else {
                    whole()
                };
                Predicate::open(&self.unknown("mapping", &field.name), kept, words())
            }
            _ => asked(),
        }
    }

    /// `field > value`.
    fn range(
        &self,
        name: &Written,
        order: Order,
        value: &Written,
        within: Option<Within<'_>>,
    ) -> Predicate {
        let written = value.pieces.join("*");
        let (Some(name), Some(text)) = (self.named(name), value.text()) else {
            let name = Term::text(&name.pieces.join("*"));
            return boxed(order.sign(), vec![name, Term::text(&written)]);
        };
        let field = self.field(name, within);
        let asked = || boxed(order.sign(), vec![field.of.again(), Term::text(text)]);
        let version = self.unknown("version", &field.name);
        let compared = |ty: Ty| {
            let (literal, readings) = literal(text, value.quoted, ty);
            ordered(&field.val(ty), order, &literal, readings, &version)
        };
        if text == "null" && !value.quoted && self.reader == Reader::Kibana {
            // A range without an end, which every value is in.
            return asked();
        }
        match field.mapped {
            // A `wildcard` field leaves out the bound itself.
            Mapped::Value(Ty::Text, true) if !text.is_ascii() => asked(),
            // One past the numbers of its type fails the search.
            Mapped::Value(Ty::Int | Ty::Long, _) if beyond(text) => asked(),
            Mapped::Value(ty, _) => compared(ty),
            Mapped::Unknown => {
                let why = self.unknown("mapping", &field.name);
                Predicate::open(&why, compared(Ty::Unknown), asked())
            }
            Mapped::Words | Mapped::Rounded | Mapped::Other => asked(),
        }
    }
}

/// How a field is mapped, where the indices hold ECS documents or may hold any.
pub(crate) fn mapped(name: &str, ecs: bool) -> Mapped {
    if name == "@timestamp" {
        return Mapped::Value(Ty::Time, false);
    }
    if name.starts_with('_') {
        // Of the index and not of the event: `_index`, `_id`.
        return Mapped::Other;
    }
    if !ecs {
        return Mapped::Unknown;
    }
    if name == "event.original" || name.ends_with("x509.public_key_exponent") {
        // ECS has the index keep it and not look into it, so nothing finds it.
        return Mapped::Other;
    }
    let Some(field) = opentide_ecs::field(name) else {
        return if opentide_ecs::with_prefix(&format!("{name}.")).is_empty() {
            Mapped::Unknown
        } else {
            Mapped::Other
        };
    };
    match field.type_name.as_str() {
        "text" | "match_only_text" => Mapped::Words,
        "scaled_float" => Mapped::Rounded,
        "wildcard" | "constant_keyword" => Mapped::Value(Ty::Text, true),
        other => match Ty::mapped(other) {
            Ty::Other | Ty::Unknown => Mapped::Other,
            ty => Mapped::Value(ty, false),
        },
    }
}

/// What a value stands for beside a field of a type.
pub(crate) fn literal(text: &str, quoted: bool, ty: Ty) -> (Literal, Vec<Reading>) {
    let millis = || {
        let digits = text.trim_start_matches('-').len() > 4 && !text.starts_with(['0', '+']);
        text.parse().ok().filter(|_| digits).map(Literal::Int)
    };
    let is = match text {
        "true" | "false" if !quoted => Literal::Bool(text == "true"),
        _ if matches!(ty, Ty::Time | Ty::Unknown) => {
            millis().unwrap_or_else(|| Literal::Text(text.to_owned()))
        }
        _ if matches!(ty, Ty::Int | Ty::Long) => {
            // A whole number with its fraction: as a real it may be another.
            let whole = text
                .split_once('.')
                .filter(|(_, part)| !part.is_empty() && part.bytes().all(|b| b == b'0'));
            let whole = whole.and_then(|(whole, _)| whole.parse().ok());
            whole.map_or_else(|| Literal::Text(text.to_owned()), Literal::Int)
        }
        _ => Literal::Text(text.to_owned()),
    };
    let readings = match (&is, ty) {
        // No number is `true`, and Elasticsearch refuses to look for one.
        (Literal::Bool(_), Ty::Int | Ty::Long | Ty::Double) => vec![Reading::Unread],
        // Elasticsearch refuses some networks, and reads others in its own way.
        (Literal::Text(text), Ty::Ip) if odd_network(text) => vec![Reading::Unread],
        _ => is.beside(ty),
    };
    (is, readings)
}

/// Whether an unquoted text is no value of a type, by which `KQL()` finds nothing
/// where Kibana's query fails.
fn never(text: &str, ty: Ty) -> bool {
    match ty {
        // Java reads more as a number than digits: `7d`, `.5` and `NaN`.
        Ty::Int | Ty::Long | Ty::Double => {
            text.starts_with(char::is_alphabetic) && !matches!(text, "NaN" | "Infinity")
        }
        Ty::Bool => true,
        Ty::Ip => !text.contains(['/', '%']),
        _ => false,
    }
}

/// Whether a number is past those of 64 bits.
pub(crate) fn beyond(text: &str) -> bool {
    const PAST: f64 = 9_223_372_036_854_775_808.0;
    let digits = text.ends_with(|c: char| c.is_ascii_digit() || c == '.');
    // As a real, the last of them is one past them.
    if text
        .split('.')
        .next()
        .is_some_and(|whole| whole.parse::<i64>().is_ok())
    {
        return false;
    }
    let of = text.parse::<f64>().ok().filter(|_| digits);
    of.is_some_and(|of| !(-PAST..PAST).contains(&of))
        || text.parse::<i64>().is_err() && of == Some(-PAST)
}

/// Whether a network is of IPv4 addresses as IPv6 ones, or has a length that is
/// not written plainly or is too long.
pub(crate) fn odd_network(text: &str) -> bool {
    text.split_once('/').is_some_and(|(at, length)| {
        let four = !at.contains(':');
        let plain = length
            .parse::<u8>()
            .is_ok_and(|n| n.to_string() == length && n <= if four { 32 } else { 128 });
        let mapped = at
            .parse::<std::net::Ipv6Addr>()
            .is_ok_and(|at| at.to_ipv4_mapped().is_some());
        !plain || mapped
    })
}

/// What parts the words of a pattern.
const fn blank(c: char) -> bool {
    matches!(c, ' ' | '\t' | '\n' | '\r' | '\u{3000}')
}

/// A text in a pattern whose only wildcard is `*`.
pub(crate) fn literally(text: &str) -> String {
    text.replace('\\', r"\\").replace('*', r"\*")
}

/// The words of a pattern, each as the texts between its wildcards.
fn chunks(pieces: &[String]) -> Vec<Vec<String>> {
    let mut all = vec![vec![String::new()]];
    for (n, piece) in pieces.iter().enumerate() {
        if n > 0
            && let Some(chunk) = all.last_mut()
        {
            chunk.push(String::new());
        }
        for c in piece.chars() {
            if blank(c) {
                all.push(vec![String::new()]);
            } else if let Some(part) = all.last_mut().and_then(|chunk| chunk.last_mut()) {
                part.push(c);
            }
        }
    }
    all.retain(|chunk| chunk.len() > 1 || chunk.iter().any(|part| !part.is_empty()));
    all
}

#[cfg(test)]
mod tests {
    use super::chunks;

    #[test]
    fn a_pattern_is_cut_at_its_spaces() {
        let cut = |pieces: &[&str]| {
            let pieces: Vec<String> = pieces.iter().map(|&p| p.to_owned()).collect();
            let chunks = chunks(&pieces);
            let each: Vec<String> = chunks.iter().map(|c| c.join("*")).collect();
            each.join("|")
        };
        assert_eq!(cut(&["a", "b"]), "a*b");
        assert_eq!(cut(&["a  b c", " d"]), "a|b|c*|d");
        assert_eq!(cut(&[" ", " "]), "*");
    }
}
