//! Lucene's query syntax: what `opentide-lucene` reads as a module, for the three
//! products that take it.
//!
//! Elasticsearch and Graylog give a query to the index as it is, which answers a
//! clause by the mapping of its field. Carbon Black Cloud has a grammar of the
//! same family and fields of its own.
//!
//! A clause is true or false for every document. One of a text without a word is
//! no clause for a field that is cut into words: `a:"-" AND b:1` is `b:1` there.
//!
//! What it all means are the profiles, `data/catalogs/lucene/mir/`.
//!
//! Verus: out of scope (rule 4): it reads a tree; `crate::seal` checks what comes
//! out

use std::sync::LazyLock;

use opentide_core::ByteSpan;
use opentide_lucene::Dialect;
use opentide_lucene::reading::{self, Bit, Bound, Name, Query};
use opentide_lucene::regexp::{Stack, Verdict, check};

use crate::eql::value::{Literal, Reading};
use crate::esql::value::{Ty, instant, stored};
use crate::form::{Op, Plan, Predicate, Term, Unknown};
use crate::index::{Order, Val, any_of, equal, negated, ordered, pure, test};
use crate::kuery::{Mapped, beyond, literal, mapped, odd_network, words};
use crate::pattern::literally;
use crate::profile::{Profile, Wrong};
use crate::session::{Lowered, Refused, Session};
use crate::words::{Case, Dialect as Grammar, Span, Truth, Wildcards};

mod carbon_black;
mod tree;

use tree::{Is, Node};

/// The profile of a product: its own file, and the operators all three share.
fn read(name: &str, own: &str) -> Result<Profile, Wrong> {
    let shared = opentide_dataset::text!("data/catalogs/lucene/mir/operators.toml");
    let header = format!("profile = \"{name}\"\nlanguage = \"lucene\"\n");
    Profile::read(&[own, &format!("{header}{shared}")])
}

static ELASTIC: LazyLock<Profile> = LazyLock::new(|| {
    let own = opentide_dataset::text!("data/catalogs/lucene/mir/elastic.toml");
    read("lucene/1", own).unwrap_or_else(|wrong| unreachable!("a test reads it: {wrong}"))
});

static GRAYLOG: LazyLock<Profile> = LazyLock::new(|| {
    let own = opentide_dataset::text!("data/catalogs/lucene/mir/graylog.toml");
    read("lucene_graylog/1", own).unwrap_or_else(|wrong| unreachable!("a test reads it: {wrong}"))
});

static CARBON_BLACK: LazyLock<Profile> = LazyLock::new(|| {
    let own = opentide_dataset::text!("data/catalogs/lucene/mir/carbon_black.toml");
    read("lucene_carbon_black/1", own)
        .unwrap_or_else(|wrong| unreachable!("a test reads it: {wrong}"))
});

/// What the language means for a product.
#[must_use]
pub fn profile(dialect: Dialect) -> &'static Profile {
    match dialect {
        Dialect::Elastic | Dialect::Esql { .. } => &ELASTIC,
        Dialect::Graylog => &GRAYLOG,
        Dialect::CarbonBlack => &CARBON_BLACK,
    }
}

/// What a query is read in.
#[derive(Debug, Clone, Copy, Default)]
pub struct Context<'c> {
    /// The indices it reads; `events` when nobody says.
    pub indices: &'c [&'c str],
    /// Which product reads it.
    pub dialect: Dialect,
}

/// A query as a module.
///
/// # Errors
///
/// When it does not parse.
pub fn lower(source: &str, context: Context<'_>) -> Result<Lowered, Refused> {
    let part = reading::read(source, context.dialect)
        .map_err(|unread| Refused::Syntax(Some(unread.at), unread.says))?;
    if source.len() > i32::MAX as usize {
        return Err(Refused::Long);
    }
    let Some(part) = part else {
        return Err(Refused::Empty);
    };
    let mut s = Session::new(profile(context.dialect), source);
    if !context.indices.is_empty() {
        s.used("index".to_owned());
    }
    let mut idle = Vec::new();
    let node = tree::read(&part, context.dialect == Dialect::CarbonBlack, &mut idle);
    tree::connectives(&mut s, &node);
    for at in idle {
        s.leave_out(at, "beside a required clause it changes only the score");
    }
    let names: Vec<String> = if context.indices.is_empty() {
        vec!["events".to_owned()]
    } else {
        context.indices.iter().map(|&n| n.to_owned()).collect()
    };
    let lower = Lower {
        s: &s,
        at: None,
        dialect: context.dialect,
        ecs: !context.indices.is_empty() && opentide_ecs::indices_are_ecs(context.indices),
    };
    let plan = Plan::source(&names).filter(lower.whole(&node));
    s.finish_boxing(plan)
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
    let dialect = Dialect::Esql { lenient: true };
    // One without a clause finds nothing.
    let Some(part) = reading::read(source, dialect).ok()? else {
        return Some(Predicate::literal(Truth::False));
    };
    let mut idle = Vec::new();
    let mut node = tree::read(&part, false, &mut idle);
    if let Some(body) = body {
        node.move_by(body);
        tree::connectives(s, &node);
        for at in idle {
            let at = ByteSpan::new(at.start + body, at.end + body);
            s.leave_out(at, "beside a required clause it changes only the score");
        }
    }
    let lower = Lower {
        s,
        at: body.is_none().then_some(call),
        dialect,
        ecs,
    };
    let of = Predicate::settle(lower.whole(&node));
    Some(of.at(lower.s.place(call), lower.s.via()))
}

/// What a clause comes to.
enum Made {
    /// A test.
    Test(Predicate),
    /// No clause.
    Nothing,
    /// A test, or no clause where the field is cut into words.
    Perhaps(Predicate, Unknown),
}

/// How the values of a field are looked for.
enum Kind {
    /// As values of a type.
    Whole(Ty),
    /// As a text of a `wildcard` field.
    Wildcard,
    /// As the one text of a `constant_keyword` field.
    Constant,
    /// As a text whose letter case is ignored.
    Folded,
    /// By their words.
    Words,
    /// A time in Graylog's own format.
    Stamp,
    /// As a value of a type nobody states, or as this other one: which is open.
    Either(Box<Self>, Unknown),
    /// Not read.
    Other,
}

struct Field {
    of: Term,
    name: String,
    kind: Kind,
}

struct Lower<'l, 'q> {
    s: &'l Session<'q>,
    /// The one place of all its parts, where they have none of their own.
    at: Option<ByteSpan>,
    dialect: Dialect,
    /// Whether every index holds documents of ECS.
    ecs: bool,
}

/// A box of a whole clause.
fn boxed(name: &str, args: Vec<Term>) -> Predicate {
    Predicate::settle(Predicate::truth(pure(name, args)))
}

const NEVER: fn() -> Predicate = || Predicate::literal(Truth::False);

impl Lower<'_, '_> {
    /// Why a value is open: a choice for each field.
    fn unknown(&self, name: &str, field: &str) -> Unknown {
        let mut of = profile(self.dialect).unknown(name);
        of.id = format!("{}:{field}", of.id);
        of
    }

    fn located(&self, of: Predicate, node: &Node<'_>) -> Predicate {
        of.at(self.s.place(self.at.unwrap_or(node.at)), self.s.via())
    }

    /// The whole query: one without a clause finds nothing.
    fn whole(&self, node: &Node<'_>) -> Predicate {
        match self.made(node) {
            Made::Test(of) => of,
            Made::Nothing => self.absent(node, false),
            Made::Perhaps(of, why) => self.either(node, of, &why, false),
        }
    }

    fn made(&self, node: &Node<'_>) -> Made {
        let made = match &node.is {
            Is::Unstated => Made::Test(boxed("AND, OR", vec![Term::row()])),
            Is::Asks(name, query) => self.asks(*name, query),
            Is::Not(of) => match self.made(of) {
                Made::Test(of) => Made::Test(negated(of)),
                Made::Nothing => Made::Nothing,
                Made::Perhaps(of, why) => Made::Perhaps(negated(of), why),
            },
            Is::All(of) | Is::Any(of) => {
                let all = matches!(node.is, Is::All(_));
                let made: Vec<Made> = of.iter().map(|n| self.made(n)).collect();
                if made.iter().any(|m| matches!(m, Made::Test(_))) {
                    let parts = made.into_iter().zip(of).map(|(made, n)| match made {
                        Made::Test(of) => of,
                        Made::Nothing => self.absent(n, all),
                        Made::Perhaps(of, why) => self.either(n, of, &why, all),
                    });
                    let parts = parts.collect();
                    Made::Test(if all {
                        Predicate::all(parts)
                    } else {
                        Predicate::some_of(parts)
                    })
                } else {
                    // Which of its clauses are none decides whether the list is.
                    // The box itself is what stands for them, so it has their place.
                    let place = self.s.place(self.at.unwrap_or(node.at));
                    let of = pure("clauses without a word", vec![Term::row()]);
                    let of = Predicate::truth(of.at(place, self.s.via()));
                    Made::Test(Predicate::settle(of))
                }
            }
        };
        match made {
            Made::Test(of) => Made::Test(self.located(of, node)),
            Made::Nothing => Made::Nothing,
            Made::Perhaps(of, why) => Made::Perhaps(self.located(of, node), why),
        }
    }

    /// A test, or what stands for it where it is no clause.
    fn either(&self, node: &Node<'_>, of: Predicate, why: &Unknown, is: bool) -> Predicate {
        self.located(Predicate::open(why, of, self.absent(node, is)), node)
    }

    /// What stands for a part that is no clause: `is`, in the form the query has.
    fn absent(&self, node: &Node<'_>, is: bool) -> Predicate {
        let of = match &node.is {
            Is::Not(of) => negated(self.absent(of, !is)),
            _ if is => Predicate::literal(Truth::True),
            _ => NEVER(),
        };
        self.located(of, node)
    }

    fn asks(&self, name: Option<&Name>, query: &Query) -> Made {
        let Some(name) = name.filter(|name| name.text != "*") else {
            return Made::Test(match query {
                Query::Like(bits) if bits.as_slice() == [Bit::Run] => {
                    Predicate::literal(Truth::True)
                }
                _ => boxed(
                    "multi_match",
                    vec![Term::row(), Term::text(&written(query))],
                ),
            });
        };
        if name.pattern || name.text.is_empty() {
            let args = vec![Term::text(&name.text), Term::text(&written(query))];
            return Made::Test(boxed("fields", args));
        }
        if self.dialect == Dialect::CarbonBlack {
            return Made::Test(self.carbon_black(&name.text, query));
        }
        if name.text == "_exists_" {
            return Made::Test(match query {
                Query::Text {
                    text, near: None, ..
                } if !text.is_empty() && !text.contains('*') => {
                    let field = self.field(text);
                    match field.kind {
                        Kind::Other => boxed("_exists_", vec![field.of]),
                        _ => Predicate::present(field.of),
                    }
                }
                _ => boxed("_exists_", vec![Term::text(&written(query))]),
            });
        }
        let field = self.field(&name.text);
        match query {
            Query::Text { text, quoted, near } => self.text(&field, text, *quoted, near.as_deref()),
            Query::Like(bits) => Made::Test(self.like(&field, &field.kind, bits)),
            Query::Regexp(body) => Made::Test(self.regexp(&field, &field.kind, body)),
            Query::Range(low, high) => Made::Test(self.range(&field, &field.kind, low, high)),
        }
    }

    fn field(&self, name: &str) -> Field {
        let time = match self.dialect {
            Dialect::Graylog => "timestamp",
            _ => "@timestamp",
        };
        let column = if name == time {
            "$time".to_owned()
        } else {
            stored(name)
        };
        let either = |kind: Kind, why: &str| Kind::Either(Box::new(kind), self.unknown(why, name));
        let kind = if self.dialect == Dialect::Graylog {
            graylog(name, either)
        } else {
            match mapped(name, self.ecs) {
                Mapped::Value(_, true) => match opentide_ecs::field(name) {
                    Some(field) if field.type_name == "wildcard" => Kind::Wildcard,
                    _ => Kind::Constant,
                },
                Mapped::Value(ty, false) => Kind::Whole(ty),
                Mapped::Words => Kind::Words,
                Mapped::Rounded | Mapped::Other => Kind::Other,
                Mapped::Unknown => either(Kind::Words, "mapping"),
            }
        };
        Field {
            of: Term::field(&column, None),
            name: name.to_owned(),
            kind,
        }
    }

    /// `field:text`.
    fn text(&self, field: &Field, text: &str, quoted: bool, near: Option<&str>) -> Made {
        // With a distance it is a text as any other.
        let ends = (!quoted && near.is_none()).then_some(text);
        if let Some((order, bound)) = ends.and_then(one_sided) {
            if bound.is_empty() {
                // Nothing is after no value.
                return Made::Test(NEVER());
            }
            let bound = |of: Option<&str>| Bound {
                text: of.filter(|t| *t != "*").map(str::to_owned),
                within: matches!(order, Order::Ge | Order::Le),
            };
            let of = if matches!(order, Order::Gt | Order::Ge) {
                self.range(
                    field,
                    &field.kind,
                    &bound(Some(text_after(text))),
                    &bound(None),
                )
            } else {
                self.range(
                    field,
                    &field.kind,
                    &bound(None),
                    &bound(Some(text_after(text))),
                )
            };
            return Made::Test(of);
        }
        let near = near.filter(|n| *n != "0");
        if near.is_some() && !quoted {
            let args = vec![field.of.again(), Term::text(text)];
            return Made::Test(boxed("fuzzy", args));
        }
        let asked = |kind: &Kind| match kind {
            // The distance is one of words, and a value kept whole has none.
            Kind::Words if near.is_some() && !words::plain(text) => {
                let args = vec![field.of.again(), Term::text(text)];
                boxed("match_phrase", args)
            }
            Kind::Words => words::found(&field.of, text, quoted),
            Kind::Folded if text.contains(words::folds_apart) => {
                boxed(":", vec![field.of.again(), Term::text(text)])
            }
            // Its `*` is a wildcard also between quotes.
            Kind::Constant if text.contains('*') => {
                boxed(":", vec![field.of.again(), Term::text(text)])
            }
            Kind::Wildcard | Kind::Constant => match reads(text, quoted, Ty::Text) {
                Read::Never => NEVER(),
                Read::As(is, readings) => equal(&val(field, Ty::Text), &is, readings),
            },
            Kind::Folded => test(
                field.of.again(),
                Op::Eq(Some(Case::Simple.into())),
                vec![Term::text(text)],
            ),
            Kind::Stamp => match stamp(text) {
                Read::Never => NEVER(),
                Read::As(is, readings) => equal(&val(field, Ty::Time), &is, readings),
            },
            Kind::Whole(ty) => match reads(text, quoted, *ty) {
                Read::Never => NEVER(),
                Read::As(is, readings) => equal(&val(field, *ty), &is, readings),
            },
            Kind::Either(..) | Kind::Other => boxed(":", vec![field.of.again(), Term::text(text)]),
        };
        match &field.kind {
            Kind::Words if words::none(text) => Made::Nothing,
            Kind::Either(other, why) => {
                let whole = asked(&Kind::Whole(Ty::Unknown));
                if matches!(**other, Kind::Words) && words::none(text) {
                    return Made::Perhaps(whole, why.clone());
                }
                Made::Test(Predicate::open(why, whole, asked(other)))
            }
            kind => Made::Test(asked(kind)),
        }
    }

    /// `field:te*xt`.
    fn like(&self, field: &Field, kind: &Kind, bits: &[Bit]) -> Predicate {
        let asked = || {
            let pattern = pattern(bits);
            boxed(":", vec![field.of.again(), Term::text(&pattern)])
        };
        if bits == [Bit::Run] && !matches!(kind, Kind::Other) {
            return Predicate::present(field.of.again());
        }
        let any = bits.iter().all(|bit| *bit == Bit::Run);
        let glob = |case: Case| {
            let op = Op::Glob(case.into(), Wildcards::StarMark);
            test(field.of.again(), op, vec![Term::text(&pattern(bits))])
        };
        let is = |find: fn(&str) -> bool| {
            let texts = bits.iter().filter_map(|bit| match bit {
                Bit::Is(text) => Some(text),
                _ => None,
            });
            texts.into_iter().any(|text| find(text))
        };
        match kind {
            Kind::Wildcard | Kind::Constant if any => Predicate::present(field.of.again()),
            // The index finds an empty text by `?*`.
            Kind::Wildcard if !is(|_| true) => asked(),
            // An escaped `*` is a wildcard there.
            Kind::Constant if is(|t| t.contains('*')) => asked(),
            Kind::Wildcard | Kind::Constant => glob(Case::Exact),
            Kind::Folded if is(|t| t.contains(words::folds_apart)) => asked(),
            Kind::Whole(Ty::Text) if any => Predicate::present(field.of.again()),
            Kind::Whole(Ty::Text | Ty::Unknown) => glob(Case::Exact),
            Kind::Folded if any => Predicate::present(field.of.again()),
            Kind::Folded => glob(Case::Simple),
            Kind::Whole(Ty::Version) | Kind::Other => asked(),
            // No other type has patterns.
            Kind::Whole(_) | Kind::Stamp => NEVER(),
            Kind::Words if any => words::any(&field.of),
            Kind::Words => {
                let pieces = pieces(bits);
                // Kibana has each part of a pattern cut into words first.
                let cut = self.dialect == Dialect::Elastic;
                pieces
                    .filter(|pieces| !cut || pieces.iter().all(|p| words::plain(p)))
                    .and_then(|pieces| words::like(&field.of, &pieces))
                    .unwrap_or_else(asked)
            }
            Kind::Either(other, why) => {
                let whole = self.like(field, &Kind::Whole(Ty::Unknown), bits);
                Predicate::open(why, whole, self.like(field, other, bits))
            }
        }
    }

    /// `field:/te.*xt/`.
    fn regexp(&self, field: &Field, kind: &Kind, body: &str) -> Predicate {
        let asked = || boxed("regexp", vec![field.of.again(), Term::text(body)]);
        let body = &match grouped(body) {
            Some(body) => body,
            None => return asked(),
        };
        // The search engine under Graylog has the grammar of Elasticsearch 8.
        let stack = match self.dialect {
            Dialect::Graylog => Stack::Es8,
            _ => Stack::Es9,
        };
        let regex = |case: Case, body: &str| {
            let op = Op::Regex(case.into(), Grammar::Lucene, "s", Span::Whole);
            test(field.of.again(), op, vec![Term::text(body)])
        };
        match kind {
            Kind::Whole(ty) if !matches!(ty, Ty::Text | Ty::Unknown | Ty::Version) => NEVER(),
            Kind::Stamp => NEVER(),
            Kind::Wildcard if body.is_empty() => asked(),
            Kind::Folded if body.contains(words::folds_apart) => asked(),
            Kind::Whole(Ty::Text | Ty::Unknown)
            | Kind::Wildcard
            | Kind::Constant
            | Kind::Folded => match check(body, stack) {
                // The search goes on without it.
                Verdict::Invalid { .. } => NEVER(),
                Verdict::Ok if matches!(kind, Kind::Folded) => {
                    // The index lowers the expression, `\D` too.
                    regex(Case::Simple, &body.to_lowercase())
                }
                Verdict::Ok => regex(Case::Exact, body),
                _ => asked(),
            },
            Kind::Either(other, why) => {
                let whole = self.regexp(field, &Kind::Whole(Ty::Unknown), body);
                Predicate::open(why, whole, self.regexp(field, other, body))
            }
            Kind::Whole(_) | Kind::Words | Kind::Other => asked(),
        }
    }

    /// `field:[low TO high]`.
    fn range(&self, field: &Field, kind: &Kind, low: &Bound, high: &Bound) -> Predicate {
        let asked = || {
            let text = |of: &Bound| {
                of.text
                    .as_deref()
                    .map_or_else(|| Term::text("*"), Term::text)
            };
            boxed("range", vec![field.of.again(), text(low), text(high)])
        };
        let open = low.text.is_none() && high.text.is_none();
        let ascii = |of: &Bound| of.text.as_deref().is_none_or(str::is_ascii);
        let ty = match kind {
            // A `wildcard` field leaves out a value that begins past U+00FF where no
            // end is above it, and such an end itself.
            Kind::Wildcard if high.text.is_none() || !ascii(low) || !ascii(high) => {
                return asked();
            }
            Kind::Words if open => return words::any(&field.of),
            Kind::Whole(_) | Kind::Constant | Kind::Folded | Kind::Stamp if open => {
                return Predicate::present(field.of.again());
            }
            Kind::Wildcard | Kind::Constant => Ty::Text,
            Kind::Whole(ty) => *ty,
            Kind::Stamp => Ty::Time,
            Kind::Either(other, why) => {
                let whole = self.range(field, &Kind::Whole(Ty::Unknown), low, high);
                return Predicate::open(why, whole, self.range(field, other, low, high));
            }
            Kind::Folded | Kind::Words | Kind::Other => return asked(),
        };
        // The index moves an end that is an empty text to the next one.
        let empty = |bound: &Bound| bound.text.as_deref() == Some("");
        if matches!(ty, Ty::Text | Ty::Unknown) && (empty(low) || empty(high)) {
            return asked();
        }
        let version = self.unknown("version", &field.name);
        let mut ends = Vec::new();
        for (bound, order) in [
            (low, if low.within { Order::Ge } else { Order::Gt }),
            (high, if high.within { Order::Le } else { Order::Lt }),
        ] {
            let Some(text) = &bound.text else { continue };
            let read = match kind {
                Kind::Stamp => stamp(text),
                _ => reads(text, false, ty),
            };
            match read {
                Read::Never => return NEVER(),
                Read::As(is, readings) => ends.push((order, is, readings)),
            }
        }
        let both = ends.len() > 1;
        let of = if both {
            Term::element("v")
        } else {
            field.of.again()
        };
        let of = Val::new(of, ty);
        let ends = ends
            .into_iter()
            .map(|(order, is, readings)| ordered(&of, order, &is, readings, &version));
        if both {
            // One value is between the two.
            let between = Predicate::all(ends.collect());
            Predicate::settle(Predicate::some(field.of.again(), "v", between))
        } else {
            any_of(ends.collect())
        }
    }
}

fn val(field: &Field, ty: Ty) -> Val {
    Val::new(field.of.again(), ty)
}

/// How Graylog keeps a field.
fn graylog(name: &str, either: impl Fn(Kind, &str) -> Kind) -> Kind {
    match name {
        "timestamp" => Kind::Stamp,
        "message" | "full_message" => Kind::Words,
        "source" => Kind::Folded,
        // Of the index, or of the server that took the message.
        "streams" => Kind::Other,
        _ if name.starts_with(['_']) || name.starts_with("gl2_") => Kind::Other,
        _ => match opentide_lucene::graylog_schema::field(name) {
            Some(field) if field.is_analyzed() => either(Kind::Words, "schema"),
            Some(field) if field.is_lowercase() => either(Kind::Folded, "schema"),
            _ => Kind::Whole(Ty::Unknown),
        },
    }
}

/// `>=5`: the operator, and what follows it.
fn one_sided(text: &str) -> Option<(Order, &str)> {
    [
        (">=", Order::Ge),
        ("<=", Order::Le),
        (">", Order::Gt),
        ("<", Order::Lt),
    ]
    .into_iter()
    .find_map(|(sign, order)| {
        let rest = text.strip_prefix(sign)?;
        // `>=` alone is all after `=`.
        (sign.len() == 1 || !rest.is_empty()).then_some((order, rest))
    })
}

fn text_after(text: &str) -> &str {
    one_sided(text).map_or(text, |(_, rest)| rest)
}

/// What a text is to a field.
enum Read {
    /// Nothing the field has: the clause finds nothing.
    Never,
    /// A literal, and what it may stand for.
    As(Literal, Vec<Reading>),
}

/// A text as a value of a type. The index does not fail for one that is none, as
/// it does for Kibana's own language.
fn reads(text: &str, quoted: bool, ty: Ty) -> Read {
    let number = |text: &str| {
        let is = Literal::Text(text.to_owned());
        let readings = is.beside(Ty::Double);
        let read = !readings.iter().any(|r| matches!(r, Reading::Unread));
        read.then_some((is, readings))
    };
    let unread = || Read::As(Literal::Text(text.to_owned()), vec![Reading::Unread]);
    match ty {
        Ty::Int | Ty::Long => {
            let small = |of: f64| ty != Ty::Int || of.abs() < 2_147_483_649.0;
            let within = text.parse().is_ok_and(small);
            if beyond(text) || !within || number(text).is_none() {
                return Read::Never;
            }
        }
        Ty::Double => {
            // The index may keep the 24 bits of a `float`.
            let digits = text.bytes().filter(u8::is_ascii_digit).count();
            if digits > 6 && number(text.trim()).is_some() {
                return unread();
            }
            // Java reads the suffixes of its own literals, and blanks around.
            let text = text.trim();
            let plain = text.strip_suffix(['d', 'D', 'f', 'F']);
            let plain = plain.filter(|t| !t.starts_with("0x")).unwrap_or(text);
            return match number(plain) {
                Some((is, readings)) => Read::As(is, readings),
                None if text.contains(['x', 'X']) => unread(),
                None => Read::Never,
            };
        }
        Ty::Bool if !matches!(text, "true" | "false") => return Read::Never,
        Ty::Unknown if odd_network(text) && network(text) => return unread(),
        Ty::Ip if odd_network(text) || text.contains('%') => return unread(),
        Ty::Ip | Ty::Time => {
            let (is, readings) = literal(text, true, ty);
            if !readings.iter().any(|r| matches!(r, Reading::Unread)) {
                return Read::As(is, readings);
            }
            let digits = text.trim_start_matches('-');
            if ty == Ty::Time && text.starts_with('-') && digits.len() == 4 {
                // A year before the first.
                return unread();
            }
            let short = !digits.is_empty() && digits.bytes().all(|b| b.is_ascii_digit());
            let parted = digits.bytes().all(|b| b.is_ascii_digit() || b == b'.');
            if ty == Ty::Time && short {
                // Milliseconds, but for the four digits of a year.
                let is = text.parse().map_or_else(|_| is, Literal::Int);
                let readings = is.beside(ty);
                return Read::As(is, readings);
            }
            let dated = digits.len() > 4 && digits.bytes().take(4).all(|b| b.is_ascii_digit());
            let maths = text.starts_with("now") || text.contains("||");
            return if ty == Ty::Time && (dated || maths || parted) {
                unread()
            } else {
                Read::Never
            };
        }
        _ => {}
    }
    let (is, readings) = literal(text, quoted, ty);
    Read::As(is, readings)
}

/// Whether a text is an address and a length, whatever that is.
fn network(text: &str) -> bool {
    let at = text.split_once('/').map(|(at, _)| at);
    at.is_some_and(|at| at.parse::<std::net::IpAddr>().is_ok())
}

/// A regular expression whose groups have no options: a `?` after a parenthesis is
/// itself. `None` where that may be within quotes.
fn grouped(body: &str) -> Option<String> {
    let mut out = String::new();
    let (mut escaped, mut opened, mut any) = (false, false, false);
    for c in body.chars() {
        if opened && c == '?' {
            out.push('\\');
            any = true;
        }
        out.push(c);
        opened = c == '(' && !escaped;
        escaped = c == '\\' && !escaped;
    }
    (!any || !body.contains('"')).then_some(out)
}

/// A text as a time of Graylog's own field, whose one format is
/// `2024-03-06 10:17:36.123`.
fn stamp(text: &str) -> Read {
    let shape: String = text
        .chars()
        .map(|c| if c.is_ascii_digit() { '0' } else { c })
        .collect();
    let maths = text.starts_with("now") || text.contains("||");
    if shape == "0000-00-00 00:00:00.000" {
        let as_iso = text.replace(' ', "T");
        if instant(&as_iso).is_some() {
            return reads(&as_iso, true, Ty::Time);
        }
    }
    if maths {
        reads(text, true, Ty::Time)
    } else {
        Read::Never
    }
}

/// A pattern whose wildcards are `*` and `?`.
fn pattern(bits: &[Bit]) -> String {
    bits.iter()
        .map(|bit| match bit {
            Bit::Is(text) => literally(text).replace('?', r"\?"),
            Bit::Run => "*".to_owned(),
            Bit::One => "?".to_owned(),
        })
        .collect()
}

/// The texts between the `*` of a pattern. `None` where it has a `?`.
fn pieces(bits: &[Bit]) -> Option<Vec<String>> {
    let mut pieces = vec![String::new()];
    for bit in bits {
        match bit {
            Bit::Is(text) => pieces.last_mut()?.push_str(text),
            Bit::Run => pieces.push(String::new()),
            Bit::One => return None,
        }
    }
    Some(pieces)
}

/// A query as a box shows it.
fn written(query: &Query) -> String {
    match query {
        Query::Text { text, .. } => text.clone(),
        Query::Like(bits) => pattern(bits),
        Query::Regexp(body) => format!("/{body}/"),
        Query::Range(low, high) => {
            let of = |b: &Bound| b.text.clone().unwrap_or_else(|| "*".to_owned());
            format!("{} TO {}", of(low), of(high))
        }
    }
}
