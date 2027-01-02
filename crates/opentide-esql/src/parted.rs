//! A `STATS` whose aggregates read a key that it computes, or whose fields compute with a key,
//! in the commands that Elasticsearch makes of it.
//!
//! `STATS c = COUNT_DISTINCT(u) BY u = TO_LOWER(u)` is `EVAL u = TO_LOWER(u) | STATS c =
//! COUNT_DISTINCT(u) BY u`: a key that is computed is a column before a row is counted, and
//! hides the one of its name (`ReplaceAggregateNestedExpressionWithEval.java`). `STATS x =
//! COUNT(*) + k BY k` is `STATS n = COUNT(*) BY k | EVAL x = n + k | DROP n`: the engine has only
//! aggregates in a `STATS`, and computes with them after it
//! (`ReplaceAggregateAggExpressionWithEval.java`). Measured on 9.5.6 (`BY u=TO_LOWER(u)` in
//! the cases of `opentide-lower`).
//!
//! A `STATS` that needs neither stays as it is, one that is not read so too: the lowering asks
//! the engine of it. So is an `INLINE STATS` that computes with a key, where the key may be a
//! list.
//!
//! Verus: out of scope (rule 5): where the parts of a `STATS` are worked out mirrors
//! Elasticsearch's optimizer

use opentide_core::ByteSpan;

use crate::reading::{Call, Does, Expr, Field, Kind, Pattern, Says, Source, Stats, Step, Title};

/// What the column of an aggregate that a field computes with is called until the field is
/// worked out. A `STATS` that names such a column itself stays as it is.
const HELPER: &str = "stats part ";

/// The steps that stand for one that a query writes.
pub(crate) fn parted(step: Step, query: &str) -> Vec<Step> {
    let Does::Stats(stats) = &step.does else {
        return vec![step];
    };
    let Some(made) = commands(stats, query) else {
        return vec![step];
    };
    let (first, last) = step.names;
    let mut is_past = false;
    made.into_iter()
        .map(|does| {
            let is_own = matches!(does, Does::Stats(_));
            is_past |= is_own;
            let names = match (is_own, is_past) {
                (true, _) => step.names,
                (_, false) => (first, first),
                _ => (last, last),
            };
            Step {
                at: step.at,
                does,
                names,
            }
        })
        .collect()
}

/// Whether the rows of a source are a time series, whose `STATS` is another command.
pub(crate) fn is_series(of: &Source) -> bool {
    of.is_series
        || of.subqueries.iter().any(|of| match of.steps.first() {
            Some(Step {
                does: Does::From(of),
                ..
            }) => is_series(of),
            _ => false,
        })
}

/// The keys of a `STATS`.
struct Keys<'a> {
    of: &'a [Field],
    titles: Vec<String>,
    query: &'a str,
}

impl Keys<'_> {
    /// The keys that are worked out of a row.
    fn computed(&self) -> impl Iterator<Item = (&Field, &String)> {
        let of = self.of.iter().zip(&self.titles);
        of.filter(|(key, name)| !is_name(&key.value, name))
    }

    /// The key that an expression outside of an aggregate is: the one that it names, else the
    /// last of those that say the same. What names a computed key reads that key, so it says
    /// not what a key says of the row.
    fn of(&self, of: &Expr) -> Option<&String> {
        let named = self.titles.iter().find(|name| is_name(of, name));
        if named.is_some() || self.computed().any(|(_, name)| is_within(of, name)) {
            return named;
        }
        let mut all = self.of.iter().zip(&self.titles);
        let key = all.rfind(|(key, _)| is_same(of, &key.value, self.query));
        key.map(|(_, name)| name)
    }

    /// Whether an expression is no aggregate alone, and a key is a part of it outside of one.
    fn in_parts(&self, of: &Expr) -> bool {
        !is_aggregate(of)
            && (self.of(of).is_some()
                || parts(of).is_some_and(|parts| parts.iter().any(|of| self.in_parts(of))))
    }

    /// Whether an aggregate of a field reads a computed key.
    fn in_aggregates(&self, field: &Field) -> bool {
        let only = field.only.as_ref();
        self.computed().any(|(_, name)| {
            aggregates_read(&field.value, name) || only.is_some_and(|only| names_it(only, name))
        })
    }

    /// The `EVAL` that makes columns of the computed keys; `None` where it is not one.
    fn first(&self) -> Option<Vec<Field>> {
        let mut first: Vec<Field> = Vec::new();
        for (key, name) in self.computed() {
            // Each key reads the row as it was, and an `EVAL` what it set before too.
            let is_reset = first
                .iter()
                .any(|of| matches!(&of.name, Title::Name(set) if names_it(&key.value, set)));
            if is_reset || !is_scalar(&key.value) {
                return None;
            }
            first.push(Field {
                name: Title::Name(name.clone()),
                ..key.clone()
            });
        }
        Some(first)
    }
}

/// Whether an expression gives no list, whatever it reads: a list makes it null.
fn is_one(of: &Expr) -> bool {
    matches!(
        of.says,
        Says::Chain(..) | Says::Minus(_) | Says::Compare(..) | Says::IsNull(..)
    )
}

/// What a query writes at a place.
fn text(query: &str, at: ByteSpan) -> &str {
    query.get(at.start..at.end).unwrap_or_default()
}

/// What the columns of fields are called; `None` where a parameter says it.
fn titles(of: &[Field], query: &str) -> Option<Vec<String>> {
    of.iter()
        .map(|field| match &field.name {
            Title::Name(name) => Some(name.clone()),
            Title::Text => Some(text(query, field.at).to_owned()),
            Title::Parameter => None,
        })
        .collect()
}

/// The commands of a `STATS`; `None` where it is one.
fn commands(stats: &Stats, query: &str) -> Option<Vec<Does>> {
    let names = titles(&stats.gives, query)?;
    let keys = Keys {
        of: &stats.by,
        titles: titles(&stats.by, query)?,
        query,
    };
    let is_twice = |(n, name): (usize, &String)| keys.titles[..n].contains(name);
    if keys.titles.iter().enumerate().any(is_twice)
        || keys
            .titles
            .iter()
            .chain(&names)
            .any(|name| name.starts_with(HELPER))
    {
        return None;
    }
    // A field that a key or a later field of its name hides is not worked out. `opentide-lower`
    // leaves it out where both are in the `STATS`.
    let is_hidden: Vec<bool> = (0..names.len())
        .map(|n| {
            let mut later = stats.gives.iter().zip(&names).skip(n + 1);
            keys.titles.contains(&names[n])
                || later.any(|(field, name)| *name == names[n] && !keys.in_parts(&field.value))
        })
        .collect();
    let is_read = stats
        .gives
        .iter()
        .zip(&is_hidden)
        .any(|(field, is_hidden)| !is_hidden && keys.in_aggregates(field));
    let before = if is_read { keys.first()? } else { Vec::new() };
    let (mut gives, mut after) = (Vec::new(), Vec::new());
    for ((field, name), is_hidden) in stats.gives.iter().zip(&names).zip(&is_hidden) {
        if *is_hidden || !keys.in_parts(&field.value) {
            gives.push(field.clone());
            continue;
        }
        let mut value = field.value.clone();
        let from = gives.len();
        if !take_out(&mut value, &keys, field, &mut gives)
            || field.only.is_some() && gives.len() == from
        {
            return None;
        }
        after.push(Field {
            at: field.at,
            name: Title::Name(name.clone()),
            value,
            only: None,
            is_filter: false,
        });
    }
    let is_bare = gives.len() == is_hidden.iter().filter(|is| **is).count();
    if before.is_empty() && after.is_empty() {
        return None;
    }
    // Elasticsearch computes with a key once for each group and then joins. So a row whose key is
    // a list gets what each of its groups has, and an `EVAL` after it would read the list.
    let is_alone = stats.by.iter().all(|key| is_one(&key.value));
    if stats.is_inline && (is_bare || !after.is_empty() && !is_alone) {
        return None;
    }
    let helpers = helpers(&gives);
    let by = if before.is_empty() {
        stats.by.clone()
    } else {
        let all = stats.by.iter().zip(&keys.titles);
        all.map(|(field, name)| column(field, name)).collect()
    };
    let mut made = Vec::new();
    if !before.is_empty() {
        made.push(Does::Eval(before));
    }
    made.push(Does::Stats(Stats {
        is_inline: stats.is_inline,
        gives,
        by,
    }));
    if !after.is_empty() {
        made.push(Does::Eval(after));
    }
    if !helpers.is_empty() {
        made.push(Does::Drop(helpers));
    }
    Some(made)
}

/// The helper columns that a `STATS` gives.
fn helpers(gives: &[Field]) -> Vec<Pattern> {
    gives
        .iter()
        .filter_map(|field| match &field.name {
            Title::Name(name) if name.starts_with(HELPER) => Some(Pattern {
                at: field.at,
                name: Some(name.clone()),
                pieces: vec![name.clone()],
            }),
            _ => None,
        })
        .collect()
}

/// A key as the column that it is once it was worked out.
fn column(of: &Field, name: &str) -> Field {
    Field {
        at: of.at,
        name: Title::Name(name.to_owned()),
        value: named(&of.value, name),
        only: None,
        is_filter: false,
    }
}

/// A column in the place of an expression.
fn named(of: &Expr, name: &str) -> Expr {
    Expr {
        at: of.at,
        outer: of.outer,
        has_parameter: of.has_parameter,
        has_name: true,
        says: Says::Name(Some(name.to_owned())),
    }
}

/// Whether an expression is the column of this name.
fn is_name(of: &Expr, name: &str) -> bool {
    matches!(&of.says, Says::Name(Some(own)) if own == name)
}

/// The expressions that one is made of; `None` where not all of them are read.
fn parts(of: &Expr) -> Option<Vec<&Expr>> {
    Some(match &of.says {
        Says::Null
        | Says::Bool(_)
        | Says::Number(_)
        | Says::Text(_)
        | Says::Interval(..)
        | Says::Name(Some(_))
        | Says::Star => Vec::new(),
        Says::List(items) => items.iter().map(|(_, of)| of).collect(),
        Says::Minus(of) | Says::Cast(of, _) | Says::Not(of) | Says::IsNull(of, _) => vec![of],
        Says::Chain(first, rest) => std::iter::once(&**first)
            .chain(rest.iter().map(|(_, of)| of))
            .collect(),
        Says::Call(call) => call.args.iter().collect(),
        Says::All(parts) | Says::Any(parts) => parts.iter().collect(),
        Says::Compare(_, a, b) | Says::Match(a, b) => vec![a, b],
        Says::In(of, _, among) => std::iter::once(&**of).chain(among).collect(),
        Says::Like(like) => std::iter::once(&*like.of).chain(&like.patterns).collect(),
        Says::InQuery(..)
        | Says::InTuples(..)
        | Says::Name(None)
        | Says::Parameter
        | Says::Options
        | Says::Deep
        | Says::Broken => return None,
    })
}

/// Whether an expression names a column, where all of it is read.
fn is_within(of: &Expr, name: &str) -> bool {
    is_name(of, name) || parts(of).is_some_and(|parts| parts.iter().any(|of| is_within(of, name)))
}

/// Whether an expression may name a column.
fn names_it(of: &Expr, name: &str) -> bool {
    is_name(of, name) || parts(of).is_none_or(|parts| parts.iter().any(|of| names_it(of, name)))
}

/// Whether an aggregate in an expression may name a column.
fn aggregates_read(of: &Expr, name: &str) -> bool {
    if is_aggregate(of) {
        return names_it(of, name);
    }
    parts(of).is_some_and(|parts| parts.iter().any(|of| aggregates_read(of, name)))
}

/// Whether an expression is an aggregate.
fn is_aggregate(of: &Expr) -> bool {
    matches!(&of.says, Says::Call(call) if matches!(call.kind, Kind::Aggregate))
}

/// Whether an expression is worked out of one row: `CATEGORIZE` reads them all.
fn is_scalar(of: &Expr) -> bool {
    let is_own = match &of.says {
        Says::Call(Call { name, kind, .. }) => matches!(kind, Kind::Scalar) && name != "categorize",
        _ => true,
    };
    is_own && parts(of).is_some_and(|parts| parts.iter().all(|of| is_scalar(of)))
}

/// Puts a column in the place of each key and of each aggregate of an expression, and adds
/// those aggregates to what the `STATS` gives. Whether nothing else of it reads a column.
fn take_out(of: &mut Expr, keys: &Keys<'_>, field: &Field, gives: &mut Vec<Field>) -> bool {
    if let Some(name) = keys.of(of) {
        *of = named(of, name);
        return true;
    }
    if is_aggregate(of) {
        let name = format!("{HELPER}{}", gives.len());
        let column = named(of, &name);
        gives.push(Field {
            at: field.at,
            name: Title::Name(name),
            value: std::mem::replace(of, column),
            only: field.only.clone(),
            is_filter: field.is_filter,
        });
        return true;
    }
    let mut put = |of: &mut Expr| take_out(of, keys, field, gives);
    let is_read = match &mut of.says {
        Says::Null | Says::Bool(_) | Says::Number(_) | Says::Text(_) | Says::Interval(..) => {
            return true;
        }
        Says::Minus(of) | Says::Cast(of, _) | Says::Not(of) | Says::IsNull(of, _) => put(of),
        Says::Chain(first, rest) => put(first) && rest.iter_mut().all(|(_, of)| put(of)),
        Says::Call(call) => call.args.iter_mut().all(put),
        Says::All(parts) | Says::Any(parts) => parts.iter_mut().all(put),
        Says::Compare(_, a, b) => put(a) && put(b),
        Says::In(of, _, among) => put(of) && among.iter_mut().all(put),
        Says::Like(like) => put(&mut like.of) && like.patterns.iter_mut().all(put),
        _ => false,
    };
    of.has_name |= parts(of).is_some_and(|parts| parts.iter().any(|of| of.has_name));
    is_read
}

/// Whether two expressions say the same, wherever they are written.
///
/// Two `?` are two parameters, and two `?name` are one. `??name` may be a column.
fn is_same(one: &Expr, other: &Expr, query: &str) -> bool {
    if matches!((&one.says, &other.says), (Says::Parameter, Says::Parameter)) {
        let own = text(query, one.at);
        let name = own.strip_prefix('?').unwrap_or_default();
        return !name.is_empty() && !name.starts_with('?') && own == text(query, other.at);
    }
    let (Some(a), Some(b)) = (parts(one), parts(other)) else {
        return false;
    };
    let says = match (&one.says, &other.says) {
        (Says::List(a), Says::List(b)) => {
            a.len() == b.len() && a.iter().zip(b).all(|((a, _), (b, _))| a == b)
        }
        (Says::Minus(_), Says::Minus(_))
        | (Says::Not(_), Says::Not(_))
        | (Says::All(_), Says::All(_))
        | (Says::Any(_), Says::Any(_)) => true,
        (Says::Cast(_, a), Says::Cast(_, b)) => a == b,
        (Says::IsNull(_, a), Says::IsNull(_, b)) | (Says::In(_, a, _), Says::In(_, b, _)) => a == b,
        (Says::Chain(_, a), Says::Chain(_, b)) => {
            a.len() == b.len() && a.iter().zip(b).all(|((a, _), (b, _))| a == b)
        }
        (Says::Call(a), Says::Call(b)) => a.name == b.name,
        (Says::Compare(a, ..), Says::Compare(b, ..)) => a == b,
        (Says::Like(a), Says::Like(b)) => a.is_not == b.is_not && a.is_regex == b.is_regex,
        (a, b) => a == b && is_leaf(a),
    };
    says && a.len() == b.len() && a.iter().zip(b).all(|(a, b)| is_same(a, b, query))
}

/// Whether what is said holds no expression, so that it says all.
fn is_leaf(of: &Says) -> bool {
    matches!(
        of,
        Says::Null
            | Says::Bool(_)
            | Says::Number(_)
            | Says::Text(_)
            | Says::Interval(..)
            | Says::Name(_)
            | Says::Star
    )
}
