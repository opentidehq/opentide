//! The module a JSON value is the form of: terms, predicates and plan nodes.
//!
//! Each function here reads what the one of its name in
//! `opentide_semantics::form` defines, and is proved to give just that. They
//! call each other once for each level a value nests, and `deep` counts the
//! levels that are left.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::{get, needs_case};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form::{self, depth, readers};
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::each_once;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
use opentide_semantics::truth::Truth;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
use opentide_semantics::words::{
    Algorithm, As, BoxRows, Case, Charset, Clash, Clock, DateCount, DatePart, DateUnit, Depends,
    Dialect, Dir, DropKeep, Edge, Edges, Elements, Fraction, Half, JoinKind, KeepTies, ListKey,
    Maps, Method, MissingKey, Negative, NoMatch, OfOne, OnEmpty, OnFail, OnFailure, OnUrlFail,
    Over, PastApply, PastGroups, PastKeep, PastLength, PickKind, Place, Plus, Quantor, Quotient,
    Repeats, Span, StepTies, TextSide, TextUnit, Whole, Wildcards, WordPart,
};

use crate::constant::{constant, plain};
use crate::dated::{is_format, is_read_format};
use crate::json::{Json, Kind};
#[cfg(verus_keep_ghost)]
use crate::json::{json, jsons, members};
use crate::module::*;
use crate::read::characters;
#[cfg(verus_keep_ghost)]
use crate::rules::first_names;
use crate::rules::is_percent;
use crate::shape::*;
use crate::value::Value;
#[cfg(verus_keep_ghost)]
use crate::value::value_of;
#[cfg(verus_keep_ghost)]
use crate::view::*;

/// A function that reads a part: what the definition has for it, and what the
/// part is to the definition. `$deep` is how many levels the values inside may
/// nest, `$rank` orders the functions that call each other on one value.
macro_rules! part {
    (
        $(#[$doc:meta])*
        $name:ident($j:ident, $deep:ident, $rank:literal) -> $of:ty,
        $spec:expr, $it:ident => $view:expr, $body:block
    ) => {
        $(#[$doc])*
        #[verus_verify(spinoff_prover, rlimit(20))]
        #[verus_spec(r =>
            requires
                sound(*$j),
                depth(json(*$j)) <= $deep + 1,
            ensures
                match r {
                    Ok($it) => $spec == Some($view),
                    Err(_) => $spec is None,
                },
            decreases $deep, $rank as int,
        )]
        pub(crate) fn $name($j: &Json, $deep: usize) -> Result<$of, Problem> {
            let _ = $deep;
            $body
        }
    };
}

pub(crate) use part;

/// A term, predicate or plan, one level further in.
macro_rules! nested {
    ($(#[$doc:meta])* $name:ident -> $of:ty, $read:ident, $it:ident => $view:expr, $form:ident) => {
        $(#[$doc])*
        #[verus_spec(r =>
            requires
                sound(*j),
                depth(json(*j)) <= deep,
            ensures
                match r {
                    Ok($it) => (readers(deep as nat).$read)(json(*j)) == Some($view),
                    Err(_) => (readers(deep as nat).$read)(json(*j)) is None,
                },
            decreases deep, 0int,
        )]
        pub(crate) fn $name(j: &Json, deep: usize) -> Result<$of, Problem> {
            proof! {
                lemma_some_depth(json(*j));
                reveal(form::readers);
            }
            $form(j, deep - 1)
        }
    };
}

nested! {
    /// A term.
    term -> Term, term, it => term_of(it), term_form
}
nested! {
    /// A predicate.
    predicate -> Predicate, predicate, it => predicate_of(it), predicate_form
}
nested! {
    /// A plan node.
    plan -> Plan, plan, it => plan_of(it), plan_form
}

list! {
    /// Terms.
    terms[](deep, 1) -> Term, term, readers(deep as nat).term,
    j => form::all_of(json(*j), readers(deep as nat).term), v => term_of(v), all => terms_of(all)
}
list! {
    /// Predicates.
    predicates[](deep, 1) -> Predicate, predicate, readers(deep as nat).predicate,
    j => form::all_of(json(*j), readers(deep as nat).predicate), v => predicate_of(v), all => predicates_of(all)
}
by_name! {
    /// Plans by their names.
    plans_by_name(deep, 1) -> Plan, plan, readers(deep as nat).plan,
    j => form::by_names(json(*j), readers(deep as nat).plan), v => plan_of(v), all => named_plans_of(all)
}
list! {
    /// Plans.
    plans[](deep, 1) -> Plan, plan, readers(deep as nat).plan,
    j => form::all_of(json(*j), readers(deep as nat).plan), v => plan_of(v), all => plans_of(all)
}

/// A list of two things.
#[verus_spec(r =>
    requires
        sound(*j),
    ensures
        match r {
            Ok((a, b)) => json(*j) matches formal::Json::List(of) && of.len() == 2 && of[0] == json(*a)
                && of[1] == json(*b) && inside(*a, *j) && inside(*b, *j),
            Err(_) => !(json(*j) matches formal::Json::List(of) && of.len() == 2),
        },
)]
fn both(j: &Json) -> Result<(&Json, &Json), Problem> {
    proof! { lemma_inside(*j); }
    if let Kind::List(of) = &j.kind {
        if of.len() == 2 {
            return Ok((&of[0], &of[1]));
        }
    }
    Err(wrong(j, "a list of two is expected"))
}

part! {
    /// A name with its term.
    column(j, deep, 1) -> (String, Term),
    form::two(json(*j), |n: formal::Json| form::a_name(n), readers(deep as nat).term), it => (it.0.view(), term_of(it.1)), {
        let (a, b) = both(j)?;
        Ok((name(a)?, term(b, deep)?))
    }
}
list! {
    /// `[name, term]` pairs.
    columns[](deep, 2) -> (String, Term), column,
    |p: formal::Json| form::two(p, |n: formal::Json| form::a_name(n), readers(deep as nat).term),
    j => form::pairs(json(*j), readers(deep as nat).term), v => (v.0.view(), term_of(v.1)), all => columns_of(all)
}
part! {
    /// A case of a `choose`.
    case(j, deep, 1) -> (Predicate, Term),
    form::two(json(*j), readers(deep as nat).predicate, readers(deep as nat).term),
    it => (predicate_of(it.0), term_of(it.1)), {
        let (a, b) = both(j)?;
        Ok((predicate(a, deep)?, term(b, deep)?))
    }
}
list! {
    /// The cases of a `choose`.
    cases[](deep, 2) -> (Predicate, Term), case,
    |p: formal::Json| form::two(p, readers(deep as nat).predicate, readers(deep as nat).term),
    j => form::cases(readers(deep as nat), json(*j)), v => (predicate_of(v.0), term_of(v.1)), all => cases_of(all)
}
part! {
    /// Two terms that a join compares.
    equal(j, deep, 1) -> (Term, Term),
    form::two(json(*j), readers(deep as nat).term, readers(deep as nat).term),
    it => (term_of(it.0), term_of(it.1)), {
        let (a, b) = both(j)?;
        Ok((term(a, deep)?, term(b, deep)?))
    }
}
list! {
    /// All of them.
    equals[](deep, 2) -> (Term, Term), equal,
    |p: formal::Json| form::two(p, readers(deep as nat).term, readers(deep as nat).term),
    j => form::equals(readers(deep as nat), json(*j)), v => (term_of(v.0), term_of(v.1)), all => ends_of(all)
}
list! {
    /// Rows of terms.
    rows[](deep, 2) -> Vec<Term>, terms,
    |row: formal::Json| form::all_of(row, readers(deep as nat).term),
    j => form::rows(readers(deep as nat), json(*j)), v => terms_of(v), all => rows_of(all)
}

/// A name with another.
#[verus_spec(r =>
    requires
        sound(*j),
    ensures
        match r {
            Ok(it) => form::two(json(*j), |n: formal::Json| form::a_name(n), |n: formal::Json| form::a_name(n))
                == Some((it.0@, it.1@)),
            Err(_) => form::two(json(*j), |n: formal::Json| form::a_name(n), |n: formal::Json| form::a_name(n)) is None,
        },
)]
fn name_pair(j: &Json) -> Result<(String, String), Problem> {
    let (a, b) = both(j)?;
    Ok((name(a)?, name(b)?))
}
list! {
    /// Pairs of names.
    two_names[]() -> (String, String), name_pair,
    |p: formal::Json| form::two(p, |n: formal::Json| form::a_name(n), |n: formal::Json| form::a_name(n)),
    j => form::two_names(json(*j)), v => (v.0.view(), v.1.view()), all => renames_of(all)
}

/// The key options of an object, with its key's terms.
#[verus_spec(r =>
    requires
        sound(*j),
    ensures
        match r {
            Ok(it) => form::keyed(json(*j), terms_of(terms)) == Some(keyed_of(it)),
            Err(_) => form::keyed(json(*j), terms_of(terms)) is None,
        },
)]
pub(crate) fn keyed(j: &Json, terms: Vec<Term>) -> Result<Keyed, Problem> {
    let missing = may!(j, "missing_key", v => option::<MissingKey>(v)?);
    let list = or!(j, "list_key", v => option::<ListKey>(v)?, Choice::Set(ListKey::Whole));
    Ok(Keyed {
        terms,
        missing,
        list,
    })
}
part! {
    /// The key under `partition`.
    partition(j, deep, 2) -> Keyed, form::keyed_by(readers(deep as nat), json(*j), "partition".view()), it => keyed_of(it), {
        proof! { reveal(form::keyed_by); }
        let terms = must!(j, "partition", v => terms(v, deep)?);
        keyed(j, terms)
    }
}

part! {
    /// A key of an order.
    order_key(j, deep, 2) -> OrderKey, form::order_key(readers(deep as nat), json(*j)), it => order_key_of(it), {
        proof! { reveal(form::order_key); }
        keys_of!(exactly, j, "by", "dir", "missing");
        Ok(OrderKey {
            by: must!(j, "by", v => term(v, deep)?),
            dir: must!(j, "dir", v => option::<Dir>(v)?),
            missing: must!(j, "missing", v => option::<Place>(v)?),
        })
    }
}
list! {
    /// The keys of an order.
    order_keys[](deep, 3) -> OrderKey, order_key,
    |k: formal::Json| form::order_key(readers(deep as nat), k),
    j => form::order_keys(readers(deep as nat), json(*j)), v => order_key_of(v), all => order_of(all)
}
list! {
    /// Orders, the candidates of one that is open.
    orders[](deep, 4) -> Vec<OrderKey>, order_keys,
    |k: formal::Json| form::order_keys(readers(deep as nat), k),
    j => form::all_of(json(*j), |k: formal::Json| form::order_keys(readers(deep as nat), k)), v => order_of(v), all => orders_of(all)
}
choice! {
    /// An order, or open.
    order[](deep, 5) -> Vec<OrderKey>, order_keys, orders,
    |k: formal::Json| form::order_keys(readers(deep as nat), k),
    j => form::order(readers(deep as nat), json(*j)), c => ordering_of(c)
}

part! {
    /// The window a source reads.
    reach(j, deep, 6) -> Reach, form::reach(readers(deep as nat), json(*j)), it => reach_of(it), {
        proof! { reveal(form::reach); }
        proof! {
            reveal_strlit("run");
            reveal_strlit("all");
        }
        if let Kind::Str(s) = &j.kind {
            if s.as_str() == "run" {
                return Ok(Reach::Run);
            }
            if s.as_str() == "all" {
                return Ok(Reach::All);
            }
        }
        keys_of!(exactly, j, "from", "to");
        let from = must!(j, "from", v => term(v, deep)?);
        let to = must!(j, "to", v => term(v, deep)?);
        Ok(Reach::Between(from, to))
    }
}

part! {
    /// What starts a partition again: before a row, and after one.
    resets(j, deep, 6) -> (Option<Predicate>, Option<Predicate>),
    form::resets(readers(deep as nat), json(*j)), it => (maybe_predicate(it.0), maybe_predicate(it.1)), {
        proof! { reveal(form::resets); }
        keys_of!(exactly, j, "before", "after");
        let before = may!(j, "before", v => predicate(v, deep)?);
        let after = may!(j, "after", v => predicate(v, deep)?);
        if before.is_none() && after.is_none() {
            return Err(wrong(j, "a reset is before a row or after one"));
        }
        Ok((before, after))
    }
}

verus! {

/// A predicate that may be left out, as the definition has it.
pub open spec fn maybe_predicate(of: Option<Predicate>) -> Option<
    opentide_semantics::module::Predicate,
> {
    match of {
        Some(p) => Some(predicate_of(p)),
        None => None,
    }
}

} // verus!
/// The two ends of a frame of rows.
#[verus_spec(r =>
    requires
        sound(*j),
    ensures
        match r {
            Ok((from, to)) => form::ends(json(*j), |n: formal::Json| form::whole_number(n)) == Some((
                match from { Some(n) => Some(n as int), None => None },
                match to { Some(n) => Some(n as int), None => None },
            )),
            Err(_) => form::ends(json(*j), |n: formal::Json| form::whole_number(n)) is None,
        },
)]
fn row_ends(j: &Json) -> Result<(Option<i64>, Option<i64>), Problem> {
    let (a, b) = both(j)?;
    let from = match a.kind {
        Kind::Null => None,
        _ => Some(whole_number(a)?),
    };
    let to = match b.kind {
        Kind::Null => None,
        _ => Some(whole_number(b)?),
    };
    Ok((from, to))
}

/// The two ends of a frame of distances.
#[verus_spec(r =>
    requires
        sound(*j),
    ensures
        match r {
            Ok((from, to)) => form::ends(json(*j), |n: formal::Json| form::number_or_duration(n)) == Some((
                match from { Some(n) => Some(value_of(n)), None => None },
                match to { Some(n) => Some(value_of(n)), None => None },
            )),
            Err(_) => form::ends(json(*j), |n: formal::Json| form::number_or_duration(n)) is None,
        },
)]
fn span_ends(j: &Json) -> Result<(Option<Value>, Option<Value>), Problem> {
    let (a, b) = both(j)?;
    let from = match a.kind {
        Kind::Null => None,
        _ => Some(number_or_duration(a)?),
    };
    let to = match b.kind {
        Kind::Null => None,
        _ => Some(number_or_duration(b)?),
    };
    Ok((from, to))
}

part! {
    /// Which rows of the partition the aggregates of a window read.
    frame(j, deep, 6) -> Frame, form::frame(readers(deep as nat), json(*j)), it => frame_of(it), {
        proof! { reveal(form::frame); }
        if says(j, "all") {
            return Ok(Frame::All);
        }
        let Some(span) = find(j, "span") else {
            keys_of!(exactly, j, "rows");
            let (from, to) = must!(j, "rows", v => row_ends(v)?);
            return Ok(Frame::Rows(from, to));
        };
        proof! {
            lemma_key(json(*j), seq!["rows"@], "span"@);
            reveal_strlit("rows");
            reveal_strlit("span");
            assert(!seq!["rows"@].contains("span"@));
        }
        keys_of!(exactly, j, "span", "of", "edges", "rows");
        let (from, to) = span_ends(span)?;
        Ok(Frame::Span {
            from,
            to,
            of: must!(j, "of", v => term(v, deep)?),
            edges: must!(j, "edges", v => option::<Edges>(v)?),
            rows: may!(j, "rows", v => row_ends(v)?),
        })
    }
}

part! {
    /// A step of a `scan`.
    scan_step(j, deep, 6) -> (Predicate, Vec<(String, Term)>),
    form::scan_step(readers(deep as nat), json(*j)), it => (predicate_of(it.0), columns_of(it.1)), {
        proof! { reveal(form::scan_step); }
        keys_of!(exactly, j, "when", "set");
        let when = must!(j, "when", v => predicate(v, deep)?);
        let set = must!(j, "set", v => columns(v, deep)?);
        Ok((when, set))
    }
}
list! {
    /// The steps of a `scan`.
    scan_steps[](deep, 7) -> (Predicate, Vec<(String, Term)>), scan_step,
    |s: formal::Json| form::scan_step(readers(deep as nat), s),
    j => form::scan_steps(readers(deep as nat), json(*j)), v => (predicate_of(v.0), columns_of(v.1)), all => updates_of(all)
}

part! {
    /// A step of a sequence.
    step(j, deep, 6) -> Step, form::step(readers(deep as nat), json(*j)), it => step_of(it), {
        proof! { reveal(form::step); }
        keys_of!(exactly, j, "name", "input", "by", "where", "times", "within", "edge", "forbid", "ties");
        if find(j, "within").is_some() && find(j, "times").is_none() {
            return Err(wrong(j, "`within` needs `times`"));
        }
        let forbid = match find(j, "forbid") {
            Some(v) => match v.kind {
                Kind::Bool(true) => true,
                _ => return Err(wrong(v, "`forbid` is true, or left out")),
            },
            None => false,
        };
        Ok(Step {
            name: must!(j, "name", v => name(v)?),
            input: must!(j, "input", v => Box::new(plan(v, deep)?)),
            by: must!(j, "by", v => terms(v, deep)?),
            condition: may!(j, "where", v => predicate(v, deep)?),
            times: or!(j, "times", v => count(v)?, Choice::Set(1)),
            within: may!(j, "within", v => lasting(v)?),
            edge: may!(j, "edge", v => option::<Edge>(v)?),
            forbid,
            ties: may!(j, "ties", v => option::<StepTies>(v)?),
        })
    }
}
list! {
    /// The steps of a sequence.
    steps[](deep, 7) -> Step, step, |s: formal::Json| form::step(readers(deep as nat), s),
    j => form::steps(readers(deep as nat), json(*j)), v => step_of(v), all => steps_of(all)
}

part! {
    /// What may not come between the first row and the last.
    until(j, deep, 6) -> Until, form::until(readers(deep as nat), json(*j)), it => until_of(it), {
        proof! { reveal(form::until); }
        keys_of!(exactly, j, "input", "by", "edges");
        Ok(Until {
            input: must!(j, "input", v => Box::new(plan(v, deep)?)),
            by: must!(j, "by", v => terms(v, deep)?),
            edges: must!(j, "edges", v => option::<Edges>(v)?),
        })
    }
}

/// What a standard deviation or a variance is of, and what one row gives.
#[verus_spec(r =>
    requires
        sound(*j),
    ensures
        match r {
            Ok((over, one)) => form::need(json(*j), "over"@, |v: formal::Json| form::option::<Over>(v)) == Some(chosen(over))
                && form::unless(json(*j), "one"@, |v: formal::Json| form::option::<OfOne>(v), chosen(Choice::Set(OfOne::Missing))) == Some(chosen(one)),
            Err(_) => form::need(json(*j), "over"@, |v: formal::Json| form::option::<Over>(v)) is None
                || form::unless(json(*j), "one"@, |v: formal::Json| form::option::<OfOne>(v), chosen(Choice::Set(OfOne::Missing))) is None,
        },
)]
fn spread(j: &Json) -> Result<(Choice<Over>, Choice<OfOne>), Problem> {
    let over = must!(j, "over", v => option::<Over>(v)?);
    let one = or!(j, "one", v => option::<OfOne>(v)?, Choice::Set(OfOne::Missing));
    Ok((over, one))
}

/// Which aggregate, with the options that are its own.
#[verus_spec(r =>
    requires
        sound(*j),
    ensures
        match r {
            Ok(it) => form::agg(json(*j)) == Some(agg_of(it)),
            Err(_) => form::agg(json(*j)) is None,
        },
)]
fn agg(j: &Json) -> Result<Agg, Problem> {
    proof! { reveal(form::agg); }
    let which = must!(j, "agg", v => v);
    let Kind::Str(name) = &which.kind else {
        return Err(wrong(which, "the name of an aggregate is expected"));
    };
    let name = name.as_str();
    if name == "count" {
        Ok(Agg::Count)
    } else if name == "distinct" {
        Ok(Agg::Distinct)
    } else if name == "sum" {
        Ok(Agg::Sum)
    } else if name == "avg" {
        Ok(Agg::Avg)
    } else if name == "min" {
        Ok(Agg::Min)
    } else if name == "max" {
        Ok(Agg::Max)
    } else if name == "stdev" {
        let (over, one) = spread(j)?;
        Ok(Agg::Stdev(over, one))
    } else if name == "variance" {
        let (over, one) = spread(j)?;
        Ok(Agg::Variance(over, one))
    } else if name == "percentile" {
        let p = must!(j, "p", v => number(v)?);
        let method = must!(j, "method", v => option::<Method>(v)?);
        Ok(Agg::Percentile(p, method))
    } else if name == "first" {
        Ok(Agg::First)
    } else if name == "last" {
        Ok(Agg::Last)
    } else if name == "any" {
        Ok(Agg::Any)
    } else if name == "list" {
        Ok(Agg::List)
    } else if name == "set" {
        Ok(Agg::Distincts)
    } else if name == "row_number" {
        Ok(Agg::RowNumber)
    } else if name == "rank" {
        Ok(Agg::Rank)
    } else if name == "lag" {
        Ok(Agg::Lag(or!(j, "offset", v => natural(v)?, 1)))
    } else if name == "lead" {
        Ok(Agg::Lead(or!(j, "offset", v => natural(v)?, 1)))
    } else {
        Err(wrong(which, "there is no such aggregate"))
    }
}

/// Refuses the options of an aggregate that are not of their kind, also those
/// it does not read.
#[verus_spec(r =>
    requires
        sound(*j),
    ensures
        r is Ok <==> form::agg_options(json(*j)),
)]
fn agg_options(j: &Json) -> Result<(), Problem> {
    let _ = may!(j, "over", v => option::<Over>(v)?);
    let _ = may!(j, "one", v => option::<OfOne>(v)?);
    if let Some(v) = find(j, "p") {
        proof! { lemma_sound(*j); }
        if !is_percent(&number(v)?) {
            return Err(wrong(v, "a percentile is from 0 to 100"));
        }
    }
    let _ = may!(j, "method", v => option::<Method>(v)?);
    if let Some(v) = find(j, "offset") {
        if natural(v)? == 0 {
            return Err(wrong(v, "an offset is 1 at least"));
        }
    }
    Ok(())
}

/// Whether an aggregate may have this `empty`.
#[verus_spec(r =>
    ensures
        r == form::empty_fits(json(*v), agg_of(*agg)),
)]
fn empty_fits(v: &Json, agg: &Agg) -> bool {
    match agg {
        Agg::Sum | Agg::Avg | Agg::Min | Agg::Max => matches!(
            v.kind,
            Kind::Str(_) | Kind::Int(_) | Kind::Huge(..) | Kind::Real(_) | Kind::Bool(_)
        ),
        Agg::List | Agg::Distincts => says(v, "list") || says(v, "missing"),
        _ => false,
    }
}

/// Refuses an option that this aggregate does not take.
#[verus_spec(r =>
    requires
        sound(*j),
    ensures
        r is Ok <==> form::options_fit(json(*j), agg_of(*agg)),
)]
fn options_fit(j: &Json, agg: &Agg) -> Result<(), Problem> {
    if let Some(v) = find(j, "skip_missing") {
        if !matches!(agg, Agg::First | Agg::Last) {
            return Err(wrong(v, "`skip_missing` is for a `first` or a `last`"));
        }
    }
    if let Some(v) = find(j, "empty") {
        if !empty_fits(v, agg) {
            return Err(wrong(
                v,
                "`empty` is a plain value of a `sum`, `avg`, `min` or `max`, or `list` or `missing` of a `list` or `set`",
            ));
        }
    }
    if let Some(v) = find(j, "estimate") {
        proof! { lemma_sound(*j); }
        if let Some(v) = find(v, "rank_within") {
            if !matches!(agg, Agg::Percentile(..)) {
                return Err(wrong(v, "`rank_within` is for a `percentile`"));
            }
        }
    }
    Ok(())
}

/// The value of an aggregate with no value to read; `None` for an empty list.
#[verus_spec(r =>
    requires
        sound(*j),
    ensures
        form::on_nothing(json(*j), agg_of(*agg)) == match r {
            Some(v) => Some(value_of(v)),
            None => None,
        },
)]
fn on_nothing(j: &Json, agg: &Agg) -> Option<Value> {
    let lists = matches!(agg, Agg::List | Agg::Distincts);
    let Some(v) = find(j, "empty") else {
        return if lists { None } else { Some(Value::Missing) };
    };
    if says(v, "missing") {
        return Some(Value::Missing);
    }
    if lists && says(v, "list") {
        return None;
    }
    proof! { lemma_sound(*v); }
    Some(plain(v))
}

/// What a vendor says of an estimate.
#[verus_spec(r =>
    requires
        sound(*j),
    ensures
        match r {
            Ok(it) => form::estimate(json(*j)) == Some(estimate_of(it)),
            Err(_) => form::estimate(json(*j)) is None,
        },
)]
fn estimate(j: &Json) -> Result<Estimate, Problem> {
    proof! { reveal(form::estimate); }
    keys_of!(
        exactly,
        j,
        "exact_up_to",
        "close_up_to",
        "rank_within",
        "side",
        "typical"
    );
    proof! { lemma_inside(*j); }
    match &j.kind {
        Kind::Object(of) if of.len() <= 1 => {}
        _ => return Err(wrong(j, "an estimate has one guarantee at most")),
    }
    let exact_up_to = may!(j, "exact_up_to", v => natural(v)?);
    let _ = may!(j, "close_up_to", v => natural(v)?);
    let rank_within = may!(j, "rank_within", v => number(v)?);
    let _ = may!(j, "typical", v => number(v)?);
    proof! {
        reveal_strlit("low");
        reveal_strlit("high");
    }
    let low = match find(j, "side") {
        None => None,
        Some(v) => match &v.kind {
            Kind::Str(s) if s.as_str() == "low" => Some(true),
            Kind::Str(s) if s.as_str() == "high" => Some(false),
            _ => return Err(wrong(v, "a side is low or high")),
        },
    };
    Ok(Estimate {
        exact_up_to,
        rank_within,
        low,
    })
}

part! {
    /// An aggregate.
    aggregate(j, deep, 6) -> Aggregate, form::aggregate(readers(deep as nat), json(*j)), it => aggregate_of(it), {
        proof! { reveal(form::aggregate); }
        keys_of!(
            only, j, "name", "agg", "of", "where", "elements", "skip_missing", "empty", "over", "one", "p", "method",
            "order", "max", "offset", "estimate"
        );
        agg_options(j)?;
        let each = match find(j, "elements") {
            Some(v) => match &v.kind {
                Kind::Str(s) if s.as_str() == "each" => true,
                _ => return Err(wrong(v, "`elements` is each, or left out")),
            },
            None => false,
        };
        let name = must!(j, "name", v => name(v)?);
        let agg = agg(j)?;
        options_fit(j, &agg)?;
        let empty = on_nothing(j, &agg);
        Ok(Aggregate {
            name,
            agg,
            of: may!(j, "of", v => term(v, deep)?),
            condition: may!(j, "where", v => predicate(v, deep)?),
            each,
            skip_missing: or!(j, "skip_missing", v => option::<bool>(v)?, Choice::Set(true)),
            empty,
            order: may!(j, "order", v => order(v, deep)?),
            max: may!(j, "max", v => count(v)?),
            estimate: may!(j, "estimate", v => estimate(v)?),
        })
    }
}
list! {
    /// Aggregates.
    aggregates[](deep, 7) -> Aggregate, aggregate, |a: formal::Json| form::aggregate(readers(deep as nat), a),
    j => form::aggregates(readers(deep as nat), json(*j)), v => aggregate_of(v), all => aggregates_of(all)
}

/// Whether a value is `true`.
#[verus_spec(r =>
    ensures
        r == (json(*j) == formal::Json::Bool(true)),
)]
pub(crate) fn is_true(j: &Json) -> bool {
    matches!(j.kind, Kind::Bool(true))
}

/// Whether a value is `{"row": true}`, the whole row.
#[verus_spec(r =>
    requires
        sound(*j),
    ensures
        r == (json(*j) == formal::Json::Object(seq![("row"@, formal::Json::Bool(true))])),
)]
fn is_row(j: &Json) -> bool {
    proof! { lemma_inside(*j); }
    let Kind::Object(of) = &j.kind else {
        return false;
    };
    let r = of.len() == 1 && of[0].0.as_str() == "row" && is_true(&of[0].1);
    proof! {
        let row = seq![("row"@, formal::Json::Bool(true))];
        assert(row[0] == ("row"@, formal::Json::Bool(true)));
        if of@.len() == 1 {
            assert(members(of@)[0] == (of@[0].0@, json(of@[0].1)));
        }
        assert(row.len() == 1);
        if r {
            assert(members(of@) =~= row);
        } else {
            assert(members(of@) != row);
        }
    }
    r
}

/// An argument of a box.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        sound(*j),
        depth(json(*j)) <= deep,
    ensures
        match r {
            Ok(it) => form::argument(readers(deep as nat), json(*j)) == Some(argument_of(it)),
            Err(_) => form::argument(readers(deep as nat), json(*j)) is None,
        },
    decreases deep, 6int,
)]
fn argument(j: &Json, deep: usize) -> Result<Argument, Problem> {
    proof! { reveal(form::argument); }
    if is_row(j) {
        return Ok(Argument::Row);
    }
    if let Kind::List(_) = &j.kind {
        let (a, b) = both(j)?;
        return Ok(Argument::Term(Some(name(a)?), term(b, deep)?));
    }
    Ok(Argument::Term(None, term(j, deep)?))
}
list! {
    /// The arguments of a box.
    arguments[](deep, 7) -> Argument, argument, |a: formal::Json| form::argument(readers(deep as nat), a),
    j => form::arguments(readers(deep as nat), json(*j)), v => argument_of(v), all => arguments_of(all)
}

part! {
    /// A box's call and signature.
    opaque(j, deep, 8) -> Opaque, form::opaque(readers(deep as nat), json(*j)), it => opaque_of(it), {
        proof! { reveal(form::opaque); }
        let why = must!(j, "why", v => v);
        let known = match &why.kind {
            Kind::Str(s) => {
                let s = s.as_str();
                s == "closed" || s == "unresolved" || s == "unsupported" || s == "dynamic"
            }
            _ => false,
        };
        if !known {
            return Err(wrong(why, "`why` is closed, unresolved, unsupported or dynamic"));
        }
        Ok(Opaque {
            name: must!(j, "box", v => name(v)?),
            args: or!(j, "args", v => arguments(v, deep)?, no_arguments()),
            reads: or!(j, "reads", v => word::<Depends>(v)?, Depends::Outside),
            repeats: or!(j, "same_answer", v => word::<Repeats>(v)?, Repeats::Never),
            on_failure: may!(j, "on_failure", v => word::<OnFailure>(v)?),
            holds: may!(j, "holds", v => Box::new(predicate(v, deep)?)),
        })
    }
}

/// The group of a pattern that is captured.
#[verus_spec(r =>
    requires
        sound(*j),
    ensures
        match r {
            Ok(it) => form::capture_group(json(*j)) == Some(capture_group_of(it)),
            Err(_) => form::capture_group(json(*j)) is None,
        },
)]
fn capture_group(j: &Json) -> Result<CaptureGroup, Problem> {
    match &j.kind {
        Kind::Str(s) if s.as_str() == "named" => Ok(CaptureGroup::Named),
        Kind::Str(s) => Ok(CaptureGroup::Name(s.clone())),
        _ => Ok(CaptureGroup::Number(natural(j)?)),
    }
}

/// The flags of a pattern.
#[verus_spec(r =>
    ensures
        match r {
            Ok(it) => form::flags(json(*j)) == Some(it@),
            Err(_) => form::flags(json(*j)) is None,
        },
)]
fn flags(j: &Json) -> Result<String, Problem> {
    if let Kind::Str(s) = &j.kind {
        let all = characters(s.as_str());
        let mut i: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= all@.len(),
                all@ == s@,
                json(*j) == formal::Json::Str(s@),
                forall|k: int| 0 <= k < i ==> #[trigger] s@[k] == 's' || s@[k] == 'm' || s@[k] == 'x',
            decreases all@.len() - i,
        ))]
        while i < all.len() {
            if !matches!(all[i], 's' | 'm' | 'x') {
                proof! { assert(s@[i as int] == all@[i as int]); }
                return Err(wrong(j, "the flags are s, m and x"));
            }
            i += 1;
        }
        return Ok(s.clone());
    }
    Err(wrong(j, "the flags are a text"))
}

/// What a source reads where nothing says it.
#[verus_spec(r =>
    ensures
        reach_of(r) == opentide_semantics::module::Reach::Run,
)]
fn whole_run() -> Reach {
    Reach::Run
}

/// The default of a list: `$name` is an empty one, and `$view` what it is to
/// the definition.
macro_rules! none {
    ($(#[$doc:meta])* $name:ident -> $of:ty, $r:ident => $view:expr) => {
        $(#[$doc])*
        #[verus_spec($r =>
            ensures
                $view.len() == 0,
                $view == Seq::empty(),
        )]
        pub(crate) fn $name() -> Vec<$of> {
            let $r = Vec::new();
            proof! { assert($view =~= Seq::empty()); }
            $r
        }
    };
}

pub(crate) use none;

none! {
    /// No arguments.
    no_arguments -> Argument, r => arguments_of(r)
}
none! {
    /// No columns.
    no_columns -> (String, Term), r => columns_of(r)
}
none! {
    /// No names.
    no_names -> String, r => names_of(r)
}
none! {
    /// No terms.
    no_terms -> Term, r => terms_of(r)
}
none! {
    /// No plans.
    no_plans -> Plan, r => plans_of(r)
}

/// No names by names.
#[verus_spec(r =>
    ensures
        named(renames_of(r)) == Map::<Text, Text>::empty(),
        each_once(first_names(renames_of(r))),
)]
pub(crate) fn no_renames() -> Vec<(String, String)> {
    let r = Vec::new();
    proof! { lemma_none_named(renames_of(r)); reveal(each_once);
    assert(first_names(renames_of(r)).len() == 0); }
    r
}

/// The time zone where none is named.
#[verus_spec(r =>
    ensures
        option_of(r) == opentide_semantics::module::Choice::Set("UTC"@),
)]
fn utc() -> Choice<String> {
    proof! { reveal_strlit("UTC"); }
    Choice::Set("UTC".to_string())
}

/// What a missing argument of a `concat` does where nothing says it.
#[verus_spec(r =>
    ensures
        option_of(r) == opentide_semantics::module::Choice::Set("spread"@),
)]
fn spreads() -> Choice<String> {
    proof! { reveal_strlit("spread"); }
    Choice::Set("spread".to_string())
}

/// Says whether a member is one word.
#[verus_spec(r =>
    ensures
        r == (json(*j) == formal::Json::Str(word@)),
)]
pub(crate) fn says(j: &Json, word: &str) -> bool {
    match &j.kind {
        Kind::Str(s) => s.as_str() == word,
        _ => false,
    }
}

/// Which of several an open value is: its name, and its candidates' place.
#[verus_spec(r =>
    requires
        sound(*j),
    ensures
        match r {
            Ok((id, of)) => form::only(json(*j), seq!["open"@, "id"@, "reason"@, "example"@])
                && form::need(json(*j), "id"@, |v: formal::Json| form::a_name(v)) == Some(id@)
                && get(json(*j), "open"@) == Some(json(*of)) && inside(*of, *j),
            Err(_) => !(form::only(json(*j), seq!["open"@, "id"@, "reason"@, "example"@])
                && form::need(json(*j), "id"@, |v: formal::Json| form::a_name(v)) is Some
                && get(json(*j), "open"@) is Some),
        },
)]
fn open(j: &Json) -> Result<(String, &Json), Problem> {
    keys_of!(only, j, "open", "id", "reason", "example");
    let id = needed(j, "id")?;
    Ok((id, must!(j, "open", v => v)))
}

part! {
    /// An open term.
    open_term(j, deep, 2) -> Open<Term>, form::open_form(json(*j), readers(deep as nat).term), it => open_term_of(it), {
        let (id, of) = open(j)?;
        if says(of, "any") {
            return Ok(Open { id, candidates: None });
        }
        let all = terms(of, deep)?;
        if all.len() < 2 {
            return Err(wrong(of, "two candidates at least are expected, or `any`"));
        }
        Ok(Open { id, candidates: Some(all) })
    }
}
part! {
    /// An open predicate.
    open_predicate(j, deep, 2) -> Open<Predicate>,
    form::open_form(json(*j), readers(deep as nat).predicate), it => open_predicate_of(it), {
        let (id, of) = open(j)?;
        if says(of, "any") {
            return Ok(Open { id, candidates: None });
        }
        let all = predicates(of, deep)?;
        if all.len() < 2 {
            return Err(wrong(of, "two candidates at least are expected, or `any`"));
        }
        Ok(Open { id, candidates: Some(all) })
    }
}

part! {
    /// A term.
    term_form(j, deep, 30) -> Term, form::term_form(readers(deep as nat), json(*j)), it => term_of(it), {
        proof! { reveal(form::term_form); }
        if let Some(of) = find(j, "field") {
            keys_of!(only, j, "field", "of");
            return Ok(Term::Field(name(of)?, may!(j, "of", v => name(v)?)));
        }
        if find(j, "const").is_some() {
            keys_of!(only, j, "const", "type", "from");
            if let Some(from) = find(j, "from") {
                set_by(from)?;
            }
            return Ok(Term::Const(constant(j)?));
        }
        if find(j, "call").is_some() {
            let f = function_form(j, deep)?;
            let args = must!(j, "args", v => terms(v, deep)?);
            return match find(j, "lists") {
                None => Ok(Term::Call(f, args, false)),
                Some(lists) if says(lists, "each") => Ok(Term::Call(f, args, true)),
                Some(lists) => Err(wrong(lists, "`lists` is each, or left out")),
            };
        }
        if let Some(of) = find(j, "choose") {
            keys_of!(only, j, "choose", "else");
            let cases = cases(of, deep)?;
            if cases.is_empty() {
                return Err(wrong(of, "one case at least is expected"));
            }
            return Ok(Term::Choose(cases, may!(j, "else", v => Box::new(term(v, deep)?))));
        }
        if let Some(of) = find(j, "bool") {
            keys_of!(only, j, "bool");
            return Ok(Term::Bool(Box::new(predicate(of, deep)?)));
        }
        if let Some(of) = find(j, "scalar") {
            keys_of!(only, j, "scalar", "column", "params");
            let of = Box::new(plan(of, deep)?);
            let column = must!(j, "column", v => name(v)?);
            return Ok(Term::Scalar(of, column, or!(j, "params", v => columns(v, deep)?, no_columns())));
        }
        if let Some(of) = find(j, "run") {
            keys_of!(only, j, "run");
            return if says(of, "now") {
                Ok(Term::Now)
            } else if says(of, "start") {
                Ok(Term::Start)
            } else if says(of, "end") {
                Ok(Term::End)
            } else {
                Err(wrong(of, "a run has now, start and end"))
            };
        }
        if let Some(of) = find(j, "param") {
            keys_of!(only, j, "param");
            return Ok(Term::Param(name(of)?));
        }
        if let Some(of) = find(j, "element") {
            keys_of!(only, j, "element");
            return Ok(Term::Element(name(of)?));
        }
        if let Some(of) = find(j, "row") {
            keys_of!(only, j, "row");
            return if says(of, "values") {
                Ok(Term::Row)
            } else if says(of, "columns") {
                Ok(Term::Columns)
            } else {
                Err(wrong(of, "`row` is values or columns"))
            };
        }
        if find(j, "box").is_some() {
            keys_of!(only, j, "box", "args", "why", "reads", "same_answer", "on_failure", "holds");
            return Ok(Term::Opaque(opaque(j, deep)?));
        }
        if let Some(of) = find(j, "held") {
            keys_of!(only, j, "held", "of");
            return Ok(Term::Held(name(of)?, may!(j, "of", v => name(v)?)));
        }
        Ok(Term::Open(open_term(j, deep)?))
    }
}

part! {
    /// How a test compares.
    op_form(j, deep, 1) -> Op, form::op_form(json(*j)), it => op_of(it), {
        proof! { reveal(form::op_form); }
        let of_regex = find(j, "dialect").is_some() || find(j, "span").is_some() || find(j, "flags").is_some();
        let of_word = find(j, "tokenizer").is_some() || find(j, "part").is_some();
        let which = must!(j, "op", v => v);
        let Kind::Str(op) = &which.kind else {
            return Err(wrong(which, "the name of a comparison is expected"));
        };
        let op = op.as_str();
        if op == "regex" {
            if of_word {
                return Err(wrong(j, "`tokenizer` and `part` are for a word"));
            }
            let dialect = must!(j, "dialect", v => option::<Dialect>(v)?);
            let flags = or!(j, "flags", v => flags(v)?, String::new());
            return Ok(Op::Regex(dialect, flags, must!(j, "span", v => option::<Span>(v)?)));
        }
        if op == "word" {
            if of_regex {
                return Err(wrong(j, "`dialect`, `span` and `flags` are for a regex"));
            }
            let tokenizer = must!(j, "tokenizer", v => name_option(v)?);
            return Ok(Op::Word(tokenizer, must!(j, "part", v => option::<WordPart>(v)?)));
        }
        if of_regex || of_word {
            return Err(wrong(j, "these options are for a regex or a word"));
        }
        if op == "glob" {
            Ok(Op::Glob(or!(j, "wildcards", v => option::<Wildcards>(v)?, Choice::Set(Wildcards::StarMark))))
        } else if op == "eq" {
            Ok(Op::Eq)
        } else if op == "lt" {
            Ok(Op::Lt)
        } else if op == "le" {
            Ok(Op::Le)
        } else if op == "gt" {
            Ok(Op::Gt)
        } else if op == "ge" {
            Ok(Op::Ge)
        } else if op == "prefix" {
            Ok(Op::Prefix)
        } else if op == "suffix" {
            Ok(Op::Suffix)
        } else if op == "contains" {
            Ok(Op::Contains)
        } else if op == "cidr" {
            Ok(Op::Cidr)
        } else {
            Err(wrong(which, "there is no such comparison"))
        }
    }
}

/// Whether a test must say how it takes letter case.
#[verus_spec(r =>
    requires
        sound(*j),
    ensures
        r == needs_case(json(*j)),
)]
pub(crate) fn case_matters(j: &Json) -> bool {
    match find(j, "op") {
        Some(op) => {
            says(op, "prefix")
                || says(op, "suffix")
                || says(op, "contains")
                || says(op, "glob")
                || says(op, "regex")
                || says(op, "word")
        }
        None => false,
    }
}

part! {
    /// A test.
    test_form(j, deep, 9) -> Test, form::test_form(readers(deep as nat), json(*j)), it => test_of(it), {
        proof! { reveal(form::test_form); }
        keys_of!(
            only, j, "test", "op", "values", "match", "case", "elements", "negated", "missing", "both_missing",
            "dialect", "flags", "span", "wildcards", "tokenizer", "part", "as", "from"
        );
        if case_matters(j) && find(j, "case").is_none() {
            return Err(lacks(j, "case"));
        }
        let _ = may!(j, "wildcards", v => option::<Wildcards>(v)?);
        if let Some(from) = find(j, "from") {
            set_by(from)?;
        }
        Ok(Test {
            test: must!(j, "test", v => term(v, deep)?),
            op: op_form(j, deep)?,
            values: must!(j, "values", v => terms(v, deep)?),
            matches: or!(j, "match", v => option::<Quantor>(v)?, Choice::Set(Quantor::Any)),
            case: or!(j, "case", v => option::<Case>(v)?, Choice::Set(Case::Exact)),
            convert: may!(j, "as", v => option::<As>(v)?),
            elements: or!(j, "elements", v => option::<Elements>(v)?, Choice::Set(Elements::Any)),
            negated: or!(j, "negated", v => option::<bool>(v)?, Choice::Set(false)),
            missing: must!(j, "missing", v => option::<Truth>(v)?),
            both_missing: match find(j, "both_missing") {
                Some(v) => option::<Truth>(v)?,
                None => must!(j, "missing", v => option::<Truth>(v)?),
            },
        })
    }
}

part! {
    /// A predicate.
    predicate_form(j, deep, 30) -> Predicate, form::predicate_form(readers(deep as nat), json(*j)), it => predicate_of(it), {
        proof! { reveal(form::predicate_form); }
        if let Some(of) = find(j, "all") {
            keys_of!(only, j, "all");
            return Ok(Predicate::All(predicates(of, deep)?));
        }
        if let Some(of) = find(j, "any") {
            keys_of!(only, j, "any");
            return Ok(Predicate::Any(predicates(of, deep)?));
        }
        if let Some(of) = find(j, "not") {
            keys_of!(only, j, "not");
            return Ok(Predicate::Not(Box::new(predicate(of, deep)?)));
        }
        if let Some(of) = find(j, "settle") {
            keys_of!(only, j, "settle");
            return Ok(Predicate::Settle(Box::new(predicate(of, deep)?)));
        }
        if let Some(of) = find(j, "lit") {
            keys_of!(only, j, "lit");
            return Ok(Predicate::Lit(word::<Truth>(of)?));
        }
        if let Some(of) = find(j, "present") {
            keys_of!(only, j, "present", "empty_list");
            let of = term(of, deep)?;
            return Ok(Predicate::Present(of, or!(j, "empty_list", v => option::<bool>(v)?, Choice::Set(false))));
        }
        if let Some(of) = find(j, "truth") {
            keys_of!(only, j, "truth");
            return Ok(Predicate::Truth(term(of, deep)?));
        }
        if let Some(of) = find(j, "some") {
            keys_of!(only, j, "some", "where", "as");
            let of = term(of, deep)?;
            let element = must!(j, "as", v => name(v)?);
            return Ok(Predicate::Some(of, element, must!(j, "where", v => Box::new(predicate(v, deep)?))));
        }
        if let Some(of) = find(j, "every") {
            keys_of!(only, j, "every", "where", "as");
            let of = term(of, deep)?;
            let element = must!(j, "as", v => name(v)?);
            return Ok(Predicate::Every(of, element, must!(j, "where", v => Box::new(predicate(v, deep)?))));
        }
        if find(j, "test").is_some() {
            return Ok(Predicate::Test(test_form(j, deep)?));
        }
        Ok(Predicate::Open(open_predicate(j, deep)?))
    }
}

part! {
    /// `concat` and its options.
    concat_form(j, deep, 20) -> Function, form::concat_form(readers(deep as nat), json(*j)), it => function_of(it), {
        proof! { reveal(form::concat_form); }
        keys_of!(called, j, "missing");
        let missing = or!(j, "missing", v => text_option(v)?, spreads());
        Ok(Function::Concat { missing })
    }
}

part! {
    /// `replace` and its options.
    replace_form(j, deep, 20) -> Function, form::replace_form(readers(deep as nat), json(*j)), it => function_of(it), {
        proof! { reveal(form::replace_form); }
        keys_of!(called, j, "dialect", "flags", "case", "first");
        let whose = may!(j, "dialect", v => option::<Dialect>(v)?);
        let flags = or!(j, "flags", v => flags(v)?, String::new());
        #[expect(clippy::manual_map, reason = "a closure would need a specification")]
        let dialect = match whose {
            Some(whose) => Some((whose, flags)),
            None => None,
        };
        Ok(Function::Replace {
            dialect,
            case: or!(j, "case", v => option::<Case>(v)?, Choice::Set(Case::Exact)),
            first: or!(j, "first", v => option::<bool>(v)?, Choice::Set(false)),
        })
    }
}

part! {
    /// `format_number` and its options.
    format_number_form(j, deep, 20) -> Function, form::format_number_form(readers(deep as nat), json(*j)), it => function_of(it), {
        proof! { reveal(form::format_number_form); }
        keys_of!(called, j, "base", "width", "decimals", "case", "separator", "negative");
        let base = or!(j, "base", v => natural(v)?, 10);
        if !matches!(base, 2 | 8 | 10 | 16) {
            return Err(wrong(j, "a base is 2, 8, 10 or 16"));
        }
        let width = may!(j, "width", v => natural(v)?);
        if matches!(width, Some(0)) {
            return Err(wrong(j, "a width is 1 at least"));
        }
        proof! {
            reveal_strlit("lower");
            reveal_strlit("upper");
        }
        let case = match find(j, "case") {
            Some(v) if says(v, "upper") => true,
            Some(v) if !says(v, "lower") => return Err(wrong(v, "a case is lower or upper")),
            _ => false,
        };
        Ok(Function::FormatNumber {
            base,
            width,
            decimals: may!(j, "decimals", v => natural(v)?),
            case,
            separator: may!(j, "separator", v => text(v)?),
            negative: or!(j, "negative", v => word::<Negative>(v)?, Negative::Sign),
        })
    }
}

/// A function with no options.
#[verus_spec(r =>
    requires
        sound(*j),
    ensures
        match r {
            Ok(it) => form::plain(json(*j), function_of(f)) == Some(function_of(it)),
            Err(_) => form::plain(json(*j), function_of(f)) is None,
        },
)]
fn bare(j: &Json, f: Function) -> Result<Function, Problem> {
    let none: [&'static str; 0] = [];
    proof! { assert(keys(none@) =~= Seq::empty()); }
    called(j, &none)?;
    Ok(f)
}

part! {
    /// `lower` and its options.
    lower_form(j, deep, 20) -> Function, form::lower_form(readers(deep as nat), json(*j)), it => function_of(it), {
        proof! { reveal(form::lower_form); }
        keys_of!(called, j, "case");
        let case = must!(j, "case", v => option::<Case>(v)?);
        Ok(Function::Lower { case })
    }
}

part! {
    /// `upper` and its options.
    upper_form(j, deep, 20) -> Function, form::upper_form(readers(deep as nat), json(*j)), it => function_of(it), {
        proof! { reveal(form::upper_form); }
        keys_of!(called, j, "case");
        let case = must!(j, "case", v => option::<Case>(v)?);
        Ok(Function::Upper { case })
    }
}

part! {
    /// `length` and its options.
    length_form(j, deep, 20) -> Function, form::length_form(readers(deep as nat), json(*j)), it => function_of(it), {
        proof! { reveal(form::length_form); }
        keys_of!(called, j, "unit");
        let unit = must!(j, "unit", v => option::<TextUnit>(v)?);
        Ok(Function::Length { unit })
    }
}

part! {
    /// `substring` and its options.
    substring_form(j, deep, 20) -> Function, form::substring_form(readers(deep as nat), json(*j)), it => function_of(it), {
        proof! { reveal(form::substring_form); }
        keys_of!(called, j, "unit");
        let unit = must!(j, "unit", v => option::<TextUnit>(v)?);
        Ok(Function::Substring { unit })
    }
}

part! {
    /// `trim` and its options.
    trim_form(j, deep, 20) -> Function, form::trim_form(readers(deep as nat), json(*j)), it => function_of(it), {
        proof! { reveal(form::trim_form); }
        keys_of!(called, j, "chars", "side");
        let chars = may!(j, "chars", v => name(v)?);
        let side = or!(j, "side", v => option::<TextSide>(v)?, Choice::Set(TextSide::Both));
        Ok(Function::Trim { chars, side })
    }
}

part! {
    /// `capture` and its options.
    capture_form(j, deep, 20) -> Function, form::capture_form(readers(deep as nat), json(*j)), it => function_of(it), {
        proof! { reveal(form::capture_form); }
        keys_of!(called, j, "pattern", "dialect", "case", "flags", "group", "no_match", "all", "max");
        let pattern = must!(j, "pattern", v => name(v)?);
        let dialect = must!(j, "dialect", v => option::<Dialect>(v)?);
        let case = must!(j, "case", v => option::<Case>(v)?);
        let flags = or!(j, "flags", v => flags(v)?, String::new());
        let group = may!(j, "group", v => capture_group(v)?);
        let no_match = or!(j, "no_match", v => option::<NoMatch>(v)?, Choice::Set(NoMatch::Missing));
        let all = or!(j, "all", v => option::<bool>(v)?, Choice::Set(false));
        let max = may!(j, "max", v => count(v)?);
        Ok(Function::Capture { pattern, dialect, case, flags, group, no_match, all, max })
    }
}

part! {
    /// `truncate` and its options.
    truncate_form(j, deep, 20) -> Function, form::truncate_form(readers(deep as nat), json(*j)), it => function_of(it), {
        proof! { reveal(form::truncate_form); }
        keys_of!(called, j, "max", "unit", "past");
        let max = must!(j, "max", v => count(v)?);
        let unit = must!(j, "unit", v => option::<TextUnit>(v)?);
        let past = must!(j, "past", v => option::<PastLength>(v)?);
        Ok(Function::Truncate { max, unit, past })
    }
}

part! {
    /// `cast` and its options.
    cast_form(j, deep, 20) -> Function, form::cast_form(readers(deep as nat), json(*j)), it => function_of(it), {
        proof! { reveal(form::cast_form); }
        keys_of!(called, j, "to", "on_fail", "unit", "fraction");
        let to = must!(j, "to", v => word::<opentide_semantics::words::Kind>(v)?);
        let on_fail = or!(j, "on_fail", v => option::<OnFail>(v)?, Choice::Set(OnFail::Missing));
        let unit = may!(j, "unit", v => duration(v)?);
        let fraction = or!(j, "fraction", v => option::<Fraction>(v)?, Choice::Set(Fraction::Cut));
        Ok(Function::Cast { to, on_fail, unit, fraction })
    }
}

part! {
    /// `divide` and its options.
    divide_form(j, deep, 20) -> Function, form::divide_form(readers(deep as nat), json(*j)), it => function_of(it), {
        proof! { reveal(form::divide_form); }
        keys_of!(called, j, "result");
        let result = must!(j, "result", v => option::<Quotient>(v)?);
        Ok(Function::Divide { result })
    }
}

part! {
    /// `modulo` and its options.
    modulo_form(j, deep, 20) -> Function, form::modulo_form(readers(deep as nat), json(*j)), it => function_of(it), {
        proof! { reveal(form::modulo_form); }
        keys_of!(called, j, "result");
        let result = must!(j, "result", v => option::<Whole>(v)?);
        Ok(Function::Modulo { result })
    }
}

part! {
    /// `log` and its options.
    log_form(j, deep, 20) -> Function, form::log_form(readers(deep as nat), json(*j)), it => function_of(it), {
        proof! { reveal(form::log_form); }
        keys_of!(called, j, "base");
        let base = may!(j, "base", v => number(v)?);
        Ok(Function::Log { base })
    }
}

part! {
    /// `round` and its options.
    round_form(j, deep, 20) -> Function, form::round_form(readers(deep as nat), json(*j)), it => function_of(it), {
        proof! { reveal(form::round_form); }
        keys_of!(called, j, "half", "digits");
        let half = must!(j, "half", v => option::<Half>(v)?);
        let digits = or!(j, "digits", v => whole_number(v)?, 0);
        Ok(Function::Round { half, digits })
    }
}

part! {
    /// `coalesce` and its options.
    coalesce_form(j, deep, 20) -> Function, form::coalesce_form(readers(deep as nat), json(*j)), it => function_of(it), {
        proof! { reveal(form::coalesce_form); }
        keys_of!(called, j, "empty");
        let empty = or!(j, "empty", v => option::<bool>(v)?, Choice::Set(false));
        Ok(Function::Coalesce { empty })
    }
}

part! {
    /// `bin` and its options.
    bin_form(j, deep, 20) -> Function, form::bin_form(readers(deep as nat), json(*j)), it => function_of(it), {
        proof! { reveal(form::bin_form); }
        keys_of!(called, j, "width", "origin");
        let width = must!(j, "width", v => amount(v)?);
        let origin = may!(j, "origin", v => Box::new(term(v, deep)?));
        Ok(Function::Bin { width, origin })
    }
}

part! {
    /// `date_diff` and its options.
    date_diff_form(j, deep, 20) -> Function, form::date_diff_form(readers(deep as nat), json(*j)), it => function_of(it), {
        proof! { reveal(form::date_diff_form); }
        keys_of!(called, j, "unit", "count", "zone");
        let unit = must!(j, "unit", v => word::<DateUnit>(v)?);
        let count = must!(j, "count", v => word::<DateCount>(v)?);
        let zone = or!(j, "zone", v => name_option(v)?, utc());
        Ok(Function::DateDiff { unit, count, zone })
    }
}

part! {
    /// `date_part` and its options.
    date_part_form(j, deep, 20) -> Function, form::date_part_form(readers(deep as nat), json(*j)), it => function_of(it), {
        proof! { reveal(form::date_part_form); }
        keys_of!(called, j, "part", "zone");
        let part = must!(j, "part", v => word::<DatePart>(v)?);
        let zone = or!(j, "zone", v => name_option(v)?, utc());
        Ok(Function::DatePart { part, zone })
    }
}

/// The format of a date, in letters that `format_time` writes, or that
/// `parse_time` reads as well.
#[verus_spec(r =>
    ensures
        match r {
            Ok(r) => (if read { form::a_read_format(json(*j)) } else { form::a_format(json(*j)) }) == Some(
                r@,
            ),
            Err(_) => (if read { form::a_read_format(json(*j)) } else { form::a_format(json(*j)) }) is None,
        },
)]
fn date_format(j: &Json, read: bool) -> Result<String, Problem> {
    let format = name(j)?;
    let known = if read {
        is_read_format(format.as_str())
    } else {
        is_format(format.as_str())
    };
    if known {
        Ok(format)
    } else {
        Err(wrong(
            j,
            "a date's format is expected, whose letters after a `%` this function has",
        ))
    }
}

part! {
    /// `format_time` and its options.
    format_time_form(j, deep, 20) -> Function, form::format_time_form(readers(deep as nat), json(*j)), it => function_of(it), {
        proof! { reveal(form::format_time_form); }
        keys_of!(called, j, "format", "zone");
        let format = must!(j, "format", v => date_format(v, false)?);
        let zone = or!(j, "zone", v => name_option(v)?, utc());
        Ok(Function::FormatTime { format, zone })
    }
}

part! {
    /// `parse_time` and its options.
    parse_time_form(j, deep, 20) -> Function, form::parse_time_form(readers(deep as nat), json(*j)), it => function_of(it), {
        proof! { reveal(form::parse_time_form); }
        keys_of!(called, j, "format", "zone", "on_fail");
        let format = must!(j, "format", v => date_format(v, true)?);
        let zone = or!(j, "zone", v => name_option(v)?, utc());
        let on_fail = or!(j, "on_fail", v => option::<OnFail>(v)?, Choice::Set(OnFail::Missing));
        Ok(Function::ParseTime { format, zone, on_fail })
    }
}

part! {
    /// `parse_json` and its options.
    parse_json_form(j, deep, 20) -> Function, form::parse_json_form(readers(deep as nat), json(*j)), it => function_of(it), {
        proof! { reveal(form::parse_json_form); }
        keys_of!(called, j, "on_fail");
        let on_fail = or!(j, "on_fail", v => option::<OnFail>(v)?, Choice::Set(OnFail::Missing));
        Ok(Function::ParseJson { on_fail })
    }
}

part! {
    /// `list_map` and its options.
    list_map_form(j, deep, 20) -> Function, form::list_map_form(readers(deep as nat), json(*j)), it => function_of(it), {
        proof! { reveal(form::list_map_form); }
        keys_of!(called, j, "as", "do");
        let name = must!(j, "as", v => name(v)?);
        let make = must!(j, "do", v => Box::new(term(v, deep)?));
        Ok(Function::ListMap { name, make })
    }
}

part! {
    /// `list_filter` and its options.
    list_filter_form(j, deep, 20) -> Function, form::list_filter_form(readers(deep as nat), json(*j)), it => function_of(it), {
        proof! { reveal(form::list_filter_form); }
        keys_of!(called, j, "as", "where");
        let name = must!(j, "as", v => name(v)?);
        let condition = must!(j, "where", v => Box::new(predicate(v, deep)?));
        Ok(Function::ListFilter { name, condition })
    }
}

/// A character set.
#[verus_spec(r =>
    ensures
        match r {
            Ok(r) => form::a_charset(json(*j)) == Some(r),
            Err(_) => form::a_charset(json(*j)) is None,
        },
)]
fn charset(j: &Json) -> Result<Charset, Problem> {
    proof! { reveal(form::a_charset); }
    if let Kind::Str(s) = &j.kind {
        let s = s.as_str();
        if s == "UTF-8" {
            return Ok(Charset::Utf8);
        } else if s == "UTF-16LE" {
            return Ok(Charset::Utf16Le);
        } else if s == "UTF-16BE" {
            return Ok(Charset::Utf16Be);
        } else if s == "ISO-8859-1" {
            return Ok(Charset::Latin1);
        }
    }
    Err(wrong(
        j,
        "a charset is UTF-8, UTF-16LE, UTF-16BE or ISO-8859-1",
    ))
}

part! {
    /// `url_decode` and its options.
    url_decode_form(j, deep, 20) -> Function, form::url_decode_form(readers(deep as nat), json(*j)), it => function_of(it), {
        proof! { reveal(form::url_decode_form); }
        keys_of!(called, j, "plus", "on_fail", "charset");
        let plus = must!(j, "plus", v => option::<Plus>(v)?);
        let on_fail = or!(j, "on_fail", v => option::<OnUrlFail>(v)?, Choice::Set(OnUrlFail::Missing));
        let charset = may!(j, "charset", v => charset(v)?);
        Ok(Function::UrlDecode { plus, on_fail, charset })
    }
}

part! {
    /// `base64_decode` and its options.
    base64_decode_form(j, deep, 20) -> Function, form::base64_decode_form(readers(deep as nat), json(*j)), it => function_of(it), {
        keys_of!(called, j, "on_fail", "charset");
        let on_fail = or!(j, "on_fail", v => option::<OnFail>(v)?, Choice::Set(OnFail::Missing));
        let charset = may!(j, "charset", v => charset(v)?);
        Ok(Function::Base64Decode { on_fail, charset })
    }
}

part! {
    /// `hex_decode` and its options.
    hex_decode_form(j, deep, 20) -> Function, form::hex_decode_form(readers(deep as nat), json(*j)), it => function_of(it), {
        proof! { reveal(form::hex_decode_form); }
        keys_of!(called, j, "on_fail", "charset");
        let on_fail = or!(j, "on_fail", v => option::<OnFail>(v)?, Choice::Set(OnFail::Missing));
        let charset = may!(j, "charset", v => charset(v)?);
        Ok(Function::HexDecode { on_fail, charset })
    }
}

part! {
    /// `hash` and its options.
    hash_form(j, deep, 20) -> Function, form::hash_form(readers(deep as nat), json(*j)), it => function_of(it), {
        proof! { reveal(form::hash_form); }
        keys_of!(called, j, "algorithm");
        let algorithm = must!(j, "algorithm", v => word::<Algorithm>(v)?);
        Ok(Function::Hash { algorithm })
    }
}

part! {
    /// A function, by its name, with its options.
    function_form(j, deep, 25) -> Function, form::function_form(readers(deep as nat), json(*j)), it => function_of(it), {
        proof! { reveal(form::function_form); }
        let which = must!(j, "call", v => v);
        let Kind::Str(name) = &which.kind else {
            return Err(wrong(which, "the name of a function is expected"));
        };
        let name = name.as_str();
        if name == "lower" {
 lower_form(j, deep)
 } else if name == "upper" {
 upper_form(j, deep)
 } else if name == "length" {
 length_form(j, deep)
 } else if name == "substring" {
 substring_form(j, deep)
 } else if name == "concat" {
 concat_form(j, deep)
 } else if name == "trim" {
 trim_form(j, deep)
 } else if name == "replace" {
 replace_form(j, deep)
 } else if name == "capture" {
 capture_form(j, deep)
 } else if name == "split" {
 bare(j, Function::Split)
 } else if name == "join" {
 bare(j, Function::Join)
 } else if name == "truncate" {
 truncate_form(j, deep)
 } else if name == "cast" {
 cast_form(j, deep)
 } else if name == "add" {
 bare(j, Function::Add)
 } else if name == "subtract" {
 bare(j, Function::Subtract)
 } else if name == "multiply" {
 bare(j, Function::Multiply)
 } else if name == "divide" {
 divide_form(j, deep)
 } else if name == "modulo" {
 modulo_form(j, deep)
 } else if name == "abs" {
 bare(j, Function::Abs)
 } else if name == "floor" {
 bare(j, Function::Floor)
 } else if name == "ceil" {
 bare(j, Function::Ceil)
 } else if name == "sqrt" {
 bare(j, Function::Sqrt)
 } else if name == "log" {
 log_form(j, deep)
 } else if name == "pow" {
 bare(j, Function::Pow)
 } else if name == "round" {
 round_form(j, deep)
 } else if name == "least" {
 bare(j, Function::Least)
 } else if name == "greatest" {
 bare(j, Function::Greatest)
 } else if name == "coalesce" {
 coalesce_form(j, deep)
 } else if name == "bin" {
 bin_form(j, deep)
 } else if name == "date_diff" {
 date_diff_form(j, deep)
 } else if name == "date_part" {
 date_part_form(j, deep)
 } else if name == "format_time" {
 format_time_form(j, deep)
 } else if name == "parse_time" {
 parse_time_form(j, deep)
 } else if name == "format_number" {
 format_number_form(j, deep)
 } else if name == "parse_json" {
 parse_json_form(j, deep)
 } else if name == "to_json" {
 bare(j, Function::ToJson)
 } else if name == "get" {
 bare(j, Function::Get)
 } else if name == "list" {
 bare(j, Function::List)
 } else if name == "size" {
 bare(j, Function::Size)
 } else if name == "list_distinct" {
 bare(j, Function::ListDistinct)
 } else if name == "list_sort" {
 bare(j, Function::ListSort)
 } else if name == "list_sum" {
 bare(j, Function::ListSum)
 } else if name == "list_concat" {
 bare(j, Function::ListConcat)
 } else if name == "list_zip" {
 bare(j, Function::ListZip)
 } else if name == "reverse" {
 bare(j, Function::Reverse)
 } else if name == "bit_and" {
 bare(j, Function::BitAnd)
 } else if name == "bit_or" {
 bare(j, Function::BitOr)
 } else if name == "bit_xor" {
 bare(j, Function::BitXor)
 } else if name == "sin" {
 bare(j, Function::Sin)
 } else if name == "cos" {
 bare(j, Function::Cos)
 } else if name == "tan" {
 bare(j, Function::Tan)
 } else if name == "asin" {
 bare(j, Function::Asin)
 } else if name == "acos" {
 bare(j, Function::Acos)
 } else if name == "atan" {
 bare(j, Function::Atan)
 } else if name == "exp" {
 bare(j, Function::Exp)
 } else if name == "atan2" {
 bare(j, Function::Atan2)
 } else if name == "type_of" {
 bare(j, Function::TypeOf)
 } else if name == "index_of" {
 bare(j, Function::IndexOf)
 } else if name == "slice" {
 bare(j, Function::Slice)
 } else if name == "entries" {
 bare(j, Function::Entries)
 } else if name == "list_map" {
 list_map_form(j, deep)
 } else if name == "list_filter" {
 list_filter_form(j, deep)
 } else if name == "url_decode" {
 url_decode_form(j, deep)
 } else if name == "base64_decode" {
 base64_decode_form(j, deep)
 } else if name == "hex_decode" {
 hex_decode_form(j, deep)
 } else if name == "hash" {
 hash_form(j, deep)
 } else {
            Err(wrong(which, "there is no such function"))
        }
    }
}

/// The columns under two keys: names, and patterns.
#[verus_spec(r =>
    requires
        sound(*j),
    ensures
        match r {
            Ok(of) => form::some_columns(json(*j), exact@, like@) == Some(naming_of(of)),
            Err(_) => form::some_columns(json(*j), exact@, like@) is None,
        },
)]
fn some_columns(j: &Json, exact: &str, like: &str) -> Result<Naming, Problem> {
    let names = match find(j, exact) {
        Some(v) => names(v)?,
        None => no_names(),
    };
    let like = match find(j, like) {
        Some(v) => self::names(v)?,
        None => no_names(),
    };
    Ok(Naming { names, like })
}

part! {
    /// "`input`, `set`; `keep`: a list of names, and `keep_like`: a list of
    /// patterns, or `drop` and `drop_like`."
    map_form(j, deep, 20) -> Plan, form::map_form(readers(deep as nat), json(*j)), it => plan_of(it), {
        proof! { reveal(form::map_form); }
        keys_of!(only, j, "node", "input", "set", "keep", "keep_like", "drop", "drop_like");
        let keeps = find(j, "keep").is_some() || find(j, "keep_like").is_some();
        let drops = find(j, "drop").is_some() || find(j, "drop_like").is_some();
        if keeps && drops {
            return Err(wrong(j, "what stays and what goes are not for one `map`"));
        }
        let input = must!(j, "input", v => Box::new(plan(v, deep)?));
        let set = must!(j, "set", v => columns(v, deep)?);
        let keep = some_columns(j, "keep", "keep_like")?;
        let drop = some_columns(j, "drop", "drop_like")?;
        let keep = if keeps { Some(keep) } else { None };
        Ok(Plan::Map { input, set, keep, drop })
    }
}

part! {
    /// "`input`, `time`; `size`, `step`; `origin`; `as`: two names; `partial`."
    hop_form(j, deep, 20) -> Plan, form::hop_form(readers(deep as nat), json(*j)), it => plan_of(it), {
        proof! { reveal(form::hop_form); }
        keys_of!(only, j, "node", "input", "time", "size", "step", "as", "origin", "partial");
        let input = must!(j, "input", v => Box::new(plan(v, deep)?));
        let time = must!(j, "time", v => term(v, deep)?);
        let size = must!(j, "size", v => lasting(v)?);
        let step = must!(j, "step", v => lasting(v)?);
        let origin = may!(j, "origin", v => term(v, deep)?);
        let partial = or!(j, "partial", v => option::<DropKeep>(v)?, Choice::Set(DropKeep::Keep));
        let mut ends = must!(j, "as", v => names(v)?);
        if ends.len() == 2 {
            if let (Some(end), Some(start)) = (ends.pop(), ends.pop()) {
                return Ok(Plan::Hop { input, time, size, step, origin, partial, start, end });
            }
        }
        Err(wrong(j, "`as` is two names"))
    }
}

part! {
    /// "`input`; `keys`; `aggs`; key options; `max_groups`, `past`; `on_empty`."
    group_form(j, deep, 20) -> Plan, form::group_form(readers(deep as nat), json(*j)), it => plan_of(it), {
        proof! { reveal(form::group_form); }
        keys_of!(only, j, "node", "input", "keys", "aggs", "max_groups", "past", "on_empty", "missing_key", "list_key");
        let input = must!(j, "input", v => Box::new(plan(v, deep)?));
        let (names, of) = apart(must!(j, "keys", v => columns(v, deep)?));
        let keys = keyed(j, of)?;
        let aggs = must!(j, "aggs", v => aggregates(v, deep)?);
        let max_groups = may!(j, "max_groups", v => count(v)?);
        let past = may!(j, "past", v => option::<PastGroups>(v)?);
        let on_empty = may!(j, "on_empty", v => option::<OnEmpty>(v)?);
        Ok(Plan::Group { input, names, keys, aggs, max_groups, past, on_empty })
    }
}

/// The names of some columns, and their terms.
#[verus_spec(r =>
    ensures
        names_of(r.0) == columns_of(of).map_values(|k: (Text, opentide_semantics::module::Term)| k.0),
        terms_of(r.1) == columns_of(of).map_values(|k: (Text, opentide_semantics::module::Term)| k.1),
)]
fn apart(of: Vec<(String, Term)>) -> (Vec<String>, Vec<Term>) {
    let mut names: Vec<String> = Vec::new();
    let mut terms: Vec<Term> = Vec::new();
    #[cfg_attr(verus_keep_ghost, verus_spec(it =>
        invariant
            it.seq() == of@,
            names@.len() == it.index@,
            terms@.len() == it.index@,
            forall|k: int| 0 <= k < it.index@ ==> (#[trigger] names@[k])@ == of@[k].0@,
            forall|k: int| 0 <= k < it.index@ ==> #[trigger] terms@[k] == of@[k].1,
    ))]
    for (name, term) in of {
        names.push(name);
        terms.push(term);
    }
    proof! {
        assert(names_of(names) =~= columns_of(of).map_values(|k: (Text, opentide_semantics::module::Term)| k.0));
        assert(terms_of(terms) =~= columns_of(of).map_values(|k: (Text, opentide_semantics::module::Term)| k.1));
    }
    (names, terms)
}

part! {
    /// "`input`; `n`; `per`; key options; `order`; `ties`; `past`."
    keep_form(j, deep, 20) -> Plan, form::keep_form(readers(deep as nat), json(*j)), it => plan_of(it), {
        proof! { reveal(form::keep_form); }
        keys_of!(only, j, "node", "input", "n", "order", "per", "ties", "past", "missing_key", "list_key");
        let input = must!(j, "input", v => Box::new(plan(v, deep)?));
        let n = must!(j, "n", v => count(v)?);
        let per = keyed(j, or!(j, "per", v => terms(v, deep)?, no_terms()))?;
        let order = must!(j, "order", v => order(v, deep)?);
        let ties = or!(j, "ties", v => option::<KeepTies>(v)?, Choice::Set(KeepTies::Pick));
        let past = or!(j, "past", v => option::<PastKeep>(v)?, Choice::Set(PastKeep::Cut));
        Ok(Plan::Keep { input, n, per, order, ties, past })
    }
}

part! {
    /// "`link`; `from`, `to`; `min`, `max`; `time`; `start`, `end`; `as`."
    path_form(j, deep, 20) -> Plan, form::path_form(readers(deep as nat), json(*j)), it => plan_of(it), {
        proof! { reveal(form::path_form); }
        keys_of!(only, j, "node", "link", "from", "to", "min", "max", "as", "time", "start", "end");
        let link = must!(j, "link", v => Box::new(plan(v, deep)?));
        let from = must!(j, "from", v => term(v, deep)?);
        let to = must!(j, "to", v => term(v, deep)?);
        let min = must!(j, "min", v => count(v)?);
        let max = must!(j, "max", v => match v.kind {
            Kind::Null => None,
            _ => Some(count(v)?),
        });
        let time = may!(j, "time", v => term(v, deep)?);
        let start = may!(j, "start", v => predicate(v, deep)?);
        let end = may!(j, "end", v => predicate(v, deep)?);
        let mut of = must!(j, "as", v => names(v)?);
        if of.len() == 3 {
            if let (Some(hops), Some(last), Some(first)) = (of.pop(), of.pop(), of.pop()) {
                return Ok(Plan::Path { link, from, to, min, max, time, start, end, first, last, hops });
            }
        }
        Err(wrong(j, "`as` is three names"))
    }
}

part! {
    /// "`input`; `params`; `plan`; `kind`: `inner`, `left`; `max`, `past`."
    apply_form(j, deep, 20) -> Plan, form::apply_form(readers(deep as nat), json(*j)), it => plan_of(it), {
        proof! { reveal(form::apply_form); }
        keys_of!(only, j, "node", "input", "params", "plan", "kind", "max", "past");
        let input = must!(j, "input", v => Box::new(plan(v, deep)?));
        let params = must!(j, "params", v => columns(v, deep)?);
        let inner = must!(j, "plan", v => Box::new(plan(v, deep)?));
        let left = match must!(j, "kind", v => word::<JoinKind>(v)?) {
            JoinKind::Inner => false,
            JoinKind::Left => true,
            _ => return Err(wrong(j, "`kind` is inner or left")),
        };
        let max = may!(j, "max", v => count(v)?);
        let past = may!(j, "past", v => option::<PastApply>(v)?);
        Ok(Plan::Apply { input, params, plan: inner, left, max, past })
    }
}

part! {
    /// "`name`: a name or a list; `clock`; `window`."
    source_form(j, deep, 20) -> Plan, form::source_form(readers(deep as nat), json(*j)), it => plan_of(it), {
        proof! { reveal(form::source_form); }
        keys_of!(only, j, "node", "name", "clock", "window");
        let names = must!(j, "name", v => one_or_more_names(v)?);
        let clock = or!(j, "clock", v => option::<Clock>(v)?, Choice::Set(Clock::Time));
        let window = or!(j, "window", v => reach(v, deep)?, whole_run());
        Ok(Plan::Source { names, clock, window })
    }
}

part! {
    /// "`name`, `columns`."
    reference_form(j, deep, 20) -> Plan, form::reference_form(readers(deep as nat), json(*j)), it => plan_of(it), {
        proof! { reveal(form::reference_form); }
        keys_of!(only, j, "node", "name", "columns");
        let name = must!(j, "name", v => name(v)?);
        let columns = must!(j, "columns", v => names(v)?);
        Ok(Plan::Reference { name, columns })
    }
}

part! {
    /// "`rule`, `clock`, `window`."
    alerts_form(j, deep, 20) -> Plan, form::alerts_form(readers(deep as nat), json(*j)), it => plan_of(it), {
        proof! { reveal(form::alerts_form); }
        keys_of!(only, j, "node", "rule", "clock", "window");
        let rule = must!(j, "rule", v => name(v)?);
        let clock = or!(j, "clock", v => option::<Clock>(v)?, Choice::Set(Clock::Time));
        let window = or!(j, "window", v => reach(v, deep)?, whole_run());
        Ok(Plan::Alerts { rule, clock, window })
    }
}

part! {
    /// "`columns`, `rows`."
    values_form(j, deep, 20) -> Plan, form::values_form(readers(deep as nat), json(*j)), it => plan_of(it), {
        proof! { reveal(form::values_form); }
        keys_of!(only, j, "node", "columns", "rows");
        let columns = must!(j, "columns", v => names(v)?);
        let rows = must!(j, "rows", v => rows(v, deep)?);
        Ok(Plan::Values { columns, rows })
    }
}

part! {
    /// "`plan`."
    ref_form(j, deep, 20) -> Plan, form::ref_form(readers(deep as nat), json(*j)), it => plan_of(it), {
        proof! { reveal(form::ref_form); }
        keys_of!(only, j, "node", "plan");
        let plan = must!(j, "plan", v => name(v)?);
        Ok(Plan::Ref { plan })
    }
}

part! {
    /// "`input`, `where`; `from` when the query does not write it."
    filter_form(j, deep, 20) -> Plan, form::filter_form(readers(deep as nat), json(*j)), it => plan_of(it), {
        proof! { reveal(form::filter_form); }
        keys_of!(only, j, "node", "input", "where", "from");
        let input = must!(j, "input", v => Box::new(plan(v, deep)?));
        let condition = must!(j, "where", v => predicate(v, deep)?);
        may!(j, "from", v => set_by(v)?);
        Ok(Plan::Filter { input, condition })
    }
}

part! {
    /// "`input`; `columns`; `index`; `missing`, `empty`; `maps`."
    expand_form(j, deep, 20) -> Plan, form::expand_form(readers(deep as nat), json(*j)), it => plan_of(it), {
        proof! { reveal(form::expand_form); }
        keys_of!(only, j, "node", "input", "columns", "missing", "empty", "index", "maps");
        let input = must!(j, "input", v => Box::new(plan(v, deep)?));
        let columns = must!(j, "columns", v => two_names(v)?);
        let index = may!(j, "index", v => name(v)?);
        let missing = must!(j, "missing", v => option::<DropKeep>(v)?);
        let empty = must!(j, "empty", v => option::<DropKeep>(v)?);
        let maps = or!(j, "maps", v => option::<Maps>(v)?, Choice::Set(Maps::One));
        Ok(Plan::Expand { input, columns, index, missing, empty, maps })
    }
}

part! {
    /// "`inputs`; `tag`: a name."
    union_form(j, deep, 20) -> Plan, form::union_form(readers(deep as nat), json(*j)), it => plan_of(it), {
        proof! { reveal(form::union_form); }
        keys_of!(only, j, "node", "inputs", "tag");
        let inputs = must!(j, "inputs", v => plans(v, deep)?);
        let tag = may!(j, "tag", v => name(v)?);
        Ok(Plan::Union { inputs, tag })
    }
}

part! {
    /// "`input`; `partition`; key options; `order`; `frame`; `reset`; `aggs`."
    window_form(j, deep, 20) -> Plan, form::window_form(readers(deep as nat), json(*j)), it => plan_of(it), {
        proof! { reveal(form::window_form); }
        keys_of!(only, j, "node", "input", "partition", "order", "frame", "aggs", "reset", "missing_key", "list_key");
        let input = must!(j, "input", v => Box::new(plan(v, deep)?));
        let partition = partition(j, deep)?;
        let order = must!(j, "order", v => order(v, deep)?);
        let frame = must!(j, "frame", v => frame(v, deep)?);
        let reset = or!(j, "reset", v => resets(v, deep)?, (None, None));
        let aggs = must!(j, "aggs", v => aggregates(v, deep)?);
        Ok(Plan::Window {
                    input,
                    partition,
                    order,
                    frame,
                    before: reset.0,
                    after: reset.1,
                    aggs,
                })
    }
}

part! {
    /// "`input`; `partition`; key options; `order`; `time`; `starts`, `ends`; `max_gap`, `max_span`, `max_rows`; `edge`; `as`; `first`."
    session_form(j, deep, 20) -> Plan, form::session_form(readers(deep as nat), json(*j)), it => plan_of(it), {
        proof! { reveal(form::session_form); }
        keys_of!(only, j, "node", "input", "partition", "order", "time", "as", "first", "starts", "ends", "max_gap", "max_span", "max_rows", "edge", "missing_key", "list_key");
        let input = must!(j, "input", v => Box::new(plan(v, deep)?));
        let partition = partition(j, deep)?;
        let order = must!(j, "order", v => order(v, deep)?);
        let time = must!(j, "time", v => term(v, deep)?);
        let first = may!(j, "first", v => name(v)?);
        let starts = may!(j, "starts", v => predicate(v, deep)?);
        let ends = may!(j, "ends", v => predicate(v, deep)?);
        let max_gap = may!(j, "max_gap", v => extent(v)?);
        let max_span = may!(j, "max_span", v => extent(v)?);
        let max_rows = may!(j, "max_rows", v => count(v)?);
        let edge = may!(j, "edge", v => option::<Edge>(v)?);
        let name = must!(j, "as", v => name(v)?);
        Ok(Plan::Session {
                        input,
                        partition,
                        order,
                        time,
                        first,
                        starts,
                        ends,
                        max_gap,
                        max_span,
                        max_rows,
                        edge,
                        name,
                    })
    }
}

part! {
    /// "`input`; `partition`; key options; `order`; `state`; `steps`; `emit`."
    scan_form(j, deep, 20) -> Plan, form::scan_form(readers(deep as nat), json(*j)), it => plan_of(it), {
        proof! { reveal(form::scan_form); }
        keys_of!(only, j, "node", "input", "partition", "order", "state", "steps", "emit", "missing_key", "list_key");
        let input = must!(j, "input", v => Box::new(plan(v, deep)?));
        let partition = partition(j, deep)?;
        let order = must!(j, "order", v => order(v, deep)?);
        let state = must!(j, "state", v => columns(v, deep)?);
        let steps = must!(j, "steps", v => scan_steps(v, deep)?);
        let emit = must!(j, "emit", v => predicate(v, deep)?);
        Ok(Plan::Scan { input, partition, order, state, steps, emit })
    }
}

part! {
    /// "`input`; `keys`; `axis`; `from`, `to`; `step`; `set`; `on_empty`."
    fill_form(j, deep, 20) -> Plan, form::fill_form(readers(deep as nat), json(*j)), it => plan_of(it), {
        proof! { reveal(form::fill_form); }
        keys_of!(only, j, "node", "input", "keys", "axis", "from", "to", "step", "set", "on_empty");
        let input = must!(j, "input", v => Box::new(plan(v, deep)?));
        let keys = must!(j, "keys", v => names(v)?);
        let axis = must!(j, "axis", v => name(v)?);
        let from = must!(j, "from", v => term(v, deep)?);
        let to = must!(j, "to", v => term(v, deep)?);
        let step = must!(j, "step", v => amount(v)?);
        let set = must!(j, "set", v => columns(v, deep)?);
        let on_empty = may!(j, "on_empty", v => option::<OnEmpty>(v)?);
        Ok(Plan::Fill { input, keys, axis, from, to, step, set, on_empty })
    }
}

part! {
    /// "`kind`; `left`, `right`; `on`; key options; `where`; `names`; `clash`."
    join_form(j, deep, 20) -> Plan, form::join_form(readers(deep as nat), json(*j)), it => plan_of(it), {
        proof! { reveal(form::join_form); }
        keys_of!(only, j, "node", "kind", "left", "right", "on", "where", "names", "clash", "missing_key", "list_key");
        let kind = must!(j, "kind", v => word::<JoinKind>(v)?);
        let left = must!(j, "left", v => Box::new(plan(v, deep)?));
        let right = must!(j, "right", v => Box::new(plan(v, deep)?));
        let on = must!(j, "on", v => equals(v, deep)?);
        let missing = may!(j, "missing_key", v => option::<MissingKey>(v)?);
        let list = or!(j, "list_key", v => option::<ListKey>(v)?, Choice::Set(ListKey::Whole));
        let condition = may!(j, "where", v => predicate(v, deep)?);
        let names = or!(j, "names", v => names_by_name(v)?, no_renames());
        let clash = or!(j, "clash", v => option::<Clash>(v)?, Choice::Set(Clash::Left));
        Ok(Plan::Join { kind, left, right, on, missing, list, condition, names, clash })
    }
}

part! {
    /// The keys of a sequence ("Sequences").
    sequence_form(j, deep, 20) -> Plan, form::sequence_form(readers(deep as nat), json(*j)), it => plan_of(it), {
        proof! { reveal(form::sequence_form); }
        keys_of!(only, j, "node", "steps", "order", "ties", "within", "pick", "in_order", "reuse", "edge", "until", "settled", "missing_key", "list_key");
        let steps = must!(j, "steps", v => steps(v, deep)?);
        let order = must!(j, "order", v => order(v, deep)?);
        let in_order = or!(j, "in_order", v => option::<bool>(v)?, Choice::Set(true));
        let reuse = or!(j, "reuse", v => option::<bool>(v)?, Choice::Set(false));
        let ties = must!(j, "ties", v => option::<StepTies>(v)?);
        let within = must!(j, "within", v => match v.kind {
 Kind::Null => None,
 _ => Some(lasting(v)?),
 });
        let edge = may!(j, "edge", v => option::<Edge>(v)?);
        let until = may!(j, "until", v => until(v, deep)?);
        let settled = may!(j, "settled", v => option::<bool>(v)?);
        let pick = must!(j, "pick", v => option::<PickKind>(v)?);
        let missing = may!(j, "missing_key", v => option::<MissingKey>(v)?);
        let list = or!(j, "list_key", v => option::<ListKey>(v)?, Choice::Set(ListKey::Whole));
        Ok(Plan::Sequence {
                        steps,
                        order,
                        in_order,
                        reuse,
                        ties,
                        within,
                        edge,
                        until,
                        settled,
                        pick,
                        missing,
                        list,
                    })
    }
}

part! {
    /// "`box`: its name; `inputs`; `args`; signature."
    box_form(j, deep, 20) -> Plan, form::box_form(readers(deep as nat), json(*j)), it => plan_of(it), {
        proof! { reveal(form::box_form); }
        keys_of!(only, j, "node", "box", "args", "why", "reads", "same_answer", "on_failure", "holds", "inputs", "rows", "sets");
        let call = opaque(j, deep)?;
        let inputs = or!(j, "inputs", v => plans(v, deep)?, no_plans());
        let rows = or!(j, "rows", v => word::<BoxRows>(v)?, BoxRows::Any);
        let sets = may!(j, "sets", v => names(v)?);
        Ok(Plan::Opaque { call, inputs, rows, sets })
    }
}

part! {
    /// "`input`, `target`."
    write_form(j, deep, 20) -> Plan, form::write_form(readers(deep as nat), json(*j)), it => plan_of(it), {
        proof! { reveal(form::write_form); }
        keys_of!(only, j, "node", "input", "target");
        let input = must!(j, "input", v => Box::new(plan(v, deep)?));
        let target = must!(j, "target", v => name(v)?);
        Ok(Plan::Write { input, target })
    }
}

part! {
    /// A plan node, by its name.
    plan_form(j, deep, 30) -> Plan, form::plan_form(readers(deep as nat), json(*j)), it => plan_of(it), {
        proof! { reveal(form::plan_form); }
        let which = must!(j, "node", v => v);
        let Kind::Str(kind) = &which.kind else {
            return Err(wrong(which, "the name of a node is expected"));
        };
        let kind = kind.as_str();
        if kind == "source" {
source_form(j, deep)
} else if kind == "reference" {
reference_form(j, deep)
} else if kind == "alerts" {
alerts_form(j, deep)
} else if kind == "values" {
values_form(j, deep)
} else if kind == "ref" {
ref_form(j, deep)
} else if kind == "filter" {
filter_form(j, deep)
} else if kind == "map" {
map_form(j, deep)
} else if kind == "expand" {
expand_form(j, deep)
} else if kind == "hop" {
hop_form(j, deep)
} else if kind == "union" {
union_form(j, deep)
} else if kind == "group" {
group_form(j, deep)
} else if kind == "window" {
window_form(j, deep)
} else if kind == "session" {
session_form(j, deep)
} else if kind == "scan" {
scan_form(j, deep)
} else if kind == "fill" {
fill_form(j, deep)
} else if kind == "keep" {
keep_form(j, deep)
} else if kind == "join" {
join_form(j, deep)
} else if kind == "sequence" {
sequence_form(j, deep)
} else if kind == "path" {
path_form(j, deep)
} else if kind == "apply" {
apply_form(j, deep)
} else if kind == "box" {
box_form(j, deep)
} else if kind == "write" {
write_form(j, deep)
} else {
            Err(wrong(which, "there is no such node"))
        }
    }
}
