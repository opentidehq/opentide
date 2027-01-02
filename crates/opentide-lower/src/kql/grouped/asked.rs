//! What an aggregate asks of each row, its value and its test, and how a module's aggregate says
//! it (#5243).
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: pending #5243
use opentide_semantics::canonical::get;
use opentide_semantics::env::{Env, Fate, Scope, Site, Stop};
use opentide_semantics::form;
use opentide_semantics::json as formal;
use opentide_semantics::meaning::{World, pred, term};
use opentide_semantics::module as means_as;
use opentide_semantics::number::is_finite;
use opentide_semantics::truth::Truth;
use opentide_semantics::value::{Record, Text, Value, one};
use opentide_semantics::words::{Method, OfOne, Over};
use vstd::float::FloatBitsProperties;
use vstd::prelude::*;

use super::super::Kql;
use super::super::extended::values_in;
use super::super::frame::{
    asked, covered, goes_on, had_room, holds, lemma_given_here, lemma_ready_at, means_term, ready,
    walks_term, walks_test,
};
use super::super::meaning::tables::on_row;
use super::super::meaning::values::asks;
use super::super::meaning::{
    Asked, Tabled, loose, number_type, own_function, test, type_of, value,
};
use super::super::scalar::Row;
use super::super::staged::{bare, fits_row, lemma_fits, reads_table, sees};
use super::super::tabular::asks::Which;
use super::super::tree::{Argument, Call, Expr, Item, Says};
use super::super::types::Type;
use super::told::is_good;
use super::*;
use crate::form::{Agg, Choice, Constant, Json, Predicate, Term, Value as _};
use crate::kql::calls::{no_empty, passes_over, without_empty};
use crate::made::nodes::{
    aggregate_json, lemma_agg_percentile, lemma_agg_spread, lemma_aggregate_says, says_aggregate,
};
use crate::made::{Reads as _, dressed, put_in, says, says_term};
use crate::told::exact::{comes_to, may_be};
use crate::told::outcomes::{Comes, comes, worth_any};
use crate::told::{alike, gives as term_gives, tells};

#[cfg(verus_keep_ghost)]
use super::super::frame::goes_with;
#[cfg(verus_keep_ghost)]
use super::super::meaning::tables::unbound;
verus! {

// ------------------------------------------------------------------ which calls
/// What the number that an aggregate has beside its value says.
pub(in crate::kql) ghost enum Beside {
    /// It has none.
    Nothing,
    /// How many values a list or a set holds.
    Most(nat),
    /// Of how many in a hundred a percentile is.
    Percent(Value),
}

impl Beside {
    /// How many values it gives.
    pub(in crate::kql) open spec fn many(self) -> nat {
        match self {
            Beside::Most(n) => n,
            _ => 0,
        }
    }

    /// Of how many in a hundred it is.
    pub(in crate::kql) open spec fn percent(self) -> Option<Value> {
        match self {
            Beside::Percent(p) => Some(p),
            _ => None,
        }
    }
}

/// What a call of an aggregate that is covered asks: what it gives of its values, its value and
/// its test where it has them, and the number beside them.
pub(in crate::kql) ghost struct Said {
    pub(in crate::kql) which: Which,
    pub(in crate::kql) value: Option<Expr>,
    pub(in crate::kql) test: Option<Expr>,
    pub(in crate::kql) most: Beside,
}

/// The aggregate by its name, and whether its name says that it has a test.
#[verifier::opaque]
pub(in crate::kql) open spec fn which_of(name: Text) -> Option<(Which, bool)> {
    if name == "count"@ {
        Some((Which::Rows, false))
    } else if name == "countif"@ {
        Some((Which::Rows, true))
    } else if name == "dcount"@ {
        Some((Which::Near, false))
    } else if name == "dcountif"@ {
        Some((Which::Near, true))
    } else if name == "count_distinct"@ {
        Some((Which::Distinct, false))
    } else if name == "count_distinctif"@ {
        Some((Which::Distinct, true))
    } else if name == "make_list"@ || name == "makelist"@ {
        Some((Which::List, false))
    } else if name == "make_list_if"@ {
        Some((Which::List, true))
    } else if name == "make_set"@ || name == "makeset"@ {
        Some((Which::Set, false))
    } else if name == "make_set_if"@ {
        Some((Which::Set, true))
    } else if name == "sum"@ {
        Some((Which::Sum, false))
    } else if name == "sumif"@ {
        Some((Which::Sum, true))
    } else if name == "min"@ {
        Some((Which::Min, false))
    } else if name == "minif"@ {
        Some((Which::Min, true))
    } else if name == "max"@ {
        Some((Which::Max, false))
    } else if name == "maxif"@ {
        Some((Which::Max, true))
    } else if name == "avg"@ {
        Some((Which::Avg, false))
    } else if name == "avgif"@ {
        Some((Which::Avg, true))
    } else if name == "stdev"@ {
        Some((Which::Stdev, false))
    } else if name == "stdevif"@ {
        Some((Which::Stdev, true))
    } else if name == "stdevp"@ {
        Some((Which::StdevAll, false))
    } else if name == "variance"@ {
        Some((Which::Variance, false))
    } else if name == "varianceif"@ {
        Some((Which::Variance, true))
    } else if name == "variancep"@ {
        Some((Which::VarianceAll, false))
    } else if name == "variancepif"@ {
        Some((Which::VarianceAll, true))
    } else if name == "anyif"@ || name == "take_anyif"@ {
        Some((Which::Any, true))
    } else if name == "any"@ || name == "take_any"@ {
        Some((Which::Any, false))
    } else if name == "percentile"@ {
        Some((Which::Percentile, false))
    } else {
        None
    }
}

/// How many values a list or a set holds where no argument says so.
pub(in crate::kql) open spec fn most_held(name: Text) -> u32 {
    if name == "makelist"@ || name == "makeset"@ {
        128
    } else {
        1048576
    }
}

/// Whether it gives the values themselves.
pub(in crate::kql) open spec fn collects(which: Which) -> bool {
    which is List || which is Set
}

/// The argument with this number, where it is an expression: `*` is none.
pub(in crate::kql) open spec fn argument_at(c: Call, k: int) -> Option<Expr> {
    if 0 <= k < c.args@.len() {
        match c.args@[k] {
            Argument::Of(e) => if e.says is Star {
                None
            } else {
                Some(e)
            },
            _ => None,
        }
    } else {
        None
    }
}

/// How many values the argument with this number says: a number that the query writes, and
/// that Kusto takes.
pub(in crate::kql) open spec fn limit_at(c: Call, k: int) -> Option<nat> {
    match argument_at(c, k) {
        Some(e) => match e.says {
            Says::Literal(literal) => match literal.value {
                Some((Constant::Int(n), _)) => if 1 <= n <= 1048576 {
                    Some(n as nat)
                } else {
                    None
                },
                _ => None,
            },
            _ => None,
        },
        None => None,
    }
}

/// Of how many in a hundred the argument with this number says that a percentile is: a number
/// that the query writes, from 0 to 100. The bits of a `real` from 0 are in the order of their
/// numbers, and the last of these are those of 100.
pub(in crate::kql) open spec fn percent_at(c: Call, k: int) -> Option<Value> {
    match argument_at(c, k) {
        Some(e) => match e.says {
            Says::Literal(literal) => match literal.value {
                Some((Constant::Int(n), _)) => if 0 <= n <= 100 {
                    Some(Value::Int(n as int))
                } else {
                    None
                },
                Some((Constant::Real(x), _)) => if x.to_bits_spec() <= 0x4059_0000_0000_0000u64 {
                    Some(Value::Real(x.to_bits_spec()))
                } else {
                    None
                },
                _ => None,
            },
            _ => None,
        },
        None => None,
    }
}

/// How many arguments come before the test, and before how many values there may be.
pub(in crate::kql) open spec fn before_test(which: Which) -> int {
    if which is Rows {
        0
    } else {
        1
    }
}

pub(in crate::kql) open spec fn before_limit(which: Which, tests: bool) -> int {
    before_test(which) + if tests {
        1int
    } else {
        0
    }
}

/// What a call asks, where it is one of these with the arguments that it takes.
pub(in crate::kql) open spec fn said_of(c: Call, which: Which, tests: bool) -> Option<Said> {
    let few = before_limit(which, tests);
    let value = if which is Rows {
        None
    } else {
        argument_at(c, 0)
    };
    let test = if tests {
        argument_at(c, before_test(which))
    } else {
        None
    };
    let most = if which is Percentile {
        match percent_at(c, few) {
            Some(p) => Some(Beside::Percent(p)),
            None => None,
        }
    } else if !collects(which) {
        Some(Beside::Nothing)
    } else if c.args@.len() == few + 1 {
        match limit_at(c, few) {
            Some(n) => Some(Beside::Most(n)),
            None => None,
        }
    } else {
        Some(Beside::Most(most_held(c.name@) as nat))
    };
    if (which is Rows || value is Some) && (tests ==> test is Some) && most is Some && ((!(
    which is Percentile) && c.args@.len() == few) || ((collects(which) || which is Percentile)
        && c.args@.len() == few + 1)) {
        Some(Said { which, value, test, most: most->0 })
    } else {
        None
    }
}

/// Whether what is asked is as a call asks it: it reads a value unless it counts the rows, and a
/// list or a set says how many values it holds.
pub(in crate::kql) open spec fn is_asked(of: Said) -> bool {
    &&& of.value is None <==> of.which is Rows
    &&& collects(of.which) ==> (of.most matches Beside::Most(n) && 1 <= n <= 1048576)
    &&& of.which is Percentile ==> (of.most matches Beside::Percent(p) && (p is Int || p is Real))
}

/// What an expression asks is so.
pub(in crate::kql) proof fn lemma_said_asked(e: Expr)
    requires
        said(e) is Some,
    ensures
        is_asked(said(e)->0),
{
}

/// What an expression asks, where it is a call of such an aggregate.
pub(in crate::kql) open spec fn said(e: Expr) -> Option<Said> {
    match e.says {
        Says::Call(c) => if own_function(c) is Some {
            None
        } else {
            match which_of(c.name@) {
                Some((which, tests)) => said_of(c, which, tests),
                None => None,
            }
        },
        _ => None,
    }
}

/// Its value, where it is such a call and has one.
pub(in crate::kql) open spec fn read_of(e: Expr) -> Option<Expr> {
    match said(e) {
        Some(s) => s.value,
        None => None,
    }
}

/// Its test, where it is such a call and has one.
pub(in crate::kql) open spec fn tested(e: Expr) -> Option<Expr> {
    match said(e) {
        Some(s) => s.test,
        None => None,
    }
}

/// Whether a module's aggregate is what KQL's gives of values of this type, and says it with no
/// more.
pub(in crate::kql) open spec fn fits_type(which: Which, ty: Type) -> bool {
    match which {
        Which::Rows | Which::Distinct | Which::Near => true,
        Which::List | Which::Set | Which::Any => !loose(ty),
        Which::Sum => number_type(ty) || ty == Type::Span,
        Which::Avg | Which::Percentile => number_type(ty) || ty == Type::Time || ty == Type::Span,
        Which::Stdev | Which::StdevAll | Which::Variance | Which::VarianceAll => number_type(ty),
        Which::Min | Which::Max => number_type(ty) || ty == Type::Time || ty == Type::Span || ty
            == Type::Str,
    }
}

/// The type of what it gives.
pub(in crate::kql) open spec fn result_type(which: Which, ty: Type) -> Type {
    match which {
        Which::Rows | Which::Distinct | Which::Near => Type::Long,
        Which::List | Which::Set => Type::Dyn,
        Which::Sum | Which::Percentile => if ty == Type::Int {
            Type::Long
        } else {
            ty
        },
        Which::Avg => if ty == Type::Time || ty == Type::Span {
            ty
        } else {
            Type::Real
        },
        Which::Stdev | Which::StdevAll | Which::Variance | Which::VarianceAll => Type::Real,
        Which::Min | Which::Max | Which::Any => ty,
    }
}

/// Whether it adds up what it reads, or reads it as numbers that it could.
pub(in crate::kql) open spec fn adds(which: Which) -> bool {
    which is Sum || which is Avg || which is Stdev || which is StdevAll || which is Variance
        || which is VarianceAll || which is Percentile
}

/// Whether it is a standard deviation or a variance.
pub(in crate::kql) open spec fn spreads(which: Which) -> bool {
    which is Stdev || which is StdevAll || which is Variance || which is VarianceAll
}

/// Whether an engine estimates nothing of a group that has no value.
pub(in crate::kql) open spec fn guesses_no_null(env: Env) -> bool {
    forall|site: Site| #[trigger] (env.estimates)(site, Value::Missing) is Missing
}

/// Whether it passes over the empty texts of a column of them.
pub(in crate::kql) open spec fn skips(which: Which, ty: Type) -> bool {
    (which is Min || which is Any) && ty == Type::Str
}

/// Whether it is the mean of numbers, which is no number where there are none.
pub(in crate::kql) open spec fn is_mean(which: Which, ty: Type) -> bool {
    which is Avg && number_type(ty)
}

/// What stands for an aggregate of no value, and what it is made of it after the group.
pub(in crate::kql) ghost enum Rest {
    /// Null is this value.
    Null(Value),
    /// The word is this value, or a box where the definition has none for it.
    Word(Option<Value>),
}

impl Rest {
    /// The value that is made of one.
    pub(in crate::kql) open spec fn made(self, v: Value) -> Value {
        match self {
            Rest::Null(rest) => if v is Missing {
                rest
            } else {
                v
            },
            Rest::Word(rest) => if v == Value::Str("nothing"@) && rest is Some {
                rest->0
            } else {
                v
            },
        }
    }

    /// Whether that is said of this value.
    pub(in crate::kql) open spec fn takes(self, v: Value) -> bool {
        self matches Rest::Word(rest) ==> !(v is List) && (rest is None ==> v != Value::Str(
            "nothing"@,
        ))
    }
}

/// What a module's aggregate gives of no value, where KQL's is another.
pub(in crate::kql) open spec fn rest_of(which: Which, ty: Type) -> Option<Rest> {
    if which is Sum && ty == Type::Span {
        Some(Rest::Word(Some(Value::Duration(0))))
    } else if is_mean(which, ty) {
        Some(Rest::Word(None))
    } else if spreads(which) {
        Some(Rest::Null(Value::Int(0)))
    } else if which is Any && ty == Type::Str {
        Some(Rest::Null(Value::Str(Seq::empty())))
    } else {
        None
    }
}

/// What is made after the group of what a module's aggregate gives.
pub(in crate::kql) open spec fn finished(which: Which, ty: Type, v: Value) -> Value {
    match rest_of(which, ty) {
        Some(rest) => rest.made(v),
        None => v,
    }
}

/// Whether what it gives is one of the values that it reads.
pub(in crate::kql) open spec fn gives_read(which: Which) -> bool {
    which is Min || which is Max || which is Any
}

/// Whether what a module's aggregate gives is what the column made after it reads.
pub(in crate::kql) open spec fn is_ready(which: Which, ty: Type, v: Value) -> bool {
    rest_of(which, ty) matches Some(rest) ==> rest.takes(v) && one(v) == v
}

/// The type of an aggregate's value, by the columns alone; of one that has none it is not asked.
pub(in crate::kql) open spec fn read_type(shape: Asked, ask: Said) -> Type {
    match ask.value {
        Some(x) => type_of(shape, x),
        None => Type::Unknown,
    }
}

/// What such an expression is.
pub(in crate::kql) proof fn lemma_is_call(e: Expr)
    requires
        said(e) is Some,
    ensures
        e.says matches Says::Call(c) && own_function(c) is None && (which_of(c.name@) matches Some(
            (which, tests),
        ) && said(e) == said_of(c, which, tests)) && said(e)->0.which == (which_of(c.name@)->0).0
            && (tested(e) is Some <==> (which_of(c.name@)->0).1),
{
}

/// An aggregate that is covered is one of those; where it reads no value it counts.
pub(in crate::kql) proof fn lemma_covered_said(it: Item)
    requires
        aggregate_name(it) is Some,
    ensures
        said(item_value(it)) matches Some(s) && (s.value is None <==> s.which is Rows),
{
}

// ------------------------------------------------------------------ what is covered
/// Whether a test has one outcome.
pub(in crate::kql) open spec fn settles_on(may: May, b: Truth) -> bool {
    forall|f: Fate<Truth>| #[trigger] may(f) ==> f == Ok::<Truth, Stop>(b)
}

/// Whether an aggregate takes a value as Kusto does: a `real` that is a number, and one that adds
/// them up a number, a time, a length of time or null. The mean of no number is NaN, which no
/// module writes, so none of its numbers is null.
pub(in crate::kql) open spec fn takes(which: Which, ty: Type, v: Value) -> bool {
    &&& v matches Value::Real(bits) ==> is_finite(bits)
    &&& adds(which) ==> v is Missing || v is Int || v is Real || v is Duration || v is Time
    &&& is_mean(which, ty) ==> !(v is Missing)
    &&& which is Any && ty != Type::Str ==> v != Value::Str(Seq::empty())
}

/// Whether a value is all that an expression may come to, and is no list of one.
pub(in crate::kql) open spec fn gives_one(which: Which, ty: Type, may: Comes, v: Value) -> bool {
    &&& one(v) == v
    &&& takes(which, ty, v)
    &&& forall|f: Fate<Value>| #[trigger] may(f) ==> f == Ok::<Value, Stop>(v)
}

/// Whether the proof covers an aggregate's value at a row, `here`: it comes to one value, of the
/// type that it has by the columns alone, `shape`. Kusto counts no different values of a
/// `dynamic`: it refuses the query, as measured.
pub(in crate::kql) open spec fn covers_read(
    here: Asked,
    shape: Asked,
    which: Which,
    x: Expr,
) -> bool {
    &&& covered(here, x)
    &&& type_of(here, x) == type_of(shape, x)
    &&& fits_type(which, type_of(shape, x))
    &&& which is Distinct || which is Near ==> !loose(type_of(shape, x))
    &&& exists|v: Value| #[trigger] gives_one(which, type_of(shape, x), value(here, x), v)
}

/// Whether the proof covers what one of them asks of a row.
pub(in crate::kql) open spec fn covers_ask(here: Asked, shape: Asked, of: Said) -> bool {
    &&& of.test matches Some(p) ==> holds(here, p) && exists|b: Truth| #[trigger]
        settles_on(test(here, p), b)
    &&& of.value matches Some(x) ==> covers_read(here, shape, of.which, x)
}

/// What an expression asks, where it is a covered call.
pub(in crate::kql) open spec fn what_asks(e: Expr) -> Said {
    said(e)->0
}

/// What each of some expressions asks.
pub(in crate::kql) open spec fn saids_of(of: Seq<Expr>) -> Seq<Said> {
    of.map_values(|e: Expr| said(e)->0)
}

/// What is covered of each expression is covered of what it asks.
pub(in crate::kql) proof fn lemma_calls_asked(here: Asked, shape: Asked, of: Seq<Expr>)
    requires
        covers_calls(here, shape, of),
    ensures
        forall|n: int|
            0 <= n < saids_of(of).len() ==> covers_ask(here, shape, #[trigger] saids_of(of)[n]),
{
    assert forall|n: int| 0 <= n < saids_of(of).len() implies covers_ask(
        here,
        shape,
        #[trigger] saids_of(of)[n],
    ) by {
        assert(covers_call(here, shape, of[n]));
    }
}

/// Whether the proof covers what an aggregate asks of a row: its value, and its test, where it
/// has one, that has one outcome.
pub(in crate::kql) open spec fn covers_call(here: Asked, shape: Asked, e: Expr) -> bool {
    match said(e) {
        Some(s) => covers_ask(here, shape, s),
        None => false,
    }
}

pub(in crate::kql) open spec fn covers_calls(here: Asked, shape: Asked, of: Seq<Expr>) -> bool {
    forall|k: int| 0 <= k < of.len() ==> covers_call(here, shape, #[trigger] of[k])
}

// ------------------------------------------------------------------ what the walk makes
/// What the walk made of what an aggregate asks.
pub(in crate::kql) ghost struct Made {
    pub(in crate::kql) meets: Option<Predicate>,
    pub(in crate::kql) value: Option<(Term, Type)>,
}

/// Whether the walk of an expression goes on here: that of a value and of a test.
pub(in crate::kql) open spec fn walks_on(q: Asked, ask: Said) -> bool {
    &&& ask.test matches Some(p) ==> holds(q, p)
    &&& ask.value matches Some(x) ==> covered(q, x)
}

pub(in crate::kql) open spec fn walk_on(q: Asked, of: Seq<Said>) -> bool {
    forall|k: int| 0 <= k < of.len() ==> walks_on(q, #[trigger] of[k])
}

/// Whether as much was made as the aggregate asks.
pub(in crate::kql) open spec fn is_whole(made: Made, ask: Said) -> bool {
    &&& made.meets is Some <==> ask.test is Some
    &&& made.value is Some <==> ask.value is Some
}

/// Whether what was made of it is what the query means by it.
pub(in crate::kql) open spec fn means_call(
    made: Made,
    q: Asked,
    w: World,
    at: Scope,
    ask: Said,
) -> bool {
    &&& ask.test matches Some(p) ==> (made.meets matches Some(meets) && may_be(
        w,
        meets,
        at,
        test(q, p),
    ))
    &&& ask.value matches Some(x) ==> (made.value matches Some(of) && means_term(of, q, w, at, x))
}

/// What the walk of several aggregates promises, one after the other.
pub(in crate::kql) open spec fn walks_calls(
    before: Kql,
    row0: Row,
    after: Kql,
    row1: Row,
    of: Seq<Said>,
    made: Seq<Made>,
) -> bool {
    &&& made.len() == of.len()
    &&& forall|k: int| 0 <= k < of.len() ==> is_whole(#[trigger] made[k], of[k])
    &&& forall|q: Asked, w: World, at: Scope|
        #![trigger asked(before, row0, q), asks(q, w, at)]
        asked(before, row0, q) && asks(q, w, at) && walk_on(q, of) ==> {
            &&& goes_with(unbound(q), before, after)
            &&& row1 == row0
            &&& ready(q, w, before, after) ==> forall|k: int|
                0 <= k < of.len() ==> means_call(#[trigger] made[k], q, w, at, of[k])
        }
}

/// Whether one aggregate was walked: its test first, then its value.
pub(in crate::kql) open spec fn walks_call(
    k1: Kql,
    row1: Row,
    km: Kql,
    rowm: Row,
    k2: Kql,
    row2: Row,
    ask: Said,
    one: Made,
) -> bool {
    &&& is_whole(one, ask)
    &&& match (ask.test, one.meets) {
        (Some(p), Some(meets)) => walks_test(k1, row1, km, rowm, p, meets),
        _ => km == k1 && rowm == row1,
    }
    &&& match (ask.value, one.value) {
        (Some(x), Some(of)) => walks_term(km, rowm, k2, row2, x, of),
        _ => k2 == km && row2 == rowm,
    }
}

/// What it promises of one place.
proof fn lemma_one_call(
    k1: Kql,
    row1: Row,
    km: Kql,
    rowm: Row,
    k2: Kql,
    row2: Row,
    ask: Said,
    one: Made,
    q: Asked,
    w: World,
    at: Scope,
)
    requires
        walks_call(k1, row1, km, rowm, k2, row2, ask, one),
        asked(k1, row1, q),
        asks(q, w, at),
        walks_on(q, ask),
    ensures
        goes_with(unbound(q), k1, k2),
        row2 == row1,
        ready(q, w, k1, k2) ==> means_call(one, q, w, at, ask),
{
    assert(goes_with(unbound(q), k1, km) && rowm == row1);
    assert(asked(km, rowm, q));
    assert(goes_with(unbound(q), km, k2) && row2 == rowm);
    if ready(q, w, k1, k2) {
        lemma_ready_at(q, w, k1, km, k2);
    }
}

/// One more of them.
pub(in crate::kql) proof fn lemma_one_more_call(
    k: Kql,
    row0: Row,
    k1: Kql,
    row1: Row,
    km: Kql,
    rowm: Row,
    k2: Kql,
    row2: Row,
    of: Seq<Said>,
    i: int,
    made: Seq<Made>,
    one: Made,
)
    requires
        0 <= i < of.len(),
        walks_calls(k, row0, k1, row1, of.take(i), made),
        walks_call(k1, row1, km, rowm, k2, row2, of[i], one),
    ensures
        walks_calls(k, row0, k2, row2, of.take(i + 1), made.push(one)),
{
    let more = of.take(i + 1);
    let all = made.push(one);
    assert forall|n: int| 0 <= n < more.len() implies is_whole(#[trigger] all[n], more[n]) by {
        if n < i {
            assert(all[n] == made[n] && more[n] == of.take(i)[n]);
        }
    }
    assert forall|q: Asked, w: World, at: Scope|
        #![trigger asked(k, row0, q), asks(q, w, at)]
        asked(k, row0, q) && asks(q, w, at) && walk_on(q, more) implies goes_with(unbound(q), k, k2)
        && row2 == row0 && (ready(q, w, k, k2) ==> forall|n: int|
        0 <= n < more.len() ==> means_call(#[trigger] all[n], q, w, at, more[n])) by {
        assert forall|n: int| 0 <= n < i implies walks_on(q, #[trigger] of.take(i)[n]) by {
            assert(more[n] == of.take(i)[n]);
        }
        assert(more[i] == of[i]);
        assert(goes_with(unbound(q), k, k1) && row1 == row0);
        assert(asked(k1, row1, q));
        lemma_one_call(k1, row1, km, rowm, k2, row2, of[i], one, q, w, at);
        if ready(q, w, k, k2) {
            lemma_ready_at(q, w, k, k1, k2);
            assert forall|n: int| 0 <= n < more.len() implies means_call(
                #[trigger] all[n],
                q,
                w,
                at,
                more[n],
            ) by {
                if n < i {
                    assert(all[n] == made[n] && more[n] == of.take(i)[n]);
                    assert(means_call(made[n], q, w, at, of.take(i)[n]));
                }
            }
        }
    }
}

// ------------------------------------------------------------------ what it asks of a row
/// Whether a row is one whose keys and aggregates are covered.
pub(super) open spec fn is_covered(
    q: Asked,
    t: Tabled,
    keys: Seq<Item>,
    asks: Seq<Said>,
) -> spec_fn(Record) -> bool {
    |row: Record|
        is_good(q, t, keys)(row) && forall|k: int|
            0 <= k < asks.len() ==> covers_ask(
                on_row(q, t, row),
                on_row(q, t, Seq::empty()),
                #[trigger] asks[k],
            )
}

/// What a test comes to at a row, where that is one outcome.
pub(in crate::kql) open spec fn truth_at(q: Asked, t: Tabled, p: Expr, row: Record) -> Truth {
    choose|b: Truth| #[trigger] settles_on(test(on_row(q, t, row), p), b)
}

/// What a value comes to at a row, where that is one.
pub(in crate::kql) open spec fn value_at(
    q: Asked,
    t: Tabled,
    which: Which,
    x: Expr,
    row: Record,
) -> Value {
    choose|v: Value| #[trigger]
        gives_one(which, type_of(on_row(q, t, Seq::empty()), x), value(on_row(q, t, row), x), v)
}

/// The rows that an aggregate reads, where it has a test: those that it is true of.
pub(in crate::kql) open spec fn reads_where(q: Asked, t: Tabled, ask: Said) -> Option<
    spec_fn(Record) -> bool,
> {
    match ask.test {
        Some(p) => Some(|row: Record| truth_at(q, t, p, row) is True),
        None => None,
    }
}

/// The type of what an aggregate reads, by the columns alone.
pub(in crate::kql) open spec fn reads_ty(q: Asked, t: Tabled, ask: Said) -> Type {
    read_type(on_row(q, t, Seq::empty()), ask)
}

/// What is made after the group of what a module's aggregate gives for such an expression.
pub(in crate::kql) open spec fn finish_of(q: Asked, t: Tabled, ask: Said, v: Value) -> Value {
    finished(ask.which, reads_ty(q, t, ask), v)
}

/// A value as it reads it: the least of texts passes over the empty ones.
pub(in crate::kql) open spec fn read_as(which: Which, ty: Type, v: Value) -> Value {
    if skips(which, ty) {
        no_empty(v)
    } else {
        v
    }
}

/// What it reads of each.
pub(in crate::kql) open spec fn reads_what(q: Asked, t: Tabled, ask: Said) -> Option<
    spec_fn(Record) -> Value,
> {
    match ask.value {
        Some(x) => Some(
            |row: Record|
                read_as(ask.which, reads_ty(q, t, ask), value_at(q, t, ask.which, x, row)),
        ),
        None => None,
    }
}

/// Whether its test and its value may come to those at a row: each may come to something at all.
pub(in crate::kql) open spec fn has_its_own(q: Asked, t: Tabled, ask: Said, row: Record) -> bool {
    &&& ask.test matches Some(p) ==> test(on_row(q, t, row), p)(
        Ok::<Truth, Stop>(truth_at(q, t, p, row)),
    )
    &&& ask.value matches Some(x) ==> {
        let v = value_at(q, t, ask.which, x, row);
        gives_one(ask.which, type_of(on_row(q, t, Seq::empty()), x), value(on_row(q, t, row), x), v)
            && value(on_row(q, t, row), x)(Ok::<Value, Stop>(v))
    }
}

/// A walk of covered aggregates at such a row.
pub(in crate::kql) proof fn lemma_calls_mean(
    k: Kql,
    row0: Row,
    after: Kql,
    row1: Row,
    each: Seq<Said>,
    made: Seq<Made>,
    q: Asked,
    t: Tabled,
    row: Record,
    w: World,
    here: Scope,
)
    requires
        walks_calls(k, row0, after, row1, each, made),
        reads_table(k, row0, q, t),
        fits_row(q, t, row),
        forall|n: int|
            0 <= n < each.len() ==> covers_ask(
                on_row(q, t, row),
                on_row(q, t, Seq::empty()),
                #[trigger] each[n],
            ),
        sees(q, w),
        bare(here),
        here.row == row,
    ensures
        goes_with(unbound(q), k, after),
        had_room(k, after) && crate::kql::frame::plans_said(after.s.named(), w) ==> forall|n: int|
            0 <= n < each.len() ==> means_call(
                #[trigger] made[n],
                on_row(q, t, row),
                w,
                here,
                each[n],
            ),
{
    let one = on_row(q, t, row);
    lemma_fits(q, t, row);
    lemma_given_here(k.given@, t.given, q, row, k.s.named());
    assert(asked(k, row0, one));
    assert(asks(one, w, here));
    assert forall|n: int| 0 <= n < each.len() implies walks_on(one, #[trigger] each[n]) by {
        assert(covers_ask(one, on_row(q, t, Seq::empty()), each[n]));
    }
}

/// What the module asks of a row is whether the test is true of it.
pub(in crate::kql) proof fn lemma_test_tells(
    q: Asked,
    t: Tabled,
    ask: Said,
    made: Made,
    w: World,
    here: Scope,
    c: means_as::Predicate,
)
    requires
        covers_ask(on_row(q, t, here.row), on_row(q, t, Seq::empty()), ask),
        means_call(made, on_row(q, t, here.row), w, here, ask),
        ask.test is Some,
        made.meets matches Some(p) && says(p.formal(), c),
    ensures
        reads_where(q, t, ask) matches Some(is) && tells(w, c, here, is(here.row)),
        test(on_row(q, t, here.row), ask.test->0)(
            Ok::<Truth, Stop>(truth_at(q, t, ask.test->0, here.row)),
        ),
{
    let p = ask.test->0;
    let may = test(on_row(q, t, here.row), p);
    let b = truth_at(q, t, p, here.row);
    assert(settles_on(may, b));
    assert(may_be(w, made.meets->0, here, may));
    assert(comes_to(w, c, here, may));
    reveal(comes_to);
    reveal(tells);
    assert forall|there: Scope| #[trigger] alike(there, here) implies pred(w, c, there) == Ok::<
        Truth,
        Stop,
    >(b) by {
        assert(may(pred(w, c, there)));
    }
    assert(alike(here, here));
    assert(may(pred(w, c, here)));
}

/// What the module reads of a row is its value.
pub(in crate::kql) proof fn lemma_value_given(
    q: Asked,
    t: Tabled,
    ask: Said,
    made: Made,
    w: World,
    here: Scope,
    x: means_as::Term,
)
    requires
        covers_ask(on_row(q, t, here.row), on_row(q, t, Seq::empty()), ask),
        means_call(made, on_row(q, t, here.row), w, here, ask),
        ask.value is Some,
        reads_term(ask.which, made, x),
    ensures
        reads_what(q, t, ask) matches Some(f) && term_gives(w, x, here, f(here.row)),
        ({
            let (which, x0) = (ask.which, ask.value->0);
            let v = value_at(q, t, which, x0, here.row);
            gives_one(
                which,
                type_of(on_row(q, t, Seq::empty()), x0),
                value(on_row(q, t, here.row), x0),
                v,
            ) && value(on_row(q, t, here.row), x0)(Ok::<Value, Stop>(v))
        }),
{
    let (which, x0) = (ask.which, ask.value->0);
    let here_q = on_row(q, t, here.row);
    let may = value(here_q, x0);
    let v = value_at(q, t, which, x0, here.row);
    assert(covers_read(here_q, on_row(q, t, Seq::empty()), which, x0));
    assert(gives_one(which, type_of(on_row(q, t, Seq::empty()), x0), may, v));
    assert(means_term(made.value->0, here_q, w, here, x0));
    assert(worth_any(w, (made.value->0).0, here, may));
    let ty = reads_ty(q, t, ask);
    assert((made.value->0).1 == read_type(on_row(q, t, Seq::empty()), ask));
    let from = choose|from: Term| #[trigger]
        reads_from(which, made, Some(from)) && says_term(from.formal(), x);
    let more = if skips(which, ty) {
        without_empty(may)
    } else {
        may
    };
    assert(worth_any(w, from, here, more));
    assert(comes(w, x, here, more));
    let u0 = read_as(which, ty, v);
    assert forall|f: Fate<Value>| #[trigger] more(f) implies f == Ok::<Value, Stop>(u0) by {
        if skips(which, ty) {
            let g = choose|g: Fate<Value>| #[trigger]
                may(g) && f == match g {
                    Ok(v) => Ok::<Value, Stop>(no_empty(v)),
                    Err(stop) => Err(stop),
                };
            assert(may(g));
        }
    }
    reveal(comes);
    reveal(term_gives);
    assert forall|there: Scope| #[trigger] alike(there, here) implies (term(w, x, there) matches Ok(
        u,
    ) && u == u0) by {
        assert(more(term(w, x, there)));
    }
    assert(alike(here, here));
    assert(more(term(w, x, here)));
    if skips(which, ty) {
        let f = term(w, x, here);
        let g = choose|g: Fate<Value>| #[trigger]
            may(g) && f == match g {
                Ok(v) => Ok::<Value, Stop>(no_empty(v)),
                Err(stop) => Err(stop),
            };
        assert(may(g));
    }
}

// ------------------------------------------------------------------ what a module says
/// The word of a module's aggregate.
pub(in crate::kql) open spec fn agg_of(which: Which, value: Option<Term>) -> Agg {
    match value {
        None => Agg::Rows,
        Some(of) => match which {
            Which::Rows => Agg::Rows,
            Which::Distinct | Which::Near => Agg::Distinct(of),
            Which::List => Agg::List(of),
            Which::Set => Agg::Set(of),
            Which::Sum => Agg::Sum(of),
            Which::Min => Agg::Min(of),
            Which::Max => Agg::Max(of),
            Which::Avg => Agg::Avg(of),
            Which::Stdev => Agg::Stdev(of, Over::Sample, OfOne::Zero),
            Which::StdevAll => Agg::Stdev(of, Over::Population, OfOne::Zero),
            Which::Variance => Agg::Variance(of, Over::Sample, OfOne::Zero),
            Which::VarianceAll => Agg::Variance(of, Over::Population, OfOne::Zero),
            Which::Any => Agg::Any(of),
            // One of these says its number too: [`is_percentile`].
            Which::Percentile => Agg::Rows,
        },
    }
}

/// Over how many such a spread is.
pub(in crate::kql) open spec fn over_of(which: Which) -> Over {
    if which is StdevAll || which is VarianceAll {
        Over::Population
    } else {
        Over::Sample
    }
}

/// Whether a limit is this number, whoever says so.
pub(in crate::kql) open spec fn is_most(j: formal::Json, most: nat) -> bool {
    forall|c: means_as::Choice<nat>| #[trigger]
        form::count(j) == Some(c) ==> c == means_as::Choice::Set(most)
}

/// An aggregate of a module that is a percentile, by the nearest rank.
pub(in crate::kql) open spec fn is_percentile(
    j: formal::Json,
    column: Text,
    value: Option<Term>,
    at: Option<Value>,
) -> bool {
    exists|p: Json, method: Choice<Method>, v: formal::Json|
        form::a_number(opentide_mir::json(p)) == at && method.formal() == Method::Nearest.formal()
            && #[trigger] put_in(
            aggregate_json(column, Agg::Percentile(value->0, p, method)),
            "estimate"@,
            v,
            j,
        )
}

/// An aggregate of a module that gives what KQL's does of a value of a type that suits it.
pub(in crate::kql) open spec fn is_base(
    j: formal::Json,
    column: Text,
    which: Which,
    ty: Type,
    value: Option<Term>,
    most: Beside,
) -> bool {
    let base = aggregate_json(column, agg_of(which, value));
    match which {
        Which::Near => exists|v: formal::Json| #[trigger] put_in(base, "estimate"@, v, j),
        Which::List | Which::Set => exists|v: formal::Json|
            is_most(v, most.many()) && #[trigger] put_in(base, "max"@, v, j),
        Which::Sum => put_in(
            base,
            "empty"@,
            if ty == Type::Span {
                formal::Json::Str("nothing"@)
            } else {
                formal::Json::Int(0)
            },
            j,
        ),
        Which::Avg => if number_type(ty) {
            put_in(base, "empty"@, formal::Json::Str("nothing"@), j)
        } else {
            j == base
        },
        Which::Min | Which::Max => if ty == Type::Str {
            put_in(base, "empty"@, formal::Json::Str(Seq::empty()), j)
        } else {
            j == base
        },
        Which::Percentile => value is Some && is_percentile(j, column, value, most.percent()),
        _ => j == base,
    }
}

/// The type that the walk gave its value.
pub(in crate::kql) open spec fn made_ty(made: Made) -> Type {
    match made.value {
        Some(of) => of.1,
        None => Type::Unknown,
    }
}

/// Whether a term is what one made so reads: its value, where it has one, and of the least of
/// texts that value but for the empty text.
pub(in crate::kql) open spec fn reads_from(which: Which, made: Made, from: Option<Term>) -> bool {
    match (made.value, from) {
        (Some(of), Some(from)) => if skips(which, of.1) {
            passes_over(from, of.0)
        } else {
            from == of.0
        },
        (None, None) => true,
        _ => false,
    }
}

/// The same of the term of a module.
pub(in crate::kql) open spec fn reads_term(which: Which, made: Made, x: means_as::Term) -> bool {
    exists|from: Term| #[trigger] reads_from(which, made, Some(from)) && says_term(from.formal(), x)
}

/// What one so made is before its condition and its place.
pub(in crate::kql) open spec fn is_first(
    j: formal::Json,
    column: Text,
    ask: Said,
    made: Made,
) -> bool {
    let s = ask;
    exists|from: Option<Term>| #[trigger]
        reads_from(s.which, made, from) && is_base(j, column, s.which, made_ty(made), from, s.most)
}

/// The same with its condition, where it has one, and with its place.
pub(in crate::kql) open spec fn is_agg(
    j: formal::Json,
    column: Text,
    ask: Said,
    made: Made,
) -> bool {
    match made.meets {
        None => exists|base: formal::Json| #[trigger]
            is_first(base, column, ask, made) && dressed(j, base),
        Some(p) => exists|base: formal::Json, bare: formal::Json| #[trigger]
            is_first(base, column, ask, made) && #[trigger] put_in(base, "where"@, p.formal(), bare)
                && dressed(j, bare),
    }
}

/// One made so is such an aggregate.
pub(in crate::kql) proof fn lemma_is_agg(
    base: formal::Json,
    bare: formal::Json,
    j: formal::Json,
    column: Text,
    ask: Said,
    made: Made,
    from: Option<Term>,
)
    requires
        reads_from(ask.which, made, from),
        is_base(base, column, ask.which, made_ty(made), from, ask.most),
        match made.meets {
            Some(p) => put_in(base, "where"@, p.formal(), bare),
            None => bare == base,
        },
        dressed(j, bare),
    ensures
        is_agg(j, column, ask, made),
{
    assert(is_first(base, column, ask, made));
    if let Some(p) = made.meets {
        assert(put_in(base, "where"@, p.formal(), bare) && dressed(j, bare));
    }
}

/// The aggregates of a module under these names.
pub(in crate::kql) open spec fn are_aggs(
    aggs: Seq<formal::Json>,
    names: Seq<Text>,
    of: Seq<Said>,
    made: Seq<Made>,
) -> bool {
    &&& aggs.len() == names.len()
    &&& aggs.len() == made.len()
    &&& aggs.len() == of.len()
    &&& forall|k: int| 0 <= k < aggs.len() ==> is_agg(#[trigger] aggs[k], names[k], of[k], made[k])
}

/// What such an aggregate is read as.
pub(in crate::kql) open spec fn is_read(a: means_as::Aggregate, ask: Said, made: Made) -> bool {
    let s = ask;
    &&& !a.each
    &&& a.order is None
    &&& a.estimate is Some ==> s.which is Near || s.which is Percentile
    &&& match s.which {
        Which::Rows => a.agg is Count,
        Which::Distinct | Which::Near => a.agg is Distinct,
        Which::List => a.agg is List,
        Which::Set => a.agg is Distincts,
        Which::Sum => a.agg is Sum,
        Which::Min => a.agg is Min,
        Which::Max => a.agg is Max,
        Which::Avg => a.agg is Avg,
        Which::Any => a.agg is Any,
        Which::Percentile => a.agg matches means_as::Agg::Percentile(p, method) && Some(p)
            == s.most.percent() && method == means_as::Choice::Set(Method::Nearest),
        Which::Stdev | Which::StdevAll => a.agg == means_as::Agg::Stdev(
            means_as::Choice::Set(over_of(s.which)),
            means_as::Choice::Set(OfOne::Zero),
        ),
        Which::Variance | Which::VarianceAll => a.agg == means_as::Agg::Variance(
            means_as::Choice::Set(over_of(s.which)),
            means_as::Choice::Set(OfOne::Zero),
        ),
    }
    &&& collects(s.which) ==> a.max == Some(means_as::Choice::Set(s.most.many())) && a.empty is None
    &&& s.which is Sum ==> a.empty == Some(
        if made_ty(made) == Type::Span {
            Value::Str("nothing"@)
        } else {
            Value::Int(0)
        },
    )
    &&& s.which is Avg ==> a.empty == Some(
        if number_type(made_ty(made)) {
            Value::Str("nothing"@)
        } else {
            Value::Missing
        },
    )
    &&& s.which is Min || s.which is Max ==> a.empty == Some(
        if made_ty(made) == Type::Str {
            Value::Str(Seq::empty())
        } else {
            Value::Missing
        },
    )
    &&& match (made.value, a.of) {
        (Some(_), Some(x)) => reads_term(s.which, made, x),
        (None, None) => true,
        _ => false,
    }
    &&& match (made.meets, a.condition) {
        (Some(p), Some(c)) => says(p.formal(), c),
        (None, None) => true,
        _ => false,
    }
}

/// What stands under the names of the aggregate alone.
proof fn lemma_base_has(column: Text, agg: Agg)
    requires
        agg.says().1.len() == 0 || agg is Stdev || agg is Variance || agg is Percentile,
    ensures
        ({
            let j = aggregate_json(column, agg);
            &&& j is Object
            &&& get(j, "name"@) == Some(formal::Json::Str(column))
            &&& get(j, "agg"@) == Some(formal::Json::Str(agg.says().0))
            &&& get(j, "of"@) == match agg.reads() {
                Some(of) => Some(of.formal()),
                None => None,
            }
            &&& get(j, "where"@) is None
            &&& get(j, "elements"@) is None
            &&& get(j, "order"@) is None
            &&& get(j, "max"@) is None
            &&& get(j, "empty"@) is None
            &&& get(j, "estimate"@) is None
            &&& agg matches Agg::Stdev(_, over, one) ==> get(j, "over"@) == Some(over.formal())
                && get(j, "one"@) == Some(one.formal())
            &&& agg matches Agg::Variance(_, over, one) ==> get(j, "over"@) == Some(over.formal())
                && get(j, "one"@) == Some(one.formal())
            &&& agg matches Agg::Percentile(_, p, method) ==> get(j, "p"@) == Some(
                opentide_mir::json(p),
            ) && get(j, "method"@) == Some(method.formal())
        }),
{
    letters!["name" "agg" "of" "where" "elements" "order" "max" "empty" "estimate" "over" "one"
        "p" "method"];
    let j = aggregate_json(column, agg);
    let head = seq![
        ("name"@, formal::Json::Str(column)),
        ("agg"@, formal::Json::Str(agg.says().0)),
    ];
    let all = match agg.reads() {
        Some(of) => head.push(("of"@, of.formal())),
        None => head,
    } + agg.says().1;
    assert(j->Object_0 =~= all);
    crate::made::lemma_absent(all);
    crate::made::lemma_there(all, 0);
    crate::made::lemma_there(all, 1);
    if agg.reads() is Some {
        crate::made::lemma_there(all, 2);
    }
    if agg is Stdev || agg is Variance || agg is Percentile {
        crate::made::lemma_there(all, 3);
        crate::made::lemma_there(all, 4);
    }
}

/// What such an aggregate is read as.
pub(in crate::kql) proof fn lemma_agg_read(
    j: formal::Json,
    column: Text,
    ask: Said,
    made: Made,
    a: means_as::Aggregate,
)
    requires
        says_aggregate(j, a),
        is_asked(ask),
        is_whole(made, ask),
        is_agg(j, column, ask, made),
    ensures
        a.name == column,
        is_read(a, ask, made),
{
    letters!["name" "agg" "of" "where" "elements" "order" "max" "empty" "estimate" "at" "via"
        "written" "over" "one" "p" "method"];
    letters!["count" "distinct" "list" "set" "sum" "min" "max" "avg" "stdev" "variance"
        "percentile" "first" "last" "any" "missing" "nothing"];
    let s = ask;
    lemma_aggregate_says(j, a);
    assert(Seq::<char>::empty() != "missing"@) by {
        assert("missing"@.len() == 7);
    }
    reveal(form::agg);
    let base = choose|base: formal::Json| #[trigger]
        is_first(base, column, ask, made) && match made.meets {
            None => dressed(j, base),
            Some(p) => exists|bare: formal::Json| #[trigger]
                put_in(base, "where"@, p.formal(), bare) && dressed(j, bare),
        };
    let bare = match made.meets {
        None => base,
        Some(p) => choose|bare: formal::Json| #[trigger]
            put_in(base, "where"@, p.formal(), bare) && dressed(j, bare),
    };
    let value = choose|from: Option<Term>| #[trigger]
        reads_from(s.which, made, from) && is_base(
            base,
            column,
            s.which,
            made_ty(made),
            from,
            s.most,
        );
    let agg = if s.which is Percentile {
        let (p, method, _) = choose|p: Json, method: Choice<Method>, v: formal::Json|
            form::a_number(opentide_mir::json(p)) == s.most.percent() && method.formal()
                == Method::Nearest.formal() && #[trigger] put_in(
                aggregate_json(column, Agg::Percentile(value->0, p, method)),
                "estimate"@,
                v,
                base,
            );
        Agg::Percentile(value->0, p, method)
    } else {
        agg_of(s.which, value)
    };
    lemma_base_has(column, agg);
    let first = aggregate_json(column, agg);
    assert(get(base, "name"@) == get(first, "name"@));
    assert(get(base, "agg"@) == get(first, "agg"@));
    assert(get(base, "of"@) == get(first, "of"@));
    assert(get(base, "where"@) == get(first, "where"@));
    assert(get(base, "elements"@) == get(first, "elements"@));
    assert(get(base, "order"@) == get(first, "order"@));
    assert(get(j, "name"@) == get(bare, "name"@) && get(bare, "name"@) == get(base, "name"@));
    assert(get(j, "agg"@) == get(bare, "agg"@) && get(bare, "agg"@) == get(base, "agg"@));
    assert(get(j, "of"@) == get(bare, "of"@) && get(bare, "of"@) == get(base, "of"@));
    assert(get(j, "where"@) == get(bare, "where"@));
    assert(get(j, "elements"@) == get(bare, "elements"@) && get(bare, "elements"@) == get(
        base,
        "elements"@,
    ));
    assert(get(j, "order"@) == get(bare, "order"@) && get(bare, "order"@) == get(base, "order"@));
    assert(get(j, "over"@) == get(bare, "over"@) && get(bare, "over"@) == get(base, "over"@) && get(
        base,
        "over"@,
    ) == get(first, "over"@));
    assert(get(j, "one"@) == get(bare, "one"@) && get(bare, "one"@) == get(base, "one"@) && get(
        base,
        "one"@,
    ) == get(first, "one"@));
    if spreads(s.which) {
        lemma_agg_spread(j, a.agg, agg.says().0, over_of(s.which), OfOne::Zero);
    }
    if let Agg::Percentile(_, p, method) = agg {
        assert(get(j, "p"@) == get(bare, "p"@) && get(bare, "p"@) == get(base, "p"@) && get(
            base,
            "p"@,
        ) == get(first, "p"@));
        assert(get(j, "method"@) == get(bare, "method"@) && get(bare, "method"@) == get(
            base,
            "method"@,
        ) && get(base, "method"@) == get(first, "method"@));
        lemma_agg_percentile(j, a.agg, opentide_mir::json(p), method.formal());
        Method::Nearest.lemma_reads();
    }
    assert(get(j, "max"@) == get(bare, "max"@) && get(bare, "max"@) == get(base, "max"@));
    assert(get(j, "empty"@) == get(bare, "empty"@) && get(bare, "empty"@) == get(base, "empty"@));
    assert(get(j, "estimate"@) == get(bare, "estimate"@) && get(bare, "estimate"@) == get(
        base,
        "estimate"@,
    ));
}

} // verus!
