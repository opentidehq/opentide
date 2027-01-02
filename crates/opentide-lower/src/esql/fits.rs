//! The contracts of ES|QL's lowering: when a question of [`meaning`] belongs to
//! a place of the lowering, and what a term or a predicate made there has to be.
//!
//! A function that gives a [`Val`] for an expression keeps [`gives_expr`]. One
//! that gives a [`Predicate`] for a condition keeps [`truth_of`]. Both say
//! [`keeps`] of the lowering's state. Each holds for every question, world and
//! scope that [`fits`] the state, and for an expression that is [`covered`].
//!
//! The theorem holds of an expression that is `proved` (no part [`waits`]) and
//! [`covered`]. Waiting are the calls of `fits_call::call_pending`, `LIKE` and
//! `RLIKE` as `like_proof::like_waits` says, `IN` of a query or of a casing (but with
//! texts that are not all one, [`cased_texts`]), a list that holds more than plain values,
//! casts, and chains of operators with an `unsigned_long` operand. `:`, `MATCH`,
//! `MATCH_PHRASE`, `KQL` and `QSTR` are proved but of what is no column beside a type that
//! only the mapping says, which `matched_proof::agrees_matched` leaves out. An expression beside the aggregates
//! of a `STATS` is not covered, nor is `*` or a map of options.
//!
//! [`covered`] leaves out each part where the meaning and the lowering are known
//! to differ. Each `agrees_…` here is one of those, and a proof that finds
//! another adds it there. Of what does not wait, it leaves out:
//!
//! - every parameter (`opaque`);
//! - a query that does not parse or has a text that does not read (`read`);
//! - a number written with a sign, or too large for a `long` and a `double`
//!   (`written_types`, `number`);
//! - `-x` of `-2147483648`, of a span in a text, or of a number too large once
//!   negated (`minus_types`, `minus`);
//! - a span of months, years, no unit or a number that is not digits, or in a
//!   text that starts with a sign (`interval`, `span_text`);
//! - an `integer` column that holds a fraction (`range`);
//! - a `CASE` of one argument, of `*` or a map as an argument, or of values of two
//!   types that it does not cast, which Elasticsearch refuses (`case_types`); a first
//!   value whose type only the mapping says; a list that a `CASE` of a `double`
//!   casts (`case_values`);
//! - an `AND`, `OR` or `NOT` where what `shares`, `contradict` and `lone` find is
//!   not what the meaning does, or where the two see different parts that are
//!   null or settled before a row is read (`joined`, `left`, `any`, `lone`,
//!   `choosing`);
//! - a call whose row gives a list, or that the engine answers otherwise than its row
//!   says where the row is too large to be written (`rows`);
//! - an `IN` that lists a null, or, beside another value, a value that is a list of
//!   several (`among`);
//! - a whole number past 2^53 beside a fraction, which Elasticsearch compares as two
//!   `double`s (`compared`, `among`);
//! - an `AND`, or an `OR` of such, of which Elasticsearch works out more before it reads
//!   a row than the meaning says, where that shows: under `NOT`, as a value, and beside
//!   `IS NULL` (`before_rows`). What it works out across two `WHERE`s or through a column that an
//!   `EVAL` copies is in no theorem.
//!
//! The other `agrees_…` of [`covered`] are about what waits: chains (`chain`,
//! `chain_types`), casts and conversions to a period (`cast`, `period`), calls
//! and their functions (`call`, `case_types`, `substring`, `list_types`,
//! `truncation`, `functions`) and casings in comparisons (`casing`).
//!
//! The functions of code that `fits_call::coded_called` names are each proved in their own
//! file, for arguments none of which waits, and `call::code_call` joins them. Some are
//! proved by themselves only, and their calls still wait: `TBUCKET`, `TO_TIMEDURATION`,
//! `BUCKET` of four arguments. So are the comparisons of a
//! text with `TO_LOWER` or `TO_UPPER` (`recased`, `equal_in_case`), of two
//! values (`equal`, `ordered`) and the `IN` of values (`one_of`).
//!
//! Only ghost code: a normal build has none of it.
//!
//! [`meaning`]: super::meaning

use opentide_esql::reading::{Call, Compare, Expr, Kind, Says, Sign};
use opentide_semantics::canonical::get;
use opentide_semantics::env::{Env, Scope};
use opentide_semantics::formed::admits;
use opentide_semantics::function::{date_diff, different, present, trimmed_end, trimmed_start};
use opentide_semantics::json::{self as formal, as_text};
use opentide_semantics::meaning::World;
use opentide_semantics::number::{Operation, arithmetic, divide, is_finite};
use opentide_semantics::text::{
    Asks, digits_value, fold, int_text, leading, read_number, regex_matches, starts,
};
use opentide_semantics::truth::{Truth, not};
use opentide_semantics::unicode::unicode_space;
use opentide_semantics::value::{Text, Value, column, key, listed, one};
use opentide_semantics::words::{Case, DateCount, DateUnit, Dialect};
use vstd::prelude::*;

use super::among_proof::agrees_among;
use super::array_proof::{agrees_array, plain_list};
use super::cased_proof::{agrees_cased, casing_of};
use super::compared_proof::plain_address;
use super::compared_said::{agrees_compared, negated_asked, reads_alike};
use super::condition::{Number, Written};
use super::dates_proof::quoted;
use super::expr;
use super::expr::{Lower, Stands};
use super::fits_call::{
    agrees_call_types, agrees_calls, agrees_coded, agrees_rounding, agrees_rows, call_pending,
    cast_converts,
};
use super::meaning::{self, Asked};
use super::staged::events_seen;
use super::value::{Length, Ty, Val, address_of};
use crate::form::{Constant, Predicate, Term, Value as _};
use crate::made::plainly;
use crate::texts::time::instant_in;
use crate::told::filled::{stays_truth, stays_worth, tidy, tidy_test};
use crate::told::{second, there, value_in};

verus! {

// The state -----------------------------------------------------------------------
/// What is known of one column.
pub(super) open spec fn column_of(c: expr::Column) -> meaning::Column {
    meaning::Column { stored: c.stored@, ty: c.ty, single: c.one }
}

/// The columns of a list, the first of a name being the one that counts.
pub(super) open spec fn known_of(list: Seq<(String, expr::Column)>) -> Map<Text, meaning::Column>
    decreases list.len(),
{
    if list.len() == 0 {
        Map::empty()
    } else {
        known_of(list.drop_first()).insert(list[0].0@, column_of(list[0].1))
    }
}

/// The columns of the lowering as the meaning knows them.
pub(super) open spec fn cols_of(env: expr::Env) -> meaning::Columns {
    meaning::Columns {
        known: known_of(env.columns.0@),
        open: env.open,
        ecs: env.open && env.ecs,
        clock: env.clock,
    }
}

/// What a lowering of a part leaves as it was: all that [`fits`] reads. Beside
/// the aggregates of a `STATS`, an aggregate is added to those found.
pub(super) open spec fn keeps(before: Lower<'_>, after: Lower<'_>) -> bool {
    &&& after.env == before.env
    &&& after.aggs is None <==> before.aggs is None
    &&& after.text@ == before.text@
    &&& before.aggs is None ==> after.carried == before.carried && after.last_cut == before.last_cut
    &&& extends(before, after)
}

/// The same of a command that puts new columns beside those of the query.
pub(super) open spec fn keeps_all_but_carried(before: Lower<'_>, after: Lower<'_>) -> bool {
    &&& after.env == before.env
    &&& after.aggs is None <==> before.aggs is None
    &&& after.text@ == before.text@
    &&& before.aggs is None ==> after.last_cut == before.last_cut
    &&& extends(before, after)
}

/// Whether the session of a lowering has, after a step, each plan it had a name for, in
/// its place: the plans only grow. `x IN (FROM …)` lowers a query, which may push plans of
/// its own.
pub(super) open spec fn extends(before: Lower<'_>, after: Lower<'_>) -> bool {
    &&& before.s.named().is_prefix_of(after.s.named())
    &&& after.names == before.names
}

/// A lowering step that changes nothing extends.
pub(super) broadcast proof fn lemma_extends_refl(l: Lower<'_>)
    ensures
        #[trigger] extends(l, l),
{
    assert(l.s.named().subrange(0, l.s.named().len() as int) =~= l.s.named());
}

/// Two steps that extend are one.
pub(super) broadcast proof fn lemma_extends_trans(a: Lower<'_>, b: Lower<'_>, c: Lower<'_>)
    requires
        #[trigger] extends(a, b),
        #[trigger] extends(b, c),
    ensures
        extends(a, c),
{
    let (x, y, z) = (a.s.named(), b.s.named(), c.s.named());
    assert forall|i: int| 0 <= i < x.len() implies #[trigger] x[i] == z.subrange(
        0,
        x.len() as int,
    )[i] by {
        assert(x[i] == y.subrange(0, x.len() as int)[i]);
        assert(y[i] == z.subrange(0, y.len() as int)[i]);
    }
    assert(x =~= z.subrange(0, x.len() as int));
}

/// Whether a column is said to hold no list.
pub(super) open spec fn said_single(cols: meaning::Columns, name: Text) -> bool {
    if cols.known.contains_key(name) {
        cols.known[name].single
    } else {
        name == "@timestamp"@ && cols.clock
    }
}

/// A column that is said to hold no list holds none in the row.
pub(super) open spec fn singles_hold(q: Asked) -> bool {
    forall|name: Text| said_single(q.cols, name) ==> !(#[trigger] meaning::read(q, name) is List)
}

/// What the row of `-x` gives.
pub(super) open spec fn negation_row(e: Env, own: Map<Text, Text>, now: int, v: Value) -> Value {
    meaning::by_row(e, own, now, "operator"@, "neg"@, seq![v])
}

/// What the row of `a % b` gives.
pub(super) open spec fn rest_row(
    e: Env,
    own: Map<Text, Text>,
    now: int,
    a: Value,
    b: Value,
) -> Value {
    meaning::by_row(e, own, now, "operator"@, "mod"@, seq![a, b])
}

/// What the profile's data is taken to be: each row that is a term or a test is
/// one that [`crate::told::filled`] covers, which a test of the profile reads of
/// them all. The rows of `-x` and `%` are strict, give no list, and read a list
/// of one value as that value, which no test reads.
pub(super) open spec fn rows_hold() -> bool {
    &&& meaning::row_written("operator"@, "neg"@)
    &&& meaning::row_written("operator"@, "mod"@)
    &&& forall|e: Env, own: Map<Text, Text>, now: int, v: Value|
        {
            let r = #[trigger] negation_row(e, own, now, v);
            &&& !(r is List)
            &&& r == negation_row(e, own, now, one(v))
            &&& one(v) is Missing || one(v) is List ==> r is Missing
        }
    &&& forall|e: Env, own: Map<Text, Text>, now: int, a: Value, b: Value|
        {
            let r = #[trigger] rest_row(e, own, now, a, b);
            &&& !(r is List)
            &&& r == rest_row(e, own, now, one(a), one(b))
            &&& one(a) is Missing || one(a) is List || one(b) is Missing || one(b) is List
                ==> r is Missing
        }
    &&& forall|of: Text, name: Text|
        if meaning::row_is_test(of, name) {
            tidy_test(#[trigger] meaning::row_of(of, name))
        } else {
            tidy(meaning::row_of(of, name))
        }
}

/// What the engine answers where it is asked for `-x` or `a % b` itself, which the
/// lowering does where the row's expression is too large to be written: what the row
/// gives.
///
/// This is assumed, and no test holds it. It is Elasticsearch's answer but for a few
/// values, since a question has the values and not their types: the smallest `integer`,
/// whose `-x` is null there (what is written around the row makes both null), `-x` of the
/// double 0, which is -0.0 there, `%` of a whole number past 2^53 beside a double, which
/// Elasticsearch rounds first, and types that it refuses.
#[verifier::opaque]
pub(super) open spec fn operators_answer(e: Env, own: Map<Text, Text>, now: int) -> bool {
    &&& forall|v: Value|
        crate::told::answer(e, meaning::upper("-"@), seq![v]) == #[trigger] negation_row(
            e,
            own,
            now,
            v,
        )
    &&& forall|a: Value, b: Value|
        crate::told::answer(e, meaning::upper("%"@), seq![a, b]) == #[trigger] rest_row(
            e,
            own,
            now,
            a,
            b,
        )
}

/// Whether a question, a world and a scope are those of the lowering's state. It
/// reads nothing of the scope but its row, so it stays in the body of a
/// `list_map`, where the elements differ.
pub(super) open spec fn fits(l: Lower<'_>, q: Asked, w: World, at: Scope) -> bool {
    &&& admits(
        w.module,
        w.env,
    )
    // Beside aggregates only the keys are columns, which `meaning` does not say.
    &&& l.aggs is None
    &&& q.env == w.env
    &&& q.own == w.module.tokenizers
    &&& q.now == w.run.now && q.events == events_seen(w.run)
    &&& q.text == l.text@
    &&& q.row == at.row
    &&& q.cols == cols_of(l.env)
    &&& singles_hold(q)
    &&& rows_hold()
    &&& operators_answer(q.env, q.own, q.now)
}

// Walking an expression -------------------------------------------------------------
/// Whether something holds of an expression and of every part of it.
pub open spec fn everywhere(of: Expr, f: spec_fn(Expr) -> bool) -> bool
    decreases of,
{
    &&& f(of)
    &&& match of.says {
        Says::List(items) => forall|i: int|
            0 <= i < items@.len() ==> everywhere((#[trigger] items@[i]).1, f),
        Says::Minus(x) => everywhere(*x, f),
        Says::Cast(x, _) => everywhere(*x, f),
        Says::Not(x) => everywhere(*x, f),
        Says::IsNull(x, _) => everywhere(*x, f),
        Says::Chain(first, rest) => everywhere(*first, f) && forall|i: int|
            0 <= i < rest@.len() ==> everywhere((#[trigger] rest@[i]).1, f),
        Says::Call(c) => forall|i: int|
            0 <= i < c.args@.len() ==> everywhere(#[trigger] c.args@[i], f),
        Says::All(parts) => forall|i: int|
            0 <= i < parts@.len() ==> everywhere(#[trigger] parts@[i], f),
        Says::Any(parts) => forall|i: int|
            0 <= i < parts@.len() ==> everywhere(#[trigger] parts@[i], f),
        Says::Compare(_, left, right) => everywhere(*left, f) && everywhere(*right, f),
        Says::In(x, _, values) => everywhere(*x, f) && forall|i: int|
            0 <= i < values@.len() ==> everywhere(#[trigger] values@[i], f),
        Says::InQuery(x, _, _) => everywhere(*x, f),
        Says::InTuples(operands, _) => forall|i: int|
            0 <= i < operands@.len() ==> everywhere(#[trigger] operands@[i], f),
        Says::Like(like) => everywhere(*like.of, f) && forall|i: int|
            0 <= i < like.patterns@.len() ==> everywhere(#[trigger] like.patterns@[i], f),
        Says::Match(field, asked) => everywhere(*field, f) && everywhere(*asked, f),
        _ => true,
    }
}

/// A step of a chain. What is said of each step is asked for under this name:
/// the type of a chain reads the steps themselves, and a fact about each step
/// that reads that type would else ask for itself without end.
pub(super) open spec fn step_at(rest: Seq<(Sign, Expr)>, i: int) -> (Sign, Expr) {
    rest[i]
}

// Where the two differ: types -----------------------------------------------------
/// The type of a sum of two as the lowering has it, `Ty::with`.
pub open spec fn with_type(a: Ty, b: Ty) -> Ty {
    if a is Null {
        b
    } else if b is Null {
        a
    } else if a is Time || b is Time {
        Ty::Time
    } else if a is Span && b is Span {
        Ty::Span
    } else if a is Double || b is Double {
        Ty::Double
    } else if a is Unknown || b is Unknown {
        Ty::Unknown
    } else if a is Long || b is Long {
        Ty::Long
    } else {
        Ty::Int
    }
}

/// The type the lowering gives one step: a span beside what has no known type
/// makes it a date.
pub(super) open spec fn lowered_sum(before: Ty, next: Ty) -> Ty {
    if next is Span && before is Unknown {
        Ty::Time
    } else {
        with_type(before, next)
    }
}

/// A chain: each step has the type here that the lowering gives it, and none is
/// one that the lowering asks of the engine as a whole. So no operand is `null`
/// beside another type, no span stands beside a number or a value of no known
/// type, no `boolean` or `keyword` is added, no step adds months, and what
/// stands before a step is no address, version or the like.
pub(super) open spec fn agrees_chain_types(cols: meaning::Columns, of: Expr) -> bool {
    of.says matches Says::Chain(first, rest) ==> forall|i: int|
        0 <= i < rest@.len() ==> {
            let next = (#[trigger] step_at(rest@, i)).1;
            let before = meaning::chain_type(cols, of, i as nat);
            let added = meaning::type_of(cols, next);
            &&& lowered_sum(before, added) == meaning::joined_type(before, added)
            &&& !uncomputed(before)
            &&& !calendar(meaning::span_of(next))
        }
}

/// `-x`: `-2147483648` is an `integer` to the lowering and a `long` here, and a
/// text that writes a span is none here.
pub(super) open spec fn agrees_minus_types(of: Expr) -> bool {
    of.says matches Says::Minus(x) ==> !(x.says is Text) && (x.says matches Says::Number(s)
        ==> digits_value(s@) != 0x8000_0000)
}

/// A number is written with no sign: the reader takes a `-` or a `+` apart.
pub(super) open spec fn agrees_written_types(of: Expr) -> bool {
    of.says matches Says::Number(s) ==> s@.len() > 0 ==> s@[0] != '-' && s@[0] != '+'
}

/// What Elasticsearch 9.5.6 takes of a `CASE`, and the lowering asks the engine
/// of the rest (see [`super::case_proof::agrees_case`]).
///
/// - One argument or none: it refuses them (`CASE(c)`, `CASE(*)`: "expects at
///   least two arguments").
/// - `*` or a map of options as an argument: its parser refuses `*` beside
///   another argument (`CASE(*, 1, 2)`: "no viable alternative"), and its type
///   check a map (`CASE(c, i, {"a": 1})`: "found value [{"a": 1}] type
///   [unsupported]").
/// - Values that differ in type, but for those it casts: a later `integer` or
///   `long` beside a first `long` or `double`, as `ImplicitCasting` of
///   `Analyzer.java` does (`CASE(c, 1.5, 1)` is `1.0` where `c` is false); the
///   rest it refuses (`CASE(c, 1, 2.5)`: "third argument of [CASE(c, 1, 2.5)]
///   must be [integer], found value [2.5] type [double]"; `CASE(c, i, a)` of an
///   `integer` and a `long` column the same). Null among them is accepted.
/// - A first value whose type only the mapping says, beside another value
///   (`CASE(c, s, "none")`): the lowering takes the sum of the types, which is
///   no type for it, and `meaning` the first (`agreed`).
pub(super) open spec fn agrees_case_types(cols: meaning::Columns, of: Expr) -> bool {
    super::case_proof::agrees_case(cols, of)
}

/// `*` and a map of options, which are written for a box as they are.
pub(super) open spec fn written_only(of: Expr) -> bool {
    of.says is Star || of.says is Options
}

/// What Elasticsearch refuses and the lowering asks the engine of: a query that
/// does not parse, a text with an escape that is not read (`EVAL a = "\q"`),
/// and `*` or a map as an operand (`EVAL a = -*`, `WHERE NOT *`).
pub(super) open spec fn agrees_read(of: Expr) -> bool {
    &&& !(of.says is Broken)
    &&& !(of.says matches Says::Text(None))
    &&& of.says matches Says::Not(x) ==> !written_only(*x)
    &&& of.says matches Says::All(parts) ==> forall|i: int|
        0 <= i < parts@.len() ==> !written_only(#[trigger] parts@[i])
    &&& of.says matches Says::Any(parts) ==> forall|i: int|
        0 <= i < parts@.len() ==> !written_only(#[trigger] parts@[i])
    &&& of.says matches Says::Minus(x) ==> !written_only(*x)
    &&& of.says matches Says::Cast(x, _) ==> !written_only(*x)
    &&& of.says matches Says::IsNull(x, _) ==> !written_only(*x)
    &&& of.says matches Says::Chain(first, rest) ==> rest@.len() > 0 && !written_only(*first)
        && forall|i: int| 0 <= i < rest@.len() ==> !written_only((#[trigger] rest@[i]).1)
}

/// Whether a name after `::` is one of the conversions' types.
pub uninterp spec fn cast_named(name: Text) -> bool;

/// `::` before a name that is no type, which Elasticsearch refuses
/// (`EVAL a = x::nothing`).
pub(super) open spec fn agrees_cast(of: Expr) -> bool {
    of.says matches Says::Cast(_, t) ==> cast_named(t@)
}

/// `SUBSTRING` of a negative length that the query writes: the lowering gives it
/// as a `null` of no type, where Elasticsearch and `meaning` type it as text
/// (`EVAL a = SUBSTRING(s, 1, -1)`). So it takes a length that is not `*` or a
/// map of options, which Elasticsearch refuses there.
pub(super) open spec fn agrees_substring(of: Expr) -> bool {
    of.says matches Says::Call(c) ==> (c.name@ == "substring"@ && c.args@.len() == 3 ==> {
        &&& !written_only(c.args@[2])
        &&& !(whole_literal(c.args@[2]) matches Some(n) && n < 0)
    })
}

/// Whether the lowering gives an expression the type that `meaning` does.
pub(super) open spec fn typed(cols: meaning::Columns, of: Expr) -> bool {
    everywhere(
        of,
        |e: Expr|
            {
                &&& agrees_chain_types(cols, e)
                &&& agrees_minus_types(e)
                &&& agrees_written_types(e)
                &&& agrees_case_types(cols, e)
                &&& agrees_read(e)
                &&& agrees_interval(e)
                &&& agrees_period(e)
                &&& agrees_truncation(cols, e)
                &&& agrees_number(e)
                &&& agrees_cast(e)
                &&& agrees_substring(e)
                &&& agrees_list_types(cols, e)
                &&& agrees_call_types(cols, e)
                &&& super::networks::agrees_network_types(cols, e)
            },
    )
}

/// A span converted to a period: the lowering types it as a span and computes
/// with it, as Elasticsearch does (`EVAL a = ts + TO_DATEPERIOD("3 days")`),
/// and `meaning` types it as `Other` and computes nothing of it. So does
/// `::date_period`.
#[verifier::opaque]
pub(super) open spec fn agrees_period(of: Expr) -> bool {
    &&& of.says matches Says::Call(c) ==> c.name@ != "to_dateperiod"@
    &&& of.says matches Says::Cast(_, t) ==> t@ != "date_period"@
}

/// Whether a span is written out, as an interval or a text, and is one of days
/// or of the clock that 64 bits of nanoseconds hold.
pub(super) open spec fn fixed_span(of: Expr) -> bool {
    &&& of.says is Interval || of.says is Text
    &&& of.says is Interval ==> agrees_interval(of)
    &&& representable(meaning::span_of(of))
    &&& meaning::span_of(of) matches Some(meaning::Span::Days(_) | meaning::Span::Clock(_))
}

/// `DATE_TRUNC`, `BUCKET` and `TBUCKET` are proved for a span that the query
/// writes out ([`fixed_span`]) and a date that is typed as one. Left out:
///
/// - Months and years in a text (`DATE_TRUNC("1 month", d)`): that the first
///   instant written out reads back as itself is not shown (#5242).
/// - A span that a conversion makes (`DATE_TRUNC("1 day"::time_duration, d)`),
///   which the lowering asks the engine of.
/// - `BUCKET` of numbers (`BUCKET(n, 5)`): the lowering is `Bucket.java`'s
///   `Mul(Floor(Div(field, width)), width)` of doubles, as `meaning::bucket_of` is
///   (cases: "BUCKET of whole numbers is a double", "BUCKET(f, 0.1) rounds the
///   quotient to a double first", "BUCKET(n, -5)", "BUCKET(n, 0) is null"). That
///   its term gives what `bucket_of` does is not shown: `floor` gives a whole
///   number that fits 64 bits, where `bucket_of` has no such limit (#5242).
/// - A date of a type that only the mapping says: `meaning` types the call as
///   its date, and the lowering as a date (`DATE_TRUNC(1 day, a.b)`).
pub(super) open spec fn agrees_truncation(cols: meaning::Columns, of: Expr) -> bool {
    of.says matches Says::Call(c) ==> {
        &&& c.name@ == "date_trunc"@ && c.args@.len() == 2 ==> fixed_span(c.args@[0])
            && meaning::type_of(cols, c.args@[1]) is Time
        &&& c.name@ == "bucket"@ && c.args@.len() == 2 ==> fixed_span(c.args@[1])
            && meaning::type_of(
            cols,
            c.args@[0],
        ) is Time
        // What follows the value is a number of buckets, and its two ends.
        &&& c.name@ == "bucket"@ && c.args@.len() > 2 ==> !(meaning::type_of(
            cols,
            c.args@[1],
        ) is Span) && !written_only(c.args@[0]) && !written_only(c.args@[1])
        &&& c.name@ == "tbucket"@ && c.args@.len() == 1 ==> fixed_span(c.args@[0])
    }
}

// Where the two differ: values ----------------------------------------------------
/// A type that arithmetic is the engine's to do with.
pub(super) open spec fn uncomputed(t: Ty) -> bool {
    t is Other || t is Ip || t is Version || t is Vector || t is Summary
}

/// A chain: no operand is of a type whose arithmetic the lowering asks of the
/// engine, and two dates or two spans are not divided.
pub(super) open spec fn agrees_chain(q: Asked, of: Expr) -> bool {
    of.says matches Says::Chain(first, rest) ==> forall|i: int|
        0 <= i < rest@.len() ==> {
            let (sign, next) = #[trigger] step_at(rest@, i);
            let added = meaning::type_of(q.cols, next);
            let joined = meaning::joined_type(meaning::chain_type(q.cols, of, i as nat), added);
            &&& !uncomputed(added)
            &&& sign is Over ==> joined is Int || joined is Long || joined is Double
                || joined is Unknown
        }
}

/// `-x`: a duration is negated as a number only where the query writes the span.
/// A number that is too large for a `long` once negated is asked of the engine.
pub(super) open spec fn agrees_minus(q: Asked, of: Expr) -> bool {
    of.says matches Says::Minus(x) ==> (one(meaning::value(q, *x)) is Duration
        ==> x.says is Interval) && (x.says matches Says::Number(s) ==> !refused(seq!['-'] + s@))
}

/// Whether the lowering has a length for a span: its nanoseconds, or its months,
/// fit 64 bits.
pub(super) open spec fn representable(of: Option<meaning::Span>) -> bool {
    match of {
        Some(meaning::Span::Clock(n)) => fits_64(n),
        Some(meaning::Span::Days(n)) => fits_64(n * 86_400_000_000_000),
        // Not `-2^63`: its digits are more than an `i64` holds.
        Some(meaning::Span::Months(n)) => -0x7fff_ffff_ffff_ffff <= n <= 0x7fff_ffff_ffff_ffff,
        Some(meaning::Span::Years(n)) => fits_64(n * 12),
        None => true,
    }
}

/// Whether a number fits 64 bits with a sign.
pub(super) open spec fn fits_64(n: int) -> bool {
    -0x8000_0000_0000_0000 <= n <= 0x7fff_ffff_ffff_ffff
}

/// Whether a text is digits alone.
pub(super) open spec fn digits_only(of: Text) -> bool {
    forall|i: int| 0 <= i < of.len() ==> '0' <= #[trigger] of[i] <= '9'
}

/// A span of months or years is a text here and a box to the lowering, one that
/// is too long has no length there, and one of no unit is refused by the engine.
/// So is one of a number that is not digits (`1.5 days`), of which `meaning`
/// reads digits all the same.
pub(super) open spec fn agrees_interval(of: Expr) -> bool {
    &&& of.says matches Says::Interval(n, _) ==> n@.len() > 0 && digits_only(n@)
    &&& of.says is Interval ==> {
        &&& meaning::span_literal(of) is Some
        &&& !calendar(meaning::span_literal(of))
        &&& representable(meaning::span_literal(of))
    }
}

// Where the two differ: the range of `integer` -------------------------------------
/// What a step of a chain gives before `integer` cuts it to 32 bits.
pub(super) open spec fn unnarrowed(
    q: Asked,
    sign: Sign,
    a: Value,
    ta: Ty,
    name_a: Text,
    b: Value,
    tb: Ty,
    name_b: Text,
) -> Value {
    let (a, b) = (one(a), one(b));
    match sign {
        Sign::Plus => arithmetic(Operation::Add, a, b),
        Sign::Minus => arithmetic(Operation::Subtract, a, b),
        Sign::Times => arithmetic(Operation::Multiply, a, b),
        Sign::Over => divide(a, b, meaning::quotient(q.env, ta, tb, name_a, name_b)),
        Sign::Modulo => meaning::of_row(q, "operator"@, "mod"@, seq![a, b]),
    }
}

/// Whether a value is a whole number, none, or a list.
pub(super) open spec fn whole_or_none(v: Value) -> bool {
    one(v) is Int || one(v) is Missing || one(v) is List
}

/// An `integer` part holds a whole number of `integer` or nothing, as a column of
/// an index does. The module checks the range of a sum, a difference, a product
/// and a negation, but takes its operands to be whole: of `a + 1` over an `a`
/// that holds 1.5 it cuts the half. A quotient and a remainder of two such
/// numbers have 32 bits, but for the one quotient that the module tells apart. Where
/// a quotient cuts toward zero, both sides are whole numbers or none (a column of no
/// known type that the mapping says holds whole numbers holds them), and an
/// `integer` holds no number of 64 bits.
pub(super) open spec fn agrees_range(q: Asked, of: Expr) -> bool {
    &&& of.says matches Says::Chain(first, rest) ==> forall|i: int|
        0 <= i < rest@.len() ==> {
            let (sign, next) = #[trigger] step_at(rest@, i);
            let ta = meaning::chain_type(q.cols, of, i as nat);
            let tb = meaning::type_of(q.cols, next);
            let t = meaning::joined_type(ta, tb);
            let name_a = if i == 0 {
                meaning::operand_name(q.cols, *first)
            } else {
                "?"@
            };
            let name_b = meaning::operand_name(q.cols, next);
            let a = meaning::chain_value(q, of, i as nat);
            let b = meaning::value(q, next);
            let raw = unnarrowed(q, sign, a, ta, name_a, b, tb, name_b);
            &&& t is Int && !(sign is Over) && !(sign is Modulo) ==> raw is Int || raw is Missing
            &&& sign is Modulo ==> meaning::narrow(t, raw) == raw
            &&& sign is Over && !(meaning::quotient(q.env, ta, tb, name_a, name_b) is Truncate
                && meaning::wraps(t, one(a), one(b))) ==> meaning::narrow(t, raw) == raw
            &&& sign is Over && meaning::quotient(q.env, ta, tb, name_a, name_b) is Truncate
                ==> whole_or_none(a) && whole_or_none(b)
            &&& sign is Over && t is Int ==> one(a) != Value::Int(-0x8000_0000_0000_0000)
        }
    &&& of.says matches Says::Minus(x) ==> meaning::type_of(q.cols, *x) is Int && !(one(
        meaning::value(q, *x),
    ) is Duration) ==> {
        let row = negation_row(q.env, q.own, q.now, one(meaning::value(q, *x)));
        row is Int || row is Missing
    }
}

/// A number that no `long` and no finite `double` holds is asked of the engine.
pub(super) open spec fn agrees_number(of: Expr) -> bool {
    of.says matches Says::Number(s) ==> !refused(s@)
}

/// `MATCH` of two arguments takes no `*` and no map for either, which
/// Elasticsearch refuses (`MATCH(title, {"a": 1})`). It is opaque, since a proof
/// of another function has no use of it.
#[verifier::opaque]
pub(super) open spec fn agrees_match(c: Call) -> bool {
    (c.name@ == "match"@ || c.name@ == "match_phrase"@) && c.args@.len() == 2 ==> !written_only(
        c.args@[0],
    ) && !written_only(c.args@[1])
}

/// `MV_MIN` and `MV_MAX` give one value, and the engine that is asked for the function itself
/// answers what the call gives: where the row's expression is too large to be written, and
/// where what the values are has no order that a module knows.
#[verifier::opaque]
pub(super) open spec fn agrees_furthest_of(q: Asked, of: Expr) -> bool {
    of.says matches Says::Call(c) ==> (super::fits_call::furthest_called(c.name@, c.args@.len())
        ==> {
        let vs = meaning::values_to(q, of, 1);
        let given = meaning::by_row(q.env, q.own, q.now, "function"@, c.name@, vs);
        &&& !(meaning::value(q, of) is List)
        &&& meaning::held(given) == given
        &&& crate::told::answer(q.env, meaning::upper(c.name@), vs) == meaning::value(q, of)
    })
}

/// The lowering gives a rounding of a whole literal as that literal, which the
/// function around it then takes as written.
pub(super) open spec fn agrees_call(q: Asked, of: Expr) -> bool {
    of.says matches Says::Call(c) ==> {
        &&& agrees_match(c)
        &&& super::matched_proof::agrees_held(q, c)
        &&& (c.name@ == "match"@ || c.name@ == "match_phrase"@) && c.args@.len() == 2
            ==> super::matched_proof::agrees_matched(
            q,
            c.args@[0],
            c.args@[1],
            c.name@ == "match_phrase"@,
        )
        &&& agrees_furthest_of(q, of)
        &&& super::fits_call::agrees_nothing(q, of)
        &&& forall|i: int|
            0 <= i < c.args@.len() ==> ((#[trigger] c.args@[i]).says matches Says::Call(inner)
                ==> !(meaning::rounds(inner.name@) && inner.args@.len() > 0 && meaning::row_free(
                inner.args@[0],
            )))
    }
}

/// An `OR`: the lowering reads two comparisons of one operand as one `IN` where
/// they are written `==`, whatever their texts, and no `IN` and no pattern. An
/// `IN` of a casing that says one text twice is a box that asks the engine
/// (`open_in` of `meaning`), which the theorem leaves out: `WHERE TO_LOWER(s) IN
/// ("k", "k") OR c == 1` (cases "an IN of one text said twice beside false, over the
/// Kelvin sign", "… beside two parts that contradict …", "… beside itself and
/// another part …", "an IN of one text said twice in an OR, and NOT of it"). Two
/// tests of one casing for two texts are made one `IN` by the engine, whose casing
/// is computed (cases "TO_LOWER(s) == \"k\" OR TO_LOWER(s) == \"foo\"" and the
/// ones of `LIKE` and `IN` of one text in an `OR`).
pub(super) open spec fn agrees_any(of: Expr) -> bool {
    &&& of.says matches Says::Any(parts) ==> forall|i: int|
        0 <= i < parts@.len() ==> !meaning::lone_in(#[trigger] parts@[i])
    &&& of.says matches Says::Any(parts) ==> forall|i: int, j: int|
        0 <= i < parts@.len() && 0 <= j < parts@.len() && i != j && (#[trigger] meaning::cased_test(
            parts@[i],
        )) is Some && (#[trigger] meaning::cased_test(parts@[j])) is Some && (meaning::cased_test(
            parts@[i],
        )->0).0 == (meaning::cased_test(parts@[j])->0).0 ==> {
            &&& parts@[i].says is Compare && parts@[j].says is Compare
            &&& (meaning::cased_test(parts@[i])->0).1 != (meaning::cased_test(parts@[j])->0).1
        }
}

/// What a part of an `AND` asks of an operand (`asks`): the operand, the operator
/// and the literal, read as the type of the operand's column. A function of the
/// query's text, the columns and the part.
pub(super) open spec fn seen_asks(text: Text, cols: meaning::Columns, part: Expr) -> Option<
    (Expr, Compare, Literal),
> {
    match seen_against(part) {
        Some((of, op, literal)) => match seen_literal(cols, part, of, literal) {
            Some(written) => Some((of, op, written)),
            None => None,
        },
        None => None,
    }
}

/// A literal beside an operand, as a proof holds [`Written`].
pub(super) enum Literal {
    Text(Text),
    Open(Text),
    Number(Number),
    Address(std::net::Ipv6Addr),
}

/// The literal that the lowering holds.
pub(super) open spec fn literal_of(of: Written) -> Literal {
    match of {
        Written::Text(s) => Literal::Text(s@),
        Written::Open(s) => Literal::Open(s@),
        Written::Number(n) => Literal::Number(n),
        Written::Address(a) => Literal::Address(a),
    }
}

/// Whether an expression is a literal of a comparison (`is_literal`).
pub(super) open spec fn written_literal(of: Expr) -> bool {
    (of.says is Text || of.says is Number || of.says is Bool || of.says is Minus) && !of.has_name
}

/// The operand and the literal of an `IN` of one value, and of a `LIKE` or `RLIKE`
/// that one plain text alone matches (`asks_one_text`).
pub(super) open spec fn seen_one_text(part: Expr) -> Option<(Expr, Expr)> {
    let (test, under_not) = match part.says {
        Says::Not(of) => (*of, true),
        _ => (part, false),
    };
    match test.says {
        Says::In(of, is_not, values) => if is_not == under_not && values@.len() == 1
            && written_literal(values@[0]) && !written_literal(*of) {
            Some((*of, values@[0]))
        } else {
            None
        },
        Says::Like(like) => if like.is_not == under_not && !written_literal(*like.of)
            && super::like_proof::plain_like(like) && (like.is_regex || meaning::pattern_texts(
            like,
        )[0].len() > 0) {
            Some((*like.of, like.patterns@[0]))
        } else {
            None
        },
        _ => None,
    }
}

/// The operand, the operator and the literal of a comparison with one (`against`).
pub(super) open spec fn seen_beside(part: Expr) -> Option<(Expr, Compare, Expr)> {
    match part.says {
        Says::Compare(op, left, right) => if !written_literal(*left) && written_literal(*right) {
            Some((*left, op, *right))
        } else if written_literal(*left) && !written_literal(*right) {
            Some((*right, meaning::turned(op), *left))
        } else {
            None
        },
        _ => None,
    }
}

/// The operand that a part tests against a literal, the operator and the literal.
pub(super) open spec fn seen_against(part: Expr) -> Option<(Expr, Compare, Expr)> {
    match seen_one_text(part) {
        Some((of, literal)) => Some((of, Compare::Eq, literal)),
        None => seen_beside(part),
    }
}

/// What the lowering takes a literal for beside an operand: nothing beside a date,
/// a text beside a column of a known type as that type reads it, and a text that may
/// be of any type as `Open`.
pub(super) open spec fn seen_literal(
    cols: meaning::Columns,
    part: Expr,
    of: Expr,
    literal: Expr,
) -> Option<Literal> {
    let ty = if of.says matches Says::Name(Some(_)) {
        meaning::type_of(cols, of)
    } else {
        Ty::Unknown
    };
    let read = match meaning::text_literal(literal) {
        Some(s) => seen_read_as(s, ty),
        None => match literal.says {
            Says::Bool(b) => Some(Literal::Text(truth_text(b))),
            _ => match seen_number(literal) {
                Some(n) => Some(Literal::Number(n)),
                None => None,
            },
        },
    };
    if ty is Time {
        None
    } else {
        match read {
            Some(Literal::Text(s)) => if (ty is Unknown || ty is Version) && !(part.says is Like)
                && !meaning::is_casing(of) {
                Some(Literal::Open(s))
            } else {
                read
            },
            _ => read,
        }
    }
}

/// `true` or `false`.
pub(super) open spec fn truth_text(of: bool) -> Text {
    if of {
        "true"@
    } else {
        "false"@
    }
}

/// Whether a text is `true` in any case: any other is `false` beside a boolean.
pub(super) open spec fn says_true(of: Text) -> bool {
    fold(Case::Ascii, of) == "true"@
}

/// A text beside a column of this type (`read_as`).
pub(super) open spec fn seen_read_as(of: Text, ty: Ty) -> Option<Literal> {
    match ty {
        Ty::Ip => match address_written(of) {
            Some(at) => Some(Literal::Address(at)),
            None => None,
        },
        Ty::Bool => Some(Literal::Text(truth_text(says_true(of)))),
        _ => Some(Literal::Text(of)),
    }
}

/// The address that a text writes, as std reads it, an IPv4 one as the IPv6 one it maps
/// to.
pub(super) uninterp spec fn address_written(of: Text) -> Option<std::net::Ipv6Addr>;

/// The number that a text writes, as std reads a double.
pub(super) uninterp spec fn double_written(of: Text) -> Option<f64>;

/// The whole number that a text writes, as std reads one of 128 bits.
pub(super) uninterp spec fn whole_written(of: Text) -> Option<i128>;

/// The double below zero that this one is above it.
pub(super) uninterp spec fn double_negated(of: f64) -> f64;

/// How two doubles stand to one another, as std compares them.
pub(super) uninterp spec fn doubles_order(a: f64, b: f64) -> Option<core::cmp::Ordering>;

/// How two texts stand to one another, as std compares them.
pub(super) uninterp spec fn texts_order(a: Text, b: Text) -> core::cmp::Ordering;

/// Whether a value fails a comparison with a limit, whatever the type of the operand may
/// be (`cannot_stand`, which reads addresses, instants and versions as std does).
pub(super) uninterp spec fn seen_cannot_stand(value: Literal, op: Compare, limit: Literal) -> bool;

/// A whole number that a `long` or an `unsigned_long` holds; any other is a `double`
/// to the engine.
pub(super) open spec fn held(of: Option<int>) -> Option<i128> {
    match of {
        Some(n) => if i64::MIN <= n <= u64::MAX {
            Some(n as i128)
        } else {
            None
        },
        None => None,
    }
}

/// The number that a literal writes, with its signs (`number_of`).
pub(super) open spec fn seen_number(of: Expr) -> Option<Number>
    decreases of,
{
    match of.says {
        Says::Number(s) => match double_written(s@) {
            Some(x) => Some(
                Number {
                    real: x,
                    whole: held(
                        match whole_written(s@) {
                            Some(n) => Some(n as int),
                            None => None,
                        },
                    ),
                },
            ),
            None => None,
        },
        Says::Minus(x) => match seen_number(*x) {
            Some(n) => Some(
                Number {
                    real: double_negated(n.real),
                    whole: held(
                        match n.whole {
                            Some(n) => Some(-n),
                            None => None,
                        },
                    ),
                },
            ),
            None => None,
        },
        _ => None,
    }
}

/// How two whole numbers stand to one another.
pub(super) open spec fn wholes_order(a: int, b: int) -> core::cmp::Ordering {
    if a < b {
        core::cmp::Ordering::Less
    } else if a == b {
        core::cmp::Ordering::Equal
    } else {
        core::cmp::Ordering::Greater
    }
}

/// How two booleans stand to one another: `false` is below `true`.
pub(super) open spec fn truths_order(a: bool, b: bool) -> core::cmp::Ordering {
    if a == b {
        core::cmp::Ordering::Equal
    } else if b {
        core::cmp::Ordering::Less
    } else {
        core::cmp::Ordering::Greater
    }
}

/// How two numbers of the query stand to one another (`literals_order`): two whole ones
/// as they are, any others as doubles.
pub(super) open spec fn numbers_order(a: Number, b: Number) -> Option<core::cmp::Ordering> {
    match (a.whole, b.whole) {
        (Some(x), Some(y)) => Some(wholes_order(x as int, y as int)),
        _ => doubles_order(a.real, b.real),
    }
}

/// Whether some part of those that are asked rules out what one asks
/// (`ruled_out`). A function of the query's text and the two.
pub(super) open spec fn seen_ruled_out(
    text: Text,
    asked_for: (Expr, Compare, Literal),
    all: Seq<(Expr, Compare, Literal)>,
) -> bool {
    exists|i: int|
        0 <= i < all.len() && seen_same(text, asked_for.0, (#[trigger] all[i]).0)
            && seen_cannot_stand(asked_for.2, all[i].1, all[i].2)
}

/// What the lowering holds of what is asked, as the parts of the query it stands for.
pub(super) open spec fn asked_parts(held: Seq<(&Expr, Compare, Written)>) -> Seq<
    (Expr, Compare, Literal),
> {
    held.map_values(|a: (&Expr, Compare, Written)| (*a.0, a.1, literal_of(a.2)))
}

/// What one part asks, as a list of none or one.
pub(super) open spec fn seen_ask_one(text: Text, cols: meaning::Columns, part: Expr) -> Seq<
    (Expr, Compare, Literal),
> {
    match seen_asks(text, cols, part) {
        Some(asked) => seq![asked],
        None => Seq::empty(),
    }
}

/// What a part of an `AND` asks, `NOT NOT` dropped first, and what an `AND` within
/// it asks.
pub(super) open spec fn seen_gather_one(text: Text, cols: meaning::Columns, part: Expr) -> Seq<
    (Expr, Compare, Literal),
>
    decreases part, 2nat, 0nat,
{
    match part.says {
        Says::Not(once) => match once.says {
            Says::Not(twice) => seen_gather_one(text, cols, *twice),
            _ => seen_ask_one(text, cols, part),
        },
        Says::All(within) => seen_gather_upto(text, cols, part, within@.len()),
        _ => seen_ask_one(text, cols, part),
    }
}

/// What the first `n` parts of an `AND` ask.
pub(super) open spec fn seen_gather_upto(
    text: Text,
    cols: meaning::Columns,
    of: Expr,
    n: nat,
) -> Seq<(Expr, Compare, Literal)>
    decreases of, 1nat, n,
{
    match of.says {
        Says::All(within) => if n == 0 || n > within@.len() {
            Seq::empty()
        } else {
            seen_gather_upto(text, cols, of, (n - 1) as nat) + seen_gather_one(
                text,
                cols,
                within@[n - 1],
            )
        },
        _ => Seq::empty(),
    }
}

/// What the first `n` of some parts ask.
pub(super) open spec fn seen_gather_parts(
    text: Text,
    cols: meaning::Columns,
    parts: Seq<Expr>,
    n: nat,
) -> Seq<(Expr, Compare, Literal)>
    decreases n,
{
    if n == 0 || n > parts.len() {
        Seq::empty()
    } else {
        seen_gather_parts(text, cols, parts, (n - 1) as nat) + seen_gather_one(
            text,
            cols,
            parts[n - 1],
        )
    }
}

/// What `contradict` finds in the parts of an `AND`: one of what they ask is a value
/// that another rules out. Opaque: of every proof but `contradict`'s it is a fact
/// about the query.
#[verifier::opaque]
pub(super) open spec fn seen_contradiction(
    text: Text,
    cols: meaning::Columns,
    parts: Seq<Expr>,
) -> bool {
    let asked = seen_gather_parts(text, cols, parts, parts.len());
    exists|i: int|
        0 <= i < asked.len() && (#[trigger] asked[i]).1 is Eq && seen_ruled_out(
            text,
            asked[i],
            asked,
        )
}

/// What `tested` finds in a part of an `OR`: the casing it tests for equality and
/// the texts it tests it for. A function of the query's text and the part.
pub(super) open spec fn seen_tested(text: Text, part: Expr) -> Option<(Expr, Seq<Text>)> {
    match part.says {
        Says::Compare(op, left, right) => if !(op is Eq) {
            None
        } else if meaning::is_casing(*left) && meaning::text_literal(*right) is Some {
            Some((*left, seq![meaning::text_literal(*right)->0]))
        } else if meaning::is_casing(*right) && meaning::text_literal(*left) is Some {
            Some((*right, seq![meaning::text_literal(*left)->0]))
        } else {
            None
        },
        Says::In(of, negated, values) => if !negated && meaning::is_casing(*of) && forall|i: int|
            0 <= i < values@.len() ==> meaning::text_literal(#[trigger] values@[i]) is Some {
            Some((*of, values@.map_values(|x: Expr| meaning::text_literal(x)->0)))
        } else {
            None
        },
        Says::Like(like) => if !like.is_not && meaning::is_casing(*like.of)
            && super::like_proof::plain_like(like) {
            Some((*like.of, seq![meaning::pattern_texts(like)[0]]))
        } else {
            None
        },
        _ => None,
    }
}

/// Whether a part tests the casing `own` for a text other than `said`.
pub(super) open spec fn seen_shares_with(text: Text, own: Expr, said: Text, part: Expr) -> bool {
    match seen_tested(text, part) {
        Some((other, others)) => seen_same(text, own, other) && exists|k: int|
            0 <= k < others.len() && others[k] != said,
        None => false,
    }
}

/// What `shares` says of a part of an `OR` with these parts: it tests a casing for
/// one text, and another part tests the same casing for another.
#[verifier::opaque]
pub(super) open spec fn seen_shares(text: Text, part: Expr, parts: Seq<Expr>) -> bool {
    match seen_tested(text, part) {
        Some((own, texts)) => texts.len() == 1 && exists|i: int|
            0 <= i < parts.len() && #[trigger] seen_shares_with(text, own, texts[0], parts[i]),
        None => false,
    }
}

/// How one literal stands to another (`literal_order`): two texts, two numbers or
/// two booleans, a text beside a boolean being one. A function of the query's
/// text and the two literals.
pub(super) open spec fn seen_order(text: Text, left: Expr, right: Expr) -> Option<
    core::cmp::Ordering,
> {
    match (meaning::text_literal(left), meaning::text_literal(right)) {
        (Some(a), Some(b)) => Some(texts_order(a, b)),
        (Some(a), None) => match right.says {
            Says::Bool(b) => Some(truths_order(says_true(a), b)),
            _ => None,
        },
        (None, Some(b)) => match left.says {
            Says::Bool(a) => Some(truths_order(a, says_true(b))),
            _ => None,
        },
        (None, None) => match left.says {
            Says::Bool(a) => match right.says {
                Says::Bool(b) => Some(truths_order(a, b)),
                _ => None,
            },
            _ => match (seen_number(left), seen_number(right)) {
                (Some(a), Some(b)) => numbers_order(a, b),
                _ => None,
            },
        },
    }
}

/// What `constant` reads of an `IS NULL` of literals (`always_null` of its operand,
/// or the operand beside itself): a function of the text, the columns and the
/// condition.
pub(super) open spec fn seen_is_null_constant(
    text: Text,
    cols: meaning::Columns,
    of: Expr,
) -> Option<bool>
    decreases of, 0nat,
{
    match of.says {
        Says::IsNull(x, not) => if seen_null(text, cols, *x) {
            Some(!not)
        } else if seen_order(text, *x, *x) == Some(core::cmp::Ordering::Equal) {
            Some(not)
        } else {
            None
        },
        _ => None,
    }
}

/// Whether a pattern is a text of itself (`is_plain`).
pub(super) open spec fn seen_plain(pattern: Text, regex: bool) -> bool {
    super::like_proof::plain_text(pattern, regex)
}

/// Whether a comparison that stands in this order holds.
pub(super) open spec fn order_holds(op: Compare, order: core::cmp::Ordering) -> bool {
    match op {
        Compare::Eq => order == core::cmp::Ordering::Equal,
        Compare::Ne => order != core::cmp::Ordering::Equal,
        Compare::Lt => order == core::cmp::Ordering::Less,
        Compare::Le => order != core::cmp::Ordering::Greater,
        Compare::Gt => order == core::cmp::Ordering::Greater,
        Compare::Ge => order != core::cmp::Ordering::Less,
    }
}

/// What a comparison, an `IN`, an `IS NULL` or a `LIKE` of literals gives
/// (`constant`): `None` for anything else, for null, and for what is not read.
/// Opaque: of every proof but `constant`'s it is a fact about the query.
#[verifier::opaque]
pub(super) open spec fn seen_constant_of(text: Text, cols: meaning::Columns, of: Expr) -> Option<
    bool,
>
    decreases of, 1nat,
{
    match of.says {
        Says::Compare(op, left, right) => match seen_order(text, *left, *right) {
            Some(order) => Some(order_holds(op, order)),
            None => None,
        },
        Says::In(left, negated, values) => if exists|i: int|
            0 <= i < values@.len() && seen_order(text, *left, #[trigger] values@[i]) == Some(
                core::cmp::Ordering::Equal,
            ) {
            Some(!negated)
        } else if forall|i: int|
            0 <= i < values@.len() ==> seen_order(text, *left, #[trigger] values@[i]) is Some {
            Some(negated)
        } else {
            None
        },
        Says::IsNull(..) => seen_is_null_constant(text, cols, of),
        Says::Like(like) => match meaning::text_literal(*like.of) {
            Some(says) => if forall|i: int|
                0 <= i < like.patterns@.len() ==> meaning::text_literal(
                    #[trigger] like.patterns@[i],
                ) is Some && seen_plain(
                    meaning::text_literal(like.patterns@[i])->0,
                    like.is_regex,
                ) {
                Some(
                    (exists|i: int|
                        0 <= i < like.patterns@.len() && meaning::text_literal(
                            #[trigger] like.patterns@[i],
                        ) == Some(says)) != like.is_not,
                )
            } else {
                None
            },
            None => None,
        },
        _ => None,
    }
}

/// What `constant` reads of a condition of literals is `to`. Opaque: of every
/// proof but `constant_is`'s it is a fact about the query.
#[verifier::opaque]
pub(super) open spec fn seen_constant(
    text: Text,
    cols: meaning::Columns,
    of: Expr,
    to: bool,
) -> bool
    decreases of, 2nat,
{
    seen_constant_of(text, cols, of) == Some(to)
}

/// Whether the lowering sees of a condition that it is worked out to `to`
/// before a row is read (`settled`): of `true`, `false`, the connectives and
/// what `constant` reads.
pub(super) open spec fn seen_settled(text: Text, cols: meaning::Columns, of: Expr, to: bool) -> bool
    decreases of, 3nat,
{
    match of.says {
        Says::Bool(b) => b == to,
        Says::Not(x) => seen_settled(text, cols, *x, !to),
        Says::All(parts) => if to {
            forall|i: int|
                0 <= i < parts@.len() ==> seen_settled(text, cols, #[trigger] parts@[i], true)
        } else {
            seen_contradiction(text, cols, parts@) || exists|i: int|
                0 <= i < parts@.len() && seen_settled(text, cols, #[trigger] parts@[i], false)
        },
        Says::Any(parts) => if to {
            exists|i: int|
                0 <= i < parts@.len() && seen_settled(text, cols, #[trigger] parts@[i], true)
        } else {
            forall|i: int|
                0 <= i < parts@.len() ==> seen_settled(text, cols, #[trigger] parts@[i], false)
        },
        _ => seen_constant(text, cols, of, to),
    }
}

/// Whether the lowering sees of a condition that it is made `to` before a row
/// is read by constant folding and `BooleanSimplification.java` alone
/// (`simplified`): [`seen_settled`] but for what two parts of an `AND` say of one
/// operand.
pub(super) open spec fn seen_simplified(
    text: Text,
    cols: meaning::Columns,
    of: Expr,
    to: bool,
) -> bool
    decreases of,
{
    match of.says {
        Says::Bool(b) => b == to,
        Says::Not(x) => seen_simplified(text, cols, *x, !to),
        Says::All(parts) => if to {
            forall|i: int|
                0 <= i < parts@.len() ==> seen_simplified(text, cols, #[trigger] parts@[i], true)
        } else {
            exists|i: int|
                0 <= i < parts@.len() && seen_simplified(text, cols, #[trigger] parts@[i], false)
        },
        Says::Any(parts) => if to {
            exists|i: int|
                0 <= i < parts@.len() && seen_simplified(text, cols, #[trigger] parts@[i], true)
        } else {
            forall|i: int|
                0 <= i < parts@.len() ==> seen_simplified(text, cols, #[trigger] parts@[i], false)
        },
        _ => seen_constant(text, cols, of, to),
    }
}

/// Whether the lowering sees of a condition that it is null before a row is
/// read (`always_null`).
pub(super) open spec fn seen_null(text: Text, cols: meaning::Columns, of: Expr) -> bool
    decreases of, 3nat,
{
    match of.says {
        Says::Null => true,
        Says::Name(Some(_)) => meaning::type_of(cols, of) is Null,
        Says::Minus(x) => seen_null(text, cols, *x),
        Says::Cast(x, _) => seen_null(text, cols, *x),
        Says::Not(x) => seen_null(text, cols, *x),
        Says::In(x, _, _) => seen_null(text, cols, *x),
        Says::Like(like) => seen_null(text, cols, *like.of),
        Says::Compare(_, left, right) => seen_null(text, cols, *left) || seen_null(
            text,
            cols,
            *right,
        ),
        Says::Chain(first, rest) => seen_null(text, cols, *first) || exists|i: int|
            0 <= i < rest@.len() && seen_null(text, cols, (#[trigger] rest@[i]).1),
        Says::All(parts) => !(seen_contradiction(text, cols, parts@) || exists|i: int|
            0 <= i < parts@.len() && seen_settled(text, cols, #[trigger] parts@[i], false))
            && exists|i: int| 0 <= i < parts@.len() && seen_null(text, cols, #[trigger] parts@[i]),
        Says::Any(parts) => (exists|i: int|
            0 <= i < parts@.len() && seen_null(text, cols, #[trigger] parts@[i])) && forall|i: int|
            0 <= i < parts@.len() ==> seen_null(text, cols, #[trigger] parts@[i]) || seen_settled(
                text,
                cols,
                parts@[i],
                false,
            ),
        _ => false,
    }
}

// What `lone` sees ----------------------------------------------------------------------
/// Whether a condition is one that [`Lower::neutral`] says changes nothing of the
/// chain it is in: an `AND`'s part that is worked out to `true` before a row is
/// read, and an `OR`'s that is worked out to `false`, or null where the rows are
/// chosen.
pub(super) open spec fn seen_neutral(
    text: Text,
    cols: meaning::Columns,
    choosing: bool,
    and: bool,
    part: Expr,
) -> bool {
    if and {
        seen_simplified(text, cols, part, true)
    } else {
        seen_simplified(text, cols, part, false) || (choosing && seen_null(text, cols, part))
    }
}

/// Whether a condition is the kind that `x == true` and `x != false` are of.
pub(super) open spec fn is_a_condition(of: Expr) -> bool {
    of.says is Compare || of.says is In || of.says is Like || of.says is All || of.says is Any
        || of.says is Not || of.says is IsNull
}

/// Whether `x == true` and `x != false` are of the condition on the left.
pub(super) open spec fn with_true_left(of: Expr) -> bool {
    match of.says {
        Says::Compare(op, left, right) => (op is Eq || op is Ne) && match right.says {
            Says::Bool(with) => with == (op is Eq) && is_a_condition(*left),
            _ => false,
        },
        _ => false,
    }
}

/// The same of the condition on the right.
pub(super) open spec fn with_true_right(of: Expr) -> bool {
    match of.says {
        Says::Compare(op, left, right) => (op is Eq || op is Ne) && match left.says {
            Says::Bool(with) => with == (op is Eq) && is_a_condition(*right),
            _ => false,
        },
        _ => false,
    }
}

/// The `x` of `x == true` and `x != false`, where `x` is a condition.
pub(super) open spec fn seen_with_true(of: Expr) -> Option<Expr> {
    match of.says {
        Says::Compare(_, left, right) => if with_true_left(of) {
            Some(*left)
        } else if with_true_right(of) {
            Some(*right)
        } else {
            None
        },
        _ => None,
    }
}

/// Whether two parts of one query are one expression written twice: the same but
/// for where they are written (`same`). A function of the text and the parts.
pub(super) uninterp spec fn seen_same(text: Text, a: Expr, b: Expr) -> bool;

/// Whether `of`, or one of the parts that it joins as `and` says (`AND`s of `AND`s,
/// `OR`s of `OR`s), is the part `x` written again.
pub(super) open spec fn seen_holds(text: Text, of: Expr, x: Expr, and: bool) -> bool
    decreases of,
{
    seen_same(text, of, x) || match of.says {
        Says::All(parts) => and && exists|k: int|
            0 <= k < parts@.len() && seen_holds(text, #[trigger] parts@[k], x, and),
        Says::Any(parts) => !and && exists|k: int|
            0 <= k < parts@.len() && seen_holds(text, #[trigger] parts@[k], x, and),
        _ => false,
    }
}

/// Whether a part of an `AND` (`and`) or an `OR` goes away beside the part `read`:
/// it is neutral, it is that part written again, or it holds that part and is
/// absorbed (`x OR (x AND y)`, `x AND (x OR y)`).
pub(super) open spec fn seen_gone(
    text: Text,
    cols: meaning::Columns,
    choosing: bool,
    and: bool,
    read: Expr,
    part: Expr,
) -> bool {
    seen_neutral(text, cols, choosing, and, part) || seen_same(text, part, read)
        || match part.says {
        Says::All(parts) => !and && exists|k: int|
            0 <= k < parts@.len() && seen_holds(text, #[trigger] parts@[k], read, true),
        Says::Any(parts) => and && exists|k: int|
            0 <= k < parts@.len() && seen_holds(text, #[trigger] parts@[k], read, false),
        _ => false,
    }
}

/// Whether the part `i` of an `AND` or `OR` can be the one that is read: it is not
/// neutral and every other goes away beside it.
pub(super) open spec fn can_read(
    text: Text,
    cols: meaning::Columns,
    choosing: bool,
    and: bool,
    parts: Seq<Expr>,
    i: int,
) -> bool {
    0 <= i < parts.len() && !seen_neutral(text, cols, choosing, and, parts[i]) && forall|j: int|
        0 <= j < parts.len() && j != i ==> #[trigger] seen_gone(
            text,
            cols,
            choosing,
            and,
            parts[i],
            parts[j],
        )
}

/// Whether the part `i` is the first that can be read.
pub(super) open spec fn read_at(
    text: Text,
    cols: meaning::Columns,
    choosing: bool,
    and: bool,
    parts: Seq<Expr>,
    i: int,
) -> bool {
    can_read(text, cols, choosing, and, parts, i) && forall|k: int|
        0 <= k < i ==> !#[trigger] can_read(text, cols, choosing, and, parts, k)
}

/// The one part of a condition that `within` reads.
pub(super) open spec fn seen_within(
    text: Text,
    cols: meaning::Columns,
    choosing: bool,
    of: Expr,
) -> Option<Expr> {
    match of.says {
        Says::All(parts) => if exists|i: int| read_at(text, cols, choosing, true, parts@, i) {
            Some(parts@[choose|i: int| read_at(text, cols, choosing, true, parts@, i)])
        } else {
            None
        },
        Says::Any(parts) => if exists|i: int| read_at(text, cols, choosing, false, parts@, i) {
            Some(parts@[choose|i: int| read_at(text, cols, choosing, false, parts@, i)])
        } else {
            None
        },
        Says::Not(part) => Some(*part),
        Says::Compare(..) => seen_with_true(of),
        _ => None,
    }
}

/// What `lone` reaches from a condition, reading the one part again and again
/// ([`seen_within`]).
pub(super) open spec fn seen_read(
    text: Text,
    cols: meaning::Columns,
    choosing: bool,
    of: Expr,
) -> Expr
    decreases of,
{
    match of.says {
        Says::All(parts) => if exists|i: int| read_at(text, cols, choosing, true, parts@, i) {
            seen_read(
                text,
                cols,
                choosing,
                parts@[choose|i: int| read_at(text, cols, choosing, true, parts@, i)],
            )
        } else {
            of
        },
        Says::Any(parts) => if exists|i: int| read_at(text, cols, choosing, false, parts@, i) {
            seen_read(
                text,
                cols,
                choosing,
                parts@[choose|i: int| read_at(text, cols, choosing, false, parts@, i)],
            )
        } else {
            of
        },
        Says::Not(part) => seen_read(text, cols, choosing, *part),
        Says::Compare(_, left, right) => if with_true_left(of) {
            seen_read(text, cols, choosing, *left)
        } else if with_true_right(of) {
            seen_read(text, cols, choosing, *right)
        } else {
            of
        },
        _ => of,
    }
}

/// What `lone` finds in what a `NOT` stands over: a comparison for equality, an
/// `IN` of one value or a `LIKE` of a casing, once what the engine drops of what
/// stands around it is taken away. A `NOT` is read where it stands. Opaque: of
/// every proof but `lone`'s it is a fact about the query, and its parts would
/// grow what [`covered`] unfolds to.
#[verifier::opaque]
pub(super) open spec fn seen_lone(
    text: Text,
    cols: meaning::Columns,
    choosing: bool,
    of: Expr,
) -> bool {
    !(of.says is Not) && match seen_within(text, cols, choosing, of) {
        Some(first) => match seen_read(text, cols, choosing, first).says {
            Says::Compare(op, left, right) => (op is Eq || op is Ne) && (meaning::is_casing(*left)
                || meaning::is_casing(*right)),
            Says::In(x, _, values) => values@.len() == 1 && meaning::is_casing(*x),
            Says::Like(like) => meaning::is_casing(*like.of),
            _ => false,
        },
        None => false,
    }
}

/// The parts of an `AND` or `OR`.
pub(super) open spec fn parts_of(of: Expr) -> Seq<Expr> {
    match of.says {
        Says::All(parts) => parts@,
        Says::Any(parts) => parts@,
        _ => Seq::empty(),
    }
}

/// What `contradict` and `shares` find is what `meaning` does. `contradict`
/// compares numbers and texts itself, and nothing of `!=`: the engine sees no
/// contradiction in `c == 1 AND c != 1` either (case "NOT of an AND of == and !=
/// of one column, which the engine does not see to contradict") and sees one in
/// `c == 1 AND c == 2` (case "NOT of an AND of two values of one column, which the
/// engine sees to contradict"); two writings of one address are no contradiction
/// where the column's type is not known (case "two writings of one address may be
/// one value …"). Where `shares` has a part computed, the comparisons in its
/// operands read as they do elsewhere. Both are the definitions `seen_contradiction`
/// and `seen_shares` (of the leaves `seen_asks`, `seen_ruled_out`, `seen_tested`
/// and `seen_same`, which this clause holds to the meaning): cases "one text said
/// twice in an OR is one ==", "a LIKE of one text is part of the IN of an OR" and
/// "an IN of one text is part of the IN of an OR".
pub(super) open spec fn agrees_joined(q: Asked, of: Expr) -> bool {
    &&& of.says matches Says::All(parts) ==> seen_contradiction(q.text, q.cols, parts@)
        == meaning::contradicted(q, meaning::facts(q, of))
    &&& of.says matches Says::Any(parts) ==> forall|i: int|
        0 <= i < parts@.len() ==> {
            &&& seen_shares(q.text, #[trigger] parts@[i], parts@) == meaning::one_of_several(
                parts@,
                i,
            )
            &&& meaning::one_of_several(parts@, i) ==> forall|choosing: bool| #[trigger]
                steady_under(q, Stands { choosing, several: false, under_not: false }, parts@[i])
                    ==> steady_under(
                    q,
                    Stands { choosing, several: true, under_not: false },
                    parts@[i],
                )
        }
}

/// Whether the lowering takes a part of an `AND` or `OR` for one that the engine drops before
/// a row is read: the constant that gives the others back, and of an `OR` in a `WHERE` a null.
pub(super) open spec fn seen_dropped(
    text: Text,
    cols: meaning::Columns,
    choosing: bool,
    and: bool,
    part: Expr,
) -> bool {
    seen_settled(text, cols, part, and) || (!and && choosing && seen_null(text, cols, part))
}

/// Beside a side that holds a list: the constants that the lowering sees among the sides are
/// those that `meaning` has ([`meaning::listed_truth`], and [`meaning::filtered`] in a
/// `WHERE`). It sees no call that reads no row, as in `b OR TO_BOOLEAN("false") OR n == 1`.
/// No side is a list of one value, which would be that value to `as_truth` and a list to the
/// module. And beside a side that may be a list, such a constant says what it is.
#[verifier::opaque]
pub(super) open spec fn agrees_listed(q: Asked, choosing: bool, of: Expr) -> bool {
    let parts = parts_of(of);
    let and = of.says is All;
    &&& (of.says is All || of.says is Any) && meaning::lists_side(q, of) ==> {
        &&& !meaning::row_free(of)
        &&& forall|i: int|
            (#[trigger] meaning::value_at(q, of, i)) is List ==> meaning::as_truth(
                meaning::value_at(q, of, i),
            ) is Unknown
        &&& forall|i: int|
            0 <= i < parts.len() ==> {
                &&& seen_dropped(q.text, q.cols, choosing, and, #[trigger] parts[i])
                    == if choosing {
                    meaning::dropped_sides(q, of, parts.len())[i]
                } else {
                    meaning::constant_sides(q, of, parts.len())[i]
                }
                &&& seen_settled(q.text, q.cols, parts[i], !and) == if choosing {
                    meaning::decided(q, parts[i], !and)
                } else {
                    meaning::simplified(q, parts[i], !and)
                }
            }
    }
    &&& (exists|i: int|
        0 <= i < parts.len() && !super::expr_proof::is_condition(#[trigger] parts[i])) ==> forall|
        i: int,
        to: bool,
    |
        0 <= i < parts.len() && #[trigger] seen_settled(q.text, q.cols, parts[i], to) ==> if and {
            meaning::holds(q, parts[i]) == meaning::said(to) && meaning::filtered(q, parts[i])
                == meaning::said(to)
        } else {
            meaning::any_part(q, of, i) == meaning::said(to) && (!meaning::null_for_all(q, parts[i])
                ==> meaning::filtered_any_part(q, of, i) == meaning::said(to))
        }
}

/// Where rows are chosen: the lowering sees less than `meaning` of what is null
/// or settled before a row is read, nothing of a call or a cast that reads no
/// row. `WHERE NOT (TO_BOOLEAN(null) AND c == 1)` and
/// `WHERE NOT (TO_BOOLEAN("false") OR null)` differ: Elasticsearch 9.5.6 gives no
/// row for either (the module gives rows 3, 5 and 6 of the first, and every row of
/// the second; no case holds them, a case that fails cannot be kept; the same
/// shapes as `EVAL` values are right, case "NOT of an AND with a null boolean, an
/// OR with null and of == beside !=, as values"). Where the part is a column that
/// is nothing but null, a literal null or a comparison with null, the two agree
/// (cases "a column that is nothing but null makes an AND null", "a comparison
/// with null makes an AND null", "a null part of an OR is dropped under NOT").
/// Neither is a part both null and settled.
pub(super) open spec fn agrees_choosing(q: Asked, of: Expr) -> bool {
    let parts = parts_of(of);
    &&& forall|i: int|
        0 <= i < parts.len() ==> meaning::null_for_all(q, #[trigger] parts[i]) == seen_null(
            q.text,
            q.cols,
            parts[i],
        )
    &&& forall|i: int|
        0 <= i < parts.len() && meaning::null_for_all(q, #[trigger] parts[i]) ==> !meaning::decided(
            q,
            parts[i],
            true,
        ) && !meaning::decided(q, parts[i], false)
    &&& (exists|j: int| 0 <= j < parts.len() && meaning::null_for_all(q, #[trigger] parts[j]))
        ==> forall|i: int|
        0 <= i < parts.len() ==> meaning::decided(q, #[trigger] parts[i], false) == seen_settled(
            q.text,
            q.cols,
            parts[i],
            false,
        )
}

// What the engine works out before it reads a row ----------------------------------------
/// Whether an expression reads no column of this name.
pub(super) open spec fn reads_no(of: Expr, name: Text) -> bool {
    everywhere(of, |e: Expr| meaning::column_name(e) != Some(name))
}

/// Whether two expressions read a column both.
pub(super) open spec fn meet_in_a_column(a: Expr, b: Expr) -> bool {
    exists|name: Text| !#[trigger] reads_no(a, name) && !reads_no(b, name)
}

/// Whether an expression is a `LIKE` or `RLIKE` with a pattern that one text alone
/// matches, or that is no text: the engine makes `==` of it.
pub(super) open spec fn spells_one(of: Expr) -> bool {
    of.says matches Says::Like(like) && !(meaning::patterns_read(like) && forall|i: int|
        0 <= i < like.patterns@.len() ==> meaning::only_text(
            #[trigger] meaning::pattern_texts(like)[i],
            like.is_regex,
        ) is None)
}

/// Whether a part of an `AND` is a test of one column that the engine reads as it stands:
/// a comparison with a constant, `NOT` of `==`, an `IN` of constants or its `NOT`, `IS NOT NULL`, a pattern of more than one
/// text ([`spells_one`]) or of one plain text, or its `NOT`, or an `AND` of such.
pub(super) open spec fn plain_test(of: Expr) -> bool
    decreases of,
{
    match of.says {
        Says::Compare(_, left, right) => {
            ||| meaning::column_name(*left) is Some && meaning::row_free(*right)
            ||| meaning::column_name(*right) is Some && meaning::row_free(*left)
        },
        Says::IsNull(x, not) => not && meaning::column_name(*x) is Some,
        Says::Like(like) => meaning::column_name(*like.of) is Some && (!spells_one(of)
            || super::like_proof::plain_like(like)),
        Says::Not(x) => match x.says {
            Says::Not(y) => plain_test(*y),
            Says::Compare(op, _, _) => op is Eq && plain_test(*x),
            Says::Like(_) => plain_test(*x),
            Says::In(_, negated, _) => !negated && plain_test(*x),
            _ => false,
        },
        Says::In(x, _, values) => meaning::column_name(*x) is Some && forall|i: int|
            0 <= i < values@.len() ==> meaning::row_free(#[trigger] values@[i]),
        Says::All(parts) => forall|i: int|
            0 <= i < parts@.len() ==> plain_test(#[trigger] parts@[i]),
        _ => false,
    }
}

/// Whether a value that is null on every row is in the list of an `IN`.
pub(super) open spec fn lists_null(q: Asked, of: Expr) -> bool {
    of.says matches Says::In(_, _, values) && exists|i: int|
        0 <= i < values@.len() && meaning::null_for_all(q, #[trigger] values@[i])
}

/// Whether nothing in an expression is an equality, a pattern that is one
/// ([`spells_one`]) or asks for null.
pub(super) open spec fn no_equality(of: Expr) -> bool {
    everywhere(
        of,
        |e: Expr|
            !(spells_one(e) || e.says is In || e.says is InTuples || e.says is InQuery
                || e.says is IsNull || (e.says matches Says::Compare(op, _, _) && (op is Eq
                || op is Ne))),
    )
}

/// Whether two texts that differ are one value of some type.
pub(super) open spec fn one_value(a: Text, b: Text) -> bool {
    let word = |s: Text| fold(Case::Ascii, s) == "true"@ || fold(Case::Ascii, s) == "false"@;
    ||| meaning::dated(a) is Some && meaning::dated(b) is Some
    ||| meaning::addressed(a) is Some && meaning::addressed(b) is Some
    ||| word(a) && word(b)
}

/// Whether what the engine finds in the parts of an `AND` before it reads a row is what
/// `meaning` finds ([`meaning::facts`]). It rewrites more than `meaning` says: `NOT (n !=
/// 1) AND n == 2`, `n + 1 == 2 AND n == 2` and `n == 1 AND (n == 2 OR n == 2)` are
/// contradictions to it. So the parts that read one column are plain tests of it
/// ([`plain_test`]), or have no equality ([`no_equality`]). And of a column whose type
/// only the mapping says, no two texts are asked for that may be one value or two dates:
/// `k == "::1" AND k == "0::1"` is a contradiction of a `keyword` and none of an `ip`.
///
/// It also takes what the parts of an `OR` share out of them before it looks: it finds no
/// contradiction in `(m == 1 AND m == 2) OR (m == 1 AND n == 1)`. So no part of an `OR` that
/// reads a column with another part holds an `AND` that is a contradiction.
pub(super) open spec fn found_as_meant(q: Asked, of: Expr) -> bool {
    &&& of.says matches Says::Any(parts) ==> forall|i: int, j: int|
        0 <= i < parts@.len() && 0 <= j < parts@.len() && i != j && #[trigger] meet_in_a_column(
            parts@[i],
            parts@[j],
        ) ==> everywhere(
            parts@[i],
            |e: Expr| e.says is All ==> !meaning::contradicted(q, meaning::facts(q, e)),
        )
    &&& of.says matches Says::All(parts) ==> {
        &&& forall|i: int, j: int|
            0 <= i < j < parts@.len() && #[trigger] meet_in_a_column(parts@[i], parts@[j]) ==> {
                ||| plain_test(parts@[i]) && plain_test(parts@[j])
                ||| no_equality(parts@[i]) && no_equality(parts@[j])
            }
        &&& ({
            let said = meaning::facts(q, of);
            forall|i: int, j: int|
                0 <= i < said.len() && 0 <= j < said.len() && (#[trigger] said[i]).op is Eq
                    && said[i].name == (#[trigger] said[j]).name && said[i].name.0.len() == 0
                    && meaning::column_type(q.cols, said[i].name.1) is Unknown ==> match (
                    said[i].constant,
                    said[j].constant,
                ) {
                    (Value::Str(a), Value::Str(b)) => a == b || !one_value(a, b),
                    _ => true,
                }
        })
    }
}

/// Whether a part of an `AND` comes down to `x IS NULL`, as far as the engine may see.
pub(super) open spec fn asks_null(q: Asked, of: Expr) -> bool
    decreases of,
{
    match of.says {
        Says::IsNull(_, not) => !not,
        Says::Not(x) => match x.says {
            Says::Not(y) => asks_null(q, *y),
            Says::IsNull(_, not) => not,
            _ => false,
        },
        Says::Compare(_, left, right) => asks_null(q, *left) || asks_null(q, *right),
        Says::All(parts) => exists|i: int|
            0 <= i < parts@.len() && asks_null(q, #[trigger] parts@[i]),
        Says::Any(parts) => exists|i: int|
            0 <= i < parts@.len() && asks_null(q, #[trigger] parts@[i]) && forall|j: int|
                0 <= j < parts@.len() && j != i ==> meaning::null_for_all(q, #[trigger] parts@[j])
                    || meaning::simplified(q, parts@[j], false) || meaning::decided(
                    q,
                    parts@[j],
                    false,
                ) || asks_null(q, parts@[j]),
        _ => false,
    }
}

/// Whether an expression has an `OR` among the parts of its `AND`s.
pub(super) open spec fn holds_or(of: Expr) -> bool
    decreases of,
{
    match of.says {
        Says::Any(_) => true,
        Says::All(parts) => exists|i: int| 0 <= i < parts@.len() && holds_or(#[trigger] parts@[i]),
        Says::Not(x) => match x.says {
            Says::Not(y) => holds_or(*y),
            _ => false,
        },
        _ => false,
    }
}

/// Whether nothing in an expression asks for null.
pub(super) open spec fn asks_no_null(of: Expr) -> bool {
    everywhere(
        of,
        |e: Expr|
            !(e.says matches Says::IsNull(_, false)) && !(e.says matches Says::Not(x)
                && x.says is IsNull),
    )
}

/// What the engine works out before it reads a row, beyond what `meaning` says
/// ([#5738](https://github.com/opentidehq/opentide/issues/5738), measured on
/// Elasticsearch 9.5.6). It tells false from null for a row without the column, which
/// shows of an `AND` that is a value or stands in anything but `AND` and `OR`: a `WHERE`
/// drops the row either way. There [`found_as_meant`] holds.
///
/// Where rows are chosen, the engine also reads null for `x` in every part beside `x IS
/// NULL`, and drops what is null from an `OR`: `n IS NULL AND NOT (n == 1 OR m == 1)`
/// keeps a row without `n`, and `NOT (n IS NULL AND n == 1)` none. So no other part reads
/// a column that such a part ([`asks_null`]) does. And as the engine makes `A OR (B AND
/// C)` of `(A OR B) AND (A OR C)`, which may leave `x IS NULL` by itself, two `OR`s that
/// read one column do not ask for null.
///
/// This is of one condition. The engine joins two `WHERE`s in a row, and reads a column
/// that an `EVAL` copies as the one it copies, before it looks: a contradiction across
/// those is not said here or by the theorem of a stage.
#[verifier::opaque]
pub(super) open spec fn agrees_before_rows(q: Asked, choosing: bool, of: Expr) -> bool {
    &&& if choosing {
        of.says is All || of.says is Any || everywhere(of, |e: Expr| found_as_meant(q, e))
    } else {
        found_as_meant(q, of)
    }
    &&& choosing ==> (of.says matches Says::All(parts) ==> forall|i: int, j: int|
        0 <= i < parts@.len() && 0 <= j < parts@.len() && i != j && #[trigger] meet_in_a_column(
            parts@[i],
            parts@[j],
        ) ==> {
            &&& !asks_null(q, parts@[i])
            &&& holds_or(parts@[i]) && holds_or(parts@[j]) ==> asks_no_null(parts@[i])
        })
}

/// Whether the lowering gives this expression what `meaning` does, where it
/// stands among the conditions that choose rows or not.
pub(super) open spec fn covered(q: Asked, choosing: bool, of: Expr) -> bool {
    &&& typed(q.cols, of)
    &&& everywhere(
        of,
        |e: Expr|
            {
                &&& agrees_chain(q, e)
                &&& agrees_minus(q, e)
                &&& agrees_interval(e)
                &&& agrees_opaque(e)
                &&& agrees_range(q, e)
                &&& agrees_number(e)
                &&& agrees_call(q, e)
                &&& super::case_proof::agrees_case_values(q, e)
                &&& agrees_any(e)
                &&& super::like_proof::agrees_like(q, e)
                &&& agrees_joined(q, e)
                &&& agrees_functions(q, e)
                &&& agrees_left(q, choosing, e)
                &&& agrees_casing(q, e)
                &&& agrees_calls(e)
                &&& agrees_rows(q, e)
                &&& super::networks::agrees_networks(q, e)
                &&& agrees_rounding(q, e)
                &&& agrees_coded(q, e)
                &&& super::matched_proof::agrees_matches(q, e)
                &&& agrees_among(q, e)
                &&& super::queried_proof::agrees_queried(q, e)
                &&& agrees_compared(q, e)
                &&& choosing ==> agrees_choosing(q, e)
                &&& agrees_before_rows(q, choosing, e)
                &&& agrees_listed(q, choosing, e)
            },
    )
}

/// `TO_LOWER(x) == y` and `!=`: what the lowering takes of it, on either side.
pub(super) open spec fn agrees_casing(q: Asked, e: Expr) -> bool {
    e.says matches Says::Compare(op, left, right) ==> (op is Eq || op is Ne) ==> {
        &&& agrees_compared_casing(q, e, *left, *right)
        &&& agrees_compared_casing(q, e, *right, *left)
    }
}

/// The same of one side that is a casing, `other` being no casing or one that
/// names no column.
///
/// - Where `other` is a text, what [`agrees_cased`] says of it.
/// - Where `other` names no column and is no text, the lowering asks the engine
///   the comparison as the query writes it, and the engine answers as `meaning`
///   does, also under a `NOT` (`WHERE TO_LOWER(s) == CONCAT("", "k")`). The box
///   takes the row, so the comparison has to name a column: it does not in
///   `WHERE TO_LOWER("A") == CONCAT("a", "")`. Under a `NOT` the engine reads the
///   `NOT` first, and the lowering asks it of `NOT` and the comparison
///   (`NOT TO_LOWER(s) == CONCAT("", "K")` keeps the rows with a value of `s`).
pub(super) open spec fn agrees_compared_casing(
    q: Asked,
    e: Expr,
    casing: Expr,
    other: Expr,
) -> bool {
    meaning::is_casing(casing) && (!meaning::is_casing(other) || !other.has_name)
        ==> match meaning::text_literal(other) {
        Some(s) => agrees_cased(q, casing, meaning::uncased(q, casing), s, casing_of(casing, true)),
        None => !(other.says is Null) && !other.has_name ==> {
            &&& takes_row(e)
            &&& meaning::as_truth(meaning::opaque(q, e)) == meaning::holds(q, e)
            &&& meaning::as_truth(negated_asked(q, e)) == meaning::negation_truth(q, e)
        },
    }
}

// What is not proved yet --------------------------------------------------------------
/// Whether a part of a query is of a kind whose translation is not proved. The
/// contracts of [`Lower::value`] and [`Lower::condition`] say nothing of an
/// expression that has such a part ([`proved`]).
///
/// - A call of a function whose row is not a box (`call_pending`): `filled`, `coded` and the
///   aggregates are not proved.
/// - `LIKE` and `RLIKE` as `like_proof::like_waits` says: of a casing with one plain text,
///   which is `==` of it, and of patterns that the engine is asked about.
/// - A comparison with `TO_LOWER` or `TO_UPPER` on a side, which the engine may make another
///   test of, but for `==` and `!=` of a casing of a column and a text ([`column_test`]). As any
///   other value the two are proved.
/// - An `IN` of values does not wait, nor does one of a query, nor
///   one of a casing and texts that are not all one (`TO_LOWER(s) IN ("a", "b")`,
///   [`cased_texts`]): the engine computes the casing. Any other of a casing does, though
///   `one_of` proves it by itself (`casing_reads_proved`, `in_box`). An `IN` of tuples is proved, and Elasticsearch 9.5.6
///   refuses it.
/// - A list that holds more than numbers, truth values and texts that the query
///   writes out: Elasticsearch's grammar takes no other, and `array` does not
///   prove one.
/// - A cast to a type whose function is a box or code (`x::date_nanos`, `"1 day"::date_period`):
///   the others are proved as the calls of their functions are. One of `*` or of a map, which
///   Elasticsearch refuses, waits too. One to a name that is no type
///   is left out already ([`agrees_cast`]).
/// - A chain of operators with an `unsigned_long` operand
///   ([`super::arithmetic_proof::waits_chain`]).
pub(super) open spec fn waits(of: Expr) -> bool {
    match of.says {
        Says::Call(c) => call_pending(c),
        Says::Compare(_, left, right) => (meaning::is_casing(*left) || meaning::is_casing(*right))
            && !column_test(of),
        Says::In(x, _, values) => !cased_texts(of) && (meaning::is_casing(*x) || exists|i: int|
            0 <= i < values@.len() && meaning::is_casing(#[trigger] values@[i])),
        Says::Like(l) => super::like_proof::like_waits(l),
        Says::List(items) => !plain_list(items@),
        Says::Cast(x, to) => !cast_converts(to@) || written_only(*x),
        Says::Chain(..) => super::arithmetic_proof::waits_chain(of),
        _ => false,
    }
}

/// Whether a condition is `==` or `!=` of a casing of a column and a text that the query
/// writes: `TO_LOWER(s) == "a"`. It is the one condition that does not wait and that
/// [`meaning::one_test`] reads as a test: under a `NOT` the engine writes the `NOT` with it, and
/// in an `OR` beside another test of the column it computes the casing.
pub(super) open spec fn column_test(of: Expr) -> bool {
    of.says matches Says::Compare(op, left, right) && (op is Eq || op is Ne) && ((
    meaning::cased_column(*left) is Some && meaning::text_literal(*right) is Some) || (
    meaning::cased_column(*right) is Some && meaning::text_literal(*left) is Some))
}

/// Whether an expression is an `IN` or a `NOT IN` of a casing and texts that the query writes, of
/// which two differ: `TO_LOWER(s) IN ("a", "b")`. The engine makes no `==` of it, so it computes
/// the casing and compares it with each, wherever the `IN` stands.
pub(super) open spec fn cased_texts(of: Expr) -> bool {
    of.says matches Says::In(x, _, values) && meaning::is_casing(*x) && values@.len() > 1 && (
    forall|i: int| 0 <= i < values@.len() ==> meaning::text_literal(#[trigger] values@[i]) is Some)
        && exists|i: int|
        0 <= i < values@.len() && meaning::text_literal(#[trigger] values@[i])
            != meaning::text_literal(values@[0])
}

/// Whether no part of an expression is such a test.
pub(super) open spec fn untested(of: Expr) -> bool {
    everywhere(of, |e: Expr| !column_test(e))
}

/// Whether no part of an expression [`waits`].
pub(super) open spec fn proved(of: Expr) -> bool {
    everywhere(of, |e: Expr| !waits(e))
}

/// The same of each of some expressions.
pub(super) open spec fn all_proved(of: Seq<Expr>) -> bool {
    forall|i: int| 0 <= i < of.len() ==> proved(#[trigger] of[i])
}

/// The functions that [`Lower::coded`] hands to a function that is not proved.
pub(super) open spec fn unproved_code(name: Text) -> bool {
    name == "field_extract"@
}

/// What the term of a constant says as a condition.
pub(super) open spec fn constant_truth(of: formal::Json) -> Truth {
    if of == formal::Json::Bool(true) {
        Truth::True
    } else if of == formal::Json::Bool(false) {
        Truth::False
    } else {
        Truth::Unknown
    }
}

/// Whether a term that is a constant says of a condition what this value does.
pub(super) open spec fn const_agrees(of: formal::Json, v: Value) -> bool {
    get(of, "const"@) matches Some(c) ==> constant_truth(c) == meaning::as_truth(v)
}

/// Whether the predicate that a term is, where it is one, comes to what the value of the
/// expression says as a condition.
pub(super) open spec fn unwraps(l: Lower<'_>, r: Val, of: Expr, stands: Stands) -> bool {
    forall|p: Predicate, q: Asked, w: World, at: Scope|
        #![trigger stays_truth(w, p, at, meaning::as_truth(meaning::value(q, of)))]
        get(r.term.formal(), "bool"@) == Some(p.formal()) && fits(l, q, w, at) && covered(
            q,
            stands.choosing,
            of,
        ) && steady(q, stands, of) ==> stays_truth(
            w,
            p,
            at,
            meaning::as_truth(meaning::value(q, of)),
        )
}

/// What [`Lower::condition`] takes of the value of an expression that is no
/// condition itself, where it reads the term and does not wrap it: a term that is a
/// predicate as a value, and a constant, say what the value does.
#[verifier::opaque]
pub(super) open spec fn bare(l: Lower<'_>, r: Val, of: Expr, stands: Stands) -> bool {
    !super::expr_proof::is_condition(of) ==> {
        &&& unwraps(l, r, of, stands)
        &&& forall|q: Asked, w: World, at: Scope|
            #![trigger stays_worth(w, r.term, at, meaning::value(q, of))]
            fits(l, q, w, at) && covered(q, stands.choosing, of) && steady(q, stands, of)
                ==> const_agrees(r.term.formal(), meaning::value(q, of))
    }
}

// Where a part stands ---------------------------------------------------------------
/// Whether a value reads the same where it stands. A condition inside a value
/// is read as one that stands there, and `meaning` gives a value what its parts
/// hold.
pub(super) open spec fn steady(q: Asked, stands: Stands, of: Expr) -> bool {
    everywhere(
        of,
        |e: Expr|
            {
                // Elasticsearch takes the `IN` of a query in no value.
                &&& !(e.says is InQuery)
                &&& stands.choosing ==> meaning::filtered(q, e) == meaning::holds(q, e)
                &&& stands.several && e.says is Compare ==> meaning::computed_equals(q, e)
                    == meaning::holds(q, e)
                &&& stands.several && (e.says is In || e.says is Like) && meaning::cased_test(
                    e,
                ) is Some ==> meaning::computed_equals(q, e) == meaning::holds(q, e)
                &&& stands.several && e.says is Like ==> meaning::cased_test(e) is Some
                &&& stands.several ==> !cased_texts(e)
            },
    )
}

/// The same for the values under a condition.
pub(super) open spec fn steady_under(q: Asked, stands: Stands, of: Expr) -> bool
    decreases of,
{
    match of.says {
        Says::All(parts) => forall|i: int|
            0 <= i < parts@.len() ==> steady_under(q, stands, #[trigger] parts@[i]),
        Says::Any(parts) => forall|i: int|
            0 <= i < parts@.len() ==> steady_under(q, stands, #[trigger] parts@[i]),
        Says::Not(x) => steady_under(q, stands, *x),
        Says::Compare(op, left, right) => steady(q, stands, *left) && steady(q, stands, *right) && (
        stands.several ==> reads_alike(q, of, op, *left, *right)),
        Says::In(x, _, values) => steady(q, stands, *x) && (forall|i: int|
            0 <= i < values@.len() ==> steady(q, stands, #[trigger] values@[i])) && (stands.several
            ==> !cased_texts(of)),
        Says::InQuery(x, _, _) => steady(q, stands, *x),
        Says::InTuples(operands, _) => forall|i: int|
            0 <= i < operands@.len() ==> steady(q, stands, #[trigger] operands@[i]),
        Says::IsNull(x, _) => steady(q, stands, *x),
        Says::Like(like) => steady(q, stands, *like.of) && (forall|i: int|
            0 <= i < like.patterns@.len() ==> steady(q, stands, #[trigger] like.patterns@[i])) && (
        stands.several ==> meaning::cased_test(of) is Some),
        Says::Match(field, asked) => steady(q, stands, *field) && steady(q, stands, *asked),
        _ => steady(q, stands, of),
    }
}

/// Whether the run has the column of each query that a condition looks in
/// ([`super::queried_proof::reads_found`]). Elasticsearch takes one under `AND`, `OR` and `NOT`
/// alone, which [`steady_under`] says.
pub(super) open spec fn finds_in(w: World, of: Expr) -> bool
    decreases of,
{
    match of.says {
        Says::All(parts) => forall|i: int|
            0 <= i < parts@.len() ==> finds_in(w, #[trigger] parts@[i]),
        Says::Any(parts) => forall|i: int|
            0 <= i < parts@.len() ==> finds_in(w, #[trigger] parts@[i]),
        Says::Not(x) => finds_in(w, *x),
        Says::InQuery(_, _, sub) => super::queried_proof::reads_found(w, *sub),
        _ => true,
    }
}

/// Whether a condition looks in no query, as Elasticsearch asks wherever it is not that of a
/// `WHERE`.
pub(super) open spec fn no_query(of: Expr) -> bool {
    everywhere(of, |e: Expr| !(e.says is InQuery))
}

/// What the predicate of a condition says, by where it stands: the truth of a
/// `WHERE`, of one comparison of several, or of the condition itself. One right
/// under a `NOT` gives what the `not` of it gives back, which `AND`, `OR` and
/// `NOT` do not heed.
pub(super) open spec fn said_of(q: Asked, of: Expr, stands: Stands) -> Truth {
    if stands.under_not && !(of.says is All || of.says is Any || of.says is Not) {
        not(meaning::negation_truth(q, of))
    } else if stands.several && (of.says is Compare || of.says is In || of.says is Like)
        && meaning::cased_test(of) is Some {
        meaning::computed_equals(q, of)
    } else if stands.choosing {
        meaning::filtered(q, of)
    } else {
        meaning::holds(q, of)
    }
}

// What a lowering gives -------------------------------------------------------------
/// The constant a term is.
pub(super) open spec fn const_of(of: Term) -> Option<formal::Json> {
    get(of.formal(), "const"@)
}

/// The text the query writes that a value is.
pub(super) open spec fn text_of(of: Val) -> Option<Text> {
    match const_of(of.term) {
        Some(formal::Json::Str(s)) => if of.ty is Text {
            Some(s)
        } else {
            None
        },
        _ => None,
    }
}

/// The whole number the query writes that a value is.
pub(super) open spec fn int_of(of: Val) -> Option<int> {
    match const_of(of.term) {
        Some(formal::Json::Int(n)) => Some(n),
        _ => None,
    }
}

/// The name of the column that a term reads and is nothing but.
pub(super) open spec fn column_in(of: Term) -> Option<Text> {
    match get(of.formal(), "field"@) {
        Some(formal::Json::Str(name)) => Some(name),
        _ => None,
    }
}

/// The whole number that an expression writes, `-` before it or not.
pub(super) open spec fn whole_literal(of: Expr) -> Option<int> {
    match of.says {
        Says::Number(s) => match meaning::written_number(s@, false) {
            Value::Int(n) => Some(n),
            _ => None,
        },
        Says::Minus(x) => match x.says {
            Says::Number(s) => match meaning::written_number(s@, true) {
                Value::Int(n) => Some(n),
                _ => None,
            },
            _ => None,
        },
        _ => None,
    }
}

/// The type of the column of a name.
pub(super) open spec fn named_type(cols: meaning::Columns, name: Text) -> Ty {
    if cols.known.contains_key(name) {
        cols.known[name].ty
    } else if name == "@timestamp"@ && cols.clock {
        Ty::Time
    } else if cols.ecs {
        meaning::ecs_type(name)
    } else {
        Ty::Unknown
    }
}

/// A name that no column of a list has is not known.
pub(super) proof fn lemma_absent(list: Seq<(String, expr::Column)>, name: Text)
    requires
        forall|j: int| 0 <= j < list.len() ==> (#[trigger] list[j]).0@ != name,
    ensures
        !known_of(list).contains_key(name),
    decreases list.len(),
{
    if list.len() > 0 {
        let rest = list.drop_first();
        assert forall|j: int| 0 <= j < rest.len() implies (#[trigger] rest[j]).0@ != name by {
            assert(rest[j] == list[j + 1]);
        }
        lemma_absent(rest, name);
        assert(list[0].0@ != name);
    }
}

/// The first column of a name is the one that is known.
pub(super) proof fn lemma_first(list: Seq<(String, expr::Column)>, name: Text, i: int)
    requires
        0 <= i < list.len(),
        list[i].0@ == name,
        forall|j: int| 0 <= j < i ==> (#[trigger] list[j]).0@ != name,
    ensures
        known_of(list).contains_key(name),
        known_of(list)[name] == column_of(list[i].1),
    decreases list.len(),
{
    if i > 0 {
        let rest = list.drop_first();
        assert(rest[i - 1] == list[i]);
        assert forall|j: int| 0 <= j < i - 1 implies (#[trigger] rest[j]).0@ != name by {
            assert(rest[j] == list[j + 1]);
        }
        lemma_first(rest, name, i - 1);
        assert(list[0].0@ != name);
    }
}

/// Whether the lowering has no number for the digits a query writes. No text
/// that is read as a whole number of 64 bits is refused.
pub open spec fn refused(digits: Text) -> bool {
    match read_number(digits) {
        Some(Value::Int(_)) => false,
        Some(Value::Real(bits)) => signed_digits(digits) || !is_finite(bits),
        _ => true,
    }
}

/// What a number the query writes is read as, and of which type.
pub open spec fn number_says(written: Text, of: Constant, ty: Ty) -> bool {
    &&& value_in(of) is Some
    &&& read_number(written) == value_in(of)
    &&& match of {
        Constant::Int(n) => ty == if -0x8000_0000 <= n <= 0x7fff_ffff {
            Ty::Int
        } else {
            Ty::Long
        },
        // Digits alone are a whole number or none.
        Constant::Real(_) => ty == Ty::Double && !signed_digits(written),
        _ => false,
    }
}

/// Whether a text is digits, a `-` among them or not.
pub open spec fn signed_digits(written: Text) -> bool {
    forall|i: int|
        0 <= i < written.len() ==> written[i] == '-' || '0' <= #[trigger] written[i] <= '9'
}

/// Where the digits at the start of a text are all of it, it is digits.
pub(super) proof fn lemma_leading(s: Text)
    requires
        leading(s) == s.len(),
    ensures
        forall|i: int| 0 <= i < s.len() ==> '0' <= #[trigger] s[i] <= '9',
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_leading(s.skip(1));
        assert forall|i: int| 0 <= i < s.len() implies '0' <= #[trigger] s[i] <= '9' by {
            if i > 0 {
                assert(s.skip(1)[i - 1] == s[i]);
            }
        }
    }
}

/// What a constant gives.
pub(super) open spec fn gives_constant(r: Val, of: Constant, ty: Ty) -> bool {
    &&& r.ty == ty && r.one
    &&& plainly(r.term.formal())
    &&& const_of(r.term) == Some(of.says().0)
    &&& column_in(r.term) is None
    &&& get(r.term.formal(), "bool"@) is None
    &&& value_in(of) matches Some(v) ==> forall|w: World, at: Scope|
        #![trigger stays_worth(w, r.term, at, v)]
        stays_worth(w, r.term, at, v)
    &&& value_in(of) matches Some(v) ==> constant_truth(of.says().0) == meaning::as_truth(v)
}

/// What the lowering knows of a value beside its term, as far as `meaning` asks
/// what the query writes: a text, a whole number, and the column of an operand
/// whose type only the mapping says.
pub(super) open spec fn shaped(cols: meaning::Columns, r: Val, of: Expr) -> bool {
    &&& r.ty == meaning::type_of(cols, of)
    &&& r.one ==> meaning::single(cols, of)
    &&& text_of(r) == meaning::text_literal(of)
    &&& int_of(r) == whole_literal(of)
    &&& r.ty is Unknown ==> column_in(r.term) == match of.says {
        Says::Name(Some(n)) => Some(meaning::stored(cols, n@)),
        _ => None,
    }
}

/// The value of an expression, at every place of the state that reads it the
/// same.
pub(super) open spec fn worth_of(l: Lower<'_>, r: Val, of: Expr, stands: Stands) -> bool {
    forall|q: Asked, w: World, at: Scope|
        #![trigger stays_worth(w, r.term, at, meaning::value(q, of))]
        fits(l, q, w, at) && covered(q, stands.choosing, of) && steady(q, stands, of) ==> {
            &&& stays_worth(w, r.term, at, meaning::value(q, of))
            &&& r.one ==> !(meaning::value(q, of) is List)
        }
}

/// The contract of a function that gives the value of an expression.
pub(super) open spec fn gives_expr(l: Lower<'_>, r: Val, of: Expr, stands: Stands) -> bool {
    // Beside aggregates a column that is no key is asked of the engine, and
    // `*` and a map of options are no values.
    &&& l.aggs is None && !written_only(of) && typed(cols_of(l.env), of) ==> shaped(
        cols_of(l.env),
        r,
        of,
    )
    &&& plainly(r.term.formal())
    &&& !written_only(of) ==> worth_of(l, r, of, stands)
}

/// The contract of a function that gives the predicate of a condition.
/// Elasticsearch refuses `*` and a map as a condition (`WHERE *`), and the
/// lowering asks the engine of them.
pub(super) open spec fn truth_of(l: Lower<'_>, r: Predicate, of: Expr, stands: Stands) -> bool {
    forall|q: Asked, w: World, at: Scope|
        #![trigger stays_truth(w, r, at, said_of(q, of, stands))]
        fits(l, q, w, at) && covered(q, stands.choosing, of) && steady_under(q, stands, of)
            && finds_in(w, of) && !written_only(of) ==> stays_truth(
            w,
            r,
            at,
            said_of(q, of, stands),
        )
}

/// Whether an expression is the call of a function with these arguments.
pub(super) open spec fn calls(of: Expr, name: Text, args: Seq<Expr>) -> bool {
    of.says matches Says::Call(c) && c.name@ == name && c.args@ == args
}

/// The contract of a function that gives the value of a call, told by its name
/// and arguments.
pub(super) open spec fn gives_call(
    l: Lower<'_>,
    r: Val,
    name: Text,
    args: Seq<Expr>,
    stands: Stands,
) -> bool {
    forall|of: Expr| #[trigger] calls(of, name, args) ==> gives_expr(l, r, of, stands)
}

/// What [`Lower::condition`] takes of the value of a call ([`bare`]), told in the same way.
pub(super) open spec fn gives_bare(
    l: Lower<'_>,
    r: Val,
    name: Text,
    args: Seq<Expr>,
    stands: Stands,
) -> bool {
    forall|of: Expr| #[trigger] calls(of, name, args) ==> bare(l, r, of, stands)
}

/// The same of each of some expressions, a value for each.
pub(super) open spec fn gives_each(
    l: Lower<'_>,
    r: Seq<Val>,
    of: Seq<Expr>,
    stands: Stands,
) -> bool {
    &&& r.len() == of.len()
    &&& forall|i: int| 0 <= i < r.len() ==> gives_expr(l, #[trigger] r[i], of[i], stands)
}

/// Whether a value is what a chain gives after its first `n` steps, with all
/// [`gives_expr`] says of a value.
pub(super) open spec fn gives_chain(
    l: Lower<'_>,
    r: Val,
    of: Expr,
    n: int,
    stands: Stands,
) -> bool {
    let cols = cols_of(l.env);
    &&& l.aggs is None && typed(cols, of) ==> {
        &&& r.ty == meaning::chain_type(cols, of, n as nat)
        &&& n > 0 ==> column_in(r.term) is None && const_of(r.term) is None
    }
    &&& l.aggs is None && typed(cols, of) && n == 0 ==> (of.says matches Says::Chain(first, _)
        ==> shaped(cols, r, *first))
    &&& plainly(r.term.formal())
    &&& forall|q: Asked, w: World, at: Scope|
        #![trigger stays_worth(w, r.term, at, meaning::chain_value(q, of, n as nat))]
        fits(l, q, w, at) && covered(q, stands.choosing, of) && steady(q, stands, of) ==> {
            &&& stays_worth(w, r.term, at, meaning::chain_value(q, of, n as nat))
            &&& r.one ==> !(meaning::chain_value(q, of, n as nat) is List)
        }
}

/// Whether the step `n` of a chain is this operator with this operand.
pub(super) open spec fn chain_step(of: Expr, n: int, operator: Sign, right: Expr) -> bool {
    of.says matches Says::Chain(_, rest) && 0 <= n < rest@.len() && rest@[n].0 == operator
        && rest@[n].1 == right
}

/// Whether an expression is `-x` of this `x`.
pub(super) open spec fn negates(of: Expr, operand: Expr) -> bool {
    of.says matches Says::Minus(x) && *x == operand
}

/// Whether an expression is `x::type` of this `x` and this type.
pub(super) open spec fn casts(of: Expr, operand: Expr, to: Text) -> bool {
    of.says matches Says::Cast(x, t) && *x == operand && t@ == to
}

/// What [`super::meaning`] asks of the engine as the text of a part.
pub(super) open spec fn gives_opaque(l: Lower<'_>, r: Val, of: Expr) -> bool {
    &&& r.ty is Unknown && !r.one
    &&& plainly(r.term.formal())
    &&& const_of(r.term) is None && column_in(r.term) is None
    &&& get(r.term.formal(), "bool"@) is None
    &&& forall|q: Asked, w: World, at: Scope|
        #![trigger stays_worth(w, r.term, at, meaning::opaque(q, of))]
        fits(l, q, w, at) && takes_row(of) ==> stays_worth(w, r.term, at, meaning::opaque(q, of))
}

/// Whether the box of an expression's text takes the event's row: where the
/// expression may read a column.
pub(super) open spec fn takes_row(of: Expr) -> bool {
    of.has_name || of.says is Name || of.says is Deep
}

/// A parameter reads no column, so its box takes no row, where `meaning` asks
/// with the row (`FROM logs | WHERE ?on`). So an expression with a parameter is
/// left out.
pub(super) open spec fn agrees_opaque(of: Expr) -> bool {
    of.says is Parameter ==> takes_row(of)
}

/// What a term that reads a column gives: the column of the row, a list of one
/// being that value.
pub(super) open spec fn gives_column(r: Val, c: expr::Column) -> bool {
    &&& r.ty == c.ty && r.one == c.one
    &&& plainly(r.term.formal())
    &&& const_of(r.term) is None
    &&& get(r.term.formal(), "bool"@) is None
    &&& column_in(r.term) == Some(c.stored@)
    &&& forall|w: World, at: Scope|
        #![trigger stays_worth(w, r.term, at, one(column(Value::Map(at.row), c.stored@)))]
        stays_worth(w, r.term, at, one(column(Value::Map(at.row), c.stored@)))
}

/// Whether an expression is `left op right` of these.
pub(super) open spec fn compare_of(of: Expr, operator: Compare, left: Expr, right: Expr) -> bool {
    of.says matches Says::Compare(op, a, b) && op == operator && *a == left && *b == right
}

/// Whether a span is one of months or of years.
pub(super) open spec fn calendar(of: Option<meaning::Span>) -> bool {
    match of {
        Some(meaning::Span::Months(_) | meaning::Span::Years(_)) => true,
        _ => false,
    }
}

/// What the span a query writes is, by the length the lowering reads of it. It
/// reads none of a span that is not [`representable`].
pub(super) open spec fn spans(of: Expr, r: Option<Length>) -> bool {
    &&& r matches Some(Length::Months(_)) ==> calendar(meaning::span_of(of))
    &&& of.says is Interval || of.says is Text ==> (r matches Some(Length::Fixed(n))
        ==> meaning::span_of(of) == Some(meaning::Span::Clock(n as int)))
    &&& of.says is Interval || of.says is Text ==> (r matches Some(Length::Days(n))
        ==> meaning::span_of(of) == Some(meaning::Span::Days(n as int)))
    &&& !(of.says is Interval || of.says is Text) ==> r is None
    &&& r is None && of.says is Interval && agrees_interval(of) && representable(
        meaning::span_of(of),
    ) ==> meaning::span_of(of) is None
    &&& of.says is Text && representable(meaning::span_of(of)) ==> (calendar(meaning::span_of(of))
        ==> r matches Some(Length::Months(_)))
    &&& of.says is Text && representable(meaning::span_of(of)) && r is None ==> meaning::span_of(
        of,
    ) is None
}

/// A term of a list, as nothing where the list is empty. A list is no longer
/// than a count says.
pub(super) open spec fn gives_some(of: Term, r: Val) -> bool {
    forall|w: World, at: Scope, items: Seq<Value>|
        #![trigger stays_worth(w, of, at, Value::List(items))]
        plainly(of.formal()) && stays_worth(w, of, at, Value::List(items)) && fits_64(
            items.len() as int,
        ) ==> stays_worth(
            w,
            r.term,
            at,
            if items.len() == 0 {
                Value::Missing
            } else {
                Value::List(items)
            },
        )
}

/// A value read as the type of what stands beside it: a text the query writes
/// is converted, and what is no text is left as it is. A text that writes no
/// value of the type is left to the engine's refusal.
pub(super) open spec fn gives_converted(of: Val, to: Ty, r: Val) -> bool {
    &&& r.one == of.one || r.one
    &&& r.ty == of.ty || r.ty == to
    &&& plainly(of.term.formal()) ==> plainly(
        r.term.formal(),
    )
    // Only a text that stands beside a date, an address or a boolean is read.
    &&& text_of(of) is None || !(to is Time || to is Ip || to is Bool) ==> r.term.formal()
        == of.term.formal() && r.ty == of.ty && r.one == of.one
    &&& forall|w: World, at: Scope, v: Value|
        #![trigger stays_worth(w, of.term, at, v), meaning::converted(to, v)]
        stays_worth(w, of.term, at, v) && (match text_of(of) {
            Some(text) => v == Value::Str(text) && (to is Time ==> meaning::dated(text) is Some
                && read_as_meant(text)) && (to is Ip ==> meaning::addressed(text) is Some
                && read_as_meant(text)),
            None => !(v is Str),
        }) ==> stays_worth(w, r.term, at, meaning::converted(to, v))
}

/// Whether the lowering reads a text as `meaning` does, as a date and as an
/// address. It does not for these, each in `WHERE x == "…"`:
///
/// - a date in a form that is not read here, or before 1677, where 64 bits do
///   not hold its milliseconds;
/// - an IPv4 address written as IPv6, `"::ffff:1.2.3.4"`: the lowering writes
///   the address that Elasticsearch holds, `1.2.3.4`;
/// - `"FALSE"` in another letter case than `false`, which Elasticsearch reads
///   as the boolean (`Booleans.parseBooleanLenient`).
pub(super) open spec fn read_as_meant(text: Text) -> bool {
    &&& instant_in(text) == meaning::dated(text)
    &&& meaning::dated(text) matches Some(at) ==> i64::MIN <= meaning::millis(at)
    &&& match address_of(text) {
        Some(own) => meaning::addressed(text) is Some && meaning::addressed(own)
            == meaning::addressed(text),
        None => meaning::addressed(text) is None,
    }
    &&& meaning::addressed(text) matches Some(v) ==> plain_address(v)
    &&& fold(Case::Ascii, text) == "false"@ ==> text == "false"@
}

/// The value of a call that is asked of the engine by the function's name.
pub(super) open spec fn gives_box(
    l: Lower<'_>,
    r: Val,
    name: Text,
    args: Seq<Expr>,
    stands: Stands,
) -> bool {
    &&& plainly(r.term.formal())
    &&& forall|of: Expr, q: Asked, w: World, at: Scope|
        #![trigger calls(of, name, args), stays_worth(w, r.term, at, meaning::value(q, of))]
        calls(of, name, args) && fits(l, q, w, at) && covered(q, stands.choosing, of) && steady(
            q,
            stands,
            of,
        ) && (of.says matches Says::Call(c) && meaning::value(q, of) == meaning::call_box(
            q,
            c,
            meaning::values_to(q, of, args.len()),
        )) ==> stays_worth(w, r.term, at, meaning::value(q, of))
}

/// Values of terms, one for each, at every place of the scope.
pub(super) open spec fn holds_values(
    w: World,
    at: Scope,
    args: Seq<Val>,
    values: Seq<Value>,
) -> bool {
    &&& values.len() == args.len()
    &&& forall|i: int|
        0 <= i < args.len() ==> {
            &&& plainly((#[trigger] args[i]).term.formal())
            &&& stays_worth(w, args[i].term, at, values[i])
            &&& args[i].one ==> !(values[i] is List)
        }
}

/// The open value that `rank` names for a value.
pub(super) open spec fn mapping_of(of: Val) -> Text {
    match column_in(of.term) {
        Some(name) => "esql:mapping:"@ + name,
        None => "esql:mapping"@,
    }
}

/// What a row of the profile gives of these arguments. `MV_MIN` and `MV_MAX` of
/// what has no order of its own are not the row's.
pub(super) open spec fn filled_row(
    l: Lower<'_>,
    r: Val,
    of: Text,
    name: Text,
    args: Seq<Val>,
) -> bool {
    &&& plainly(
        r.term.formal(),
    )
    // The rows of `-x` and `%` are calls, so neither is a constant or a column.
    &&& of == "operator"@ && (name == "neg"@ || name == "mod"@) ==> const_of(r.term) is None
        && column_in(r.term) is None
    &&& forall|q: Asked, w: World, at: Scope, values: Seq<Value>|
        #![trigger stays_worth(w, r.term, at, meaning::of_row(q, of, name, values))]
        fits(l, q, w, at) && meaning::row_written(of, name) && holds_values(w, at, args, values)
            && ((name == "mv_min"@ || name == "mv_max"@) && args.len() == 1 ==> !(args[0].ty is Ip)
            && !(args[0].ty is Version) && (args[0].ty is Unknown ==> !second(
            q.env,
            mapping_of(args[0]),
        ))) ==> stays_worth(w, r.term, at, meaning::of_row(q, of, name, values))
}

// Where the two differ: the functions of texts, lists and dates ---------------------
/// Whether a value is a text to a function of texts, a number or a truth value
/// that is read as one, or none.
pub(super) open spec fn textual(v: Value) -> bool {
    match one(v) {
        Value::Missing | Value::List(_) | Value::Bool(_) => true,
        Value::Str(s) => fits_64(s.len() as int),
        Value::Int(n) => fits_64(int_text(n).len() as int),
        _ => false,
    }
}

/// Whether the values of a call of these functions are read alike.
pub(super) open spec fn agrees_functions(q: Asked, of: Expr) -> bool {
    of.says matches Says::Call(c) ==> {
        &&& has_code(c.name@) ==> !(
        c.kind is Aggregate)
        // Elasticsearch refuses `*` and a map of options there, which the
        // lowering asks the engine of (`EVAL a = SUBSTRING(*, 1)`).
        &&& has_code(c.name@) ==> forall|i: int|
            0 <= i < c.args@.len() ==> !written_only(#[trigger] c.args@[i])
        &&& agrees_text_functions(q, c)
        &&& agrees_list_functions(q, c)
        &&& agrees_date_functions(q, c)
    }
}

/// The functions of one row that are lowered by code of their own. The reader
/// takes the kind of a function from the catalogue by its name, so no query has
/// one of them as an aggregate, of which `meaning` says nothing.
pub(super) open spec fn has_code(name: Text) -> bool {
    name == "substring"@ || name == "locate"@ || name == "replace"@ || name == "hash"@ || name
        == "mv_union"@ || name == "mv_slice"@ || name == "mv_sort"@ || name == "greatest"@ || name
        == "least"@ || name == "date_extract"@ || name == "day_name"@ || name == "month_name"@
        || name == "to_dateperiod"@ || name == "to_timeduration"@ || name == "date_diff"@ || name
        == "date_trunc"@ || name == "bucket"@ || name == "tbucket"@ || name == "date_format"@
        || name == "date_parse"@ || name == "log"@
}

/// The functions of texts are proved for texts, whole numbers and truth values,
/// which `meaning` and the module both read as their text. Left out:
///
/// - A fraction. A document keeps its text (`1.50`), which the value does not
///   say, so `meaning` asks the engine. The module reads the shortest text of the
///   number: `SUBSTRING(c, -1)` where a `keyword` field holds `1.50`. This
///   differs, and is open (#5242).
/// - A time, an address or a span, which Elasticsearch refuses there
///   (`LOCATE(TO_IP(a), "1")`), and an object, which is no value of a field.
/// - A number or a truth value of a `LOCATE` argument whose type is another,
///   which Elasticsearch refuses (`LOCATE(TO_INTEGER(a), "1")`).
/// - `SUBSTRING(s, 1, n)` of an `n` that is no whole number is null here.
/// - `REPLACE` of a pattern that is not read. The lowering's last step makes a
///   box of it: `REPLACE(b, """\p{Greek}+""", "x")` asks `replace` of `b`, the
///   pattern without its `(?i)`, `x`, `["dialect", "java"]` and `["case", …]`,
///   where `meaning` asks `REPLACE` of `b`, the pattern and `x`.
#[verifier::opaque]
pub(super) open spec fn agrees_text_functions(q: Asked, c: Call) -> bool {
    let arg = |i: int| meaning::value(q, c.args@[i]);
    &&& c.name@ == "substring"@ && c.args@.len() >= 1 ==> textual(#[trigger] arg(0))
    &&& c.name@ == "substring"@ && c.args@.len() == 3 ==> (match one(arg(2)) {
        Value::Int(n) => fits_64(n),
        v => v is Missing || v is List,
    })
    &&& c.name@ == "locate"@ && c.args@.len() == 2 ==> textual(arg(0)) && textual(arg(1))
        && text_in_list(arg(0)) && text_in_list(arg(1)) && text_where_typed(
        meaning::type_of(q.cols, c.args@[0]),
        arg(0),
    ) && text_where_typed(meaning::type_of(q.cols, c.args@[1]), arg(1))
    &&& c.name@ == "hash"@ && c.args@.len() == 2 ==> textual(arg(1))
    &&& c.name@ == "replace"@ && c.args@.len() == 3 ==> textual(arg(0)) && pattern_is_read(
        q,
        c,
        arg(0),
    )
}

/// A list of one value has a value in it: a column holds no `null` in its list,
/// and no list in a list.
pub(super) open spec fn text_in_list(v: Value) -> bool {
    v matches Value::List(items) ==> (items.len() == 1 ==> !(items[0] is Missing) && !(
    items[0] is List))
}

/// Only what may be a text has a number or a truth value that is read as one,
/// or a list that `index_of` would look in for a place. Elasticsearch refuses
/// `LOCATE` of any other type (`LOCATE(TO_IP(s), ".")`).
pub(super) open spec fn text_where_typed(ty: Ty, v: Value) -> bool {
    !(ty is Text || ty is Unknown) ==> !(v is List) && !(one(v) is Int) && !(one(v) is Bool)
}

/// Whether the pattern of a `REPLACE` is read, over this text.
pub(super) open spec fn pattern_is_read(q: Asked, c: Call, of: Value) -> bool {
    as_text(of) matches Some(s) ==> (meaning::written_text(c, 1) matches Some(written)
        ==> regex_matches(
        Dialect::Java,
        if starts(written, "(?i)"@) {
            written.skip(4)
        } else {
            written
        },
        Seq::empty(),
        if starts(written, "(?i)"@) {
            Case::Ascii
        } else {
            Case::Exact
        },
        Asks::Groups,
        s,
    ) is Some)
}

// Where the two differ: conditions ------------------------------------------------
/// An `AND` or `OR` that is one test of a casing, the same test said again or
/// `true` and `false` beside it. `NOT` of it is `!=` to the engine, which the
/// lowering gives as the `not` of the test. The two differ for a text in the
/// case that the casing does not put it in: `WHERE NOT (TO_LOWER(s) == "A" OR
/// false)` keeps the rows without `s` too. They differ for an `IN` of one text
/// said twice, which the lowering asks the engine for (`open_in` of `meaning`):
/// `NOT (TO_LOWER(s) IN ("k", "k") OR false)`. The rest holds of every query:
/// what is settled is what it is settled to.
pub(super) open spec fn agrees_lone(q: Asked, of: Expr) -> bool {
    forall|column: (Seq<Text>, Text), text: Text| #[trigger]
        meaning::where_left_as(q, of, column, text) ==> {
            &&& meaning::keeps_case(q, column.0[0], text)
            &&& !meaning::decided(q, of, true)
            &&& of.says matches Says::All(parts) ==> forall|i: int|
                0 <= i < parts@.len() ==> !((#[trigger] parts@[i]).says matches Says::In(
                    _,
                    _,
                    values,
                ) && values@.len() > 1)
            &&& of.says matches Says::Any(parts) ==> forall|i: int|
                0 <= i < parts@.len() ==> {
                    &&& !((#[trigger] parts@[i]).says matches Says::In(_, _, values)
                        && values@.len() > 1)
                    &&& meaning::decided(q, parts@[i], false) && !meaning::null_for_all(
                        q,
                        parts@[i],
                    ) ==> meaning::filtered(q, parts@[i]) is False
                }
        }
}

/// The same of what a `NOT` stands over. A condition that `lone` finds is read
/// by `beneath`, of which nothing is said: cases "NOT of a casing beside false is
/// !=", "NOT of a casing beside a null in an OR is !=", "NOT of a casing that is
/// compared with true is !=" and "NOT NOT is gone before the letter case is looked
/// at" are read there, and "NOT of an OR of a casing and two parts that
/// contradict" and "NOT of a casing beside itself and a part, as a value" are not
/// (`seen_lone` sees only what `PropagateEquals.java` has not folded). So no `AND` or `OR`
/// under a `NOT` comes down to one test of a casing (`meaning::one_test`): `NOT (TO_LOWER(s) ==
/// "a" OR c == 1)` is read, and `NOT (TO_LOWER(s) == "a" OR false)` is left out.
pub(super) open spec fn agrees_left(q: Asked, choosing: bool, of: Expr) -> bool {
    of.says matches Says::Not(x) ==> !seen_lone(q.text, q.cols, choosing, *x) && agrees_lone(q, *x)
        && ((*x).says is All || (*x).says is Any ==> meaning::one_test(q, *x) is None)
}

// Where the two differ: the functions of lists ---------------------------------------
/// The arguments a function of lists takes, and the type the lowering gives it.
///
/// - `MV_UNION` takes two lists, which Elasticsearch refuses to do without, and
///   neither is `*` or a map.
/// - `MV_SLICE` has the type of its list likewise:
///   `EVAL a = MV_SLICE(null, 0, 1)`.
/// - `MV_SORT` has the type of its list likewise, `EVAL a = MV_SORT(null, "ASC")`.
///   Of a list of one value the lowering says that it is one value and gives a
///   list: `EVAL a = MV_SORT(@timestamp)`.
/// - `GREATEST` and `LEAST` take arguments of one type, which Elasticsearch
///   refuses to do without: `EVAL a = GREATEST(1, l)` of a `long` ("second
///   argument of [GREATEST(1, l)] must be [integer]", measured on 9.5.6). Of numbers it
///   casts the later ones up to the type of the first and refuses a wider one:
///   `GREATEST(l, x)` of a `long` and an `integer` is a `long`, `GREATEST(y, l)`
///   of a `double` and a `long` is `3.0`, and `GREATEST(1, 1.0)` is refused.
///   `meaning` and the lowering keep the type of each value, so numbers of two
///   types are left out.
/// - A list the query writes out: [`agrees_array`].
pub(super) open spec fn agrees_list_types(cols: meaning::Columns, of: Expr) -> bool {
    &&& of.says is List ==> agrees_array(cols, of)
    &&& of.says matches Says::Call(c) ==> {
        &&& c.name@ == "mv_union"@ ==> {
            &&& c.args@.len() == 2
            &&& !written_only(c.args@[0]) && !written_only(c.args@[1])
        }
        &&& c.name@ == "mv_slice"@ && c.args@.len() == 3 ==> {
            &&& !written_only(c.args@[0])
            &&& !(meaning::type_of(cols, c.args@[0]) is Null)
        }
        &&& c.name@ == "greatest"@ || c.name@ == "least"@ ==> {
            &&& forall|i: int| 0 <= i < c.args@.len() ==> !written_only(#[trigger] c.args@[i])
            &&& forall|i: int, j: int|
                0 <= i < c.args@.len() && 0 <= j < c.args@.len() && !(meaning::type_of(
                    cols,
                    #[trigger] c.args@[i],
                ) is Null) && !(meaning::type_of(cols, #[trigger] c.args@[j]) is Null)
                    ==> meaning::type_of(cols, c.args@[i]) == meaning::type_of(cols, c.args@[j])
        }
        &&& c.name@ == "mv_sort"@ && 1 <= c.args@.len() <= 2 ==> {
            &&& !written_only(c.args@[0])
            &&& !meaning::single(cols, c.args@[0])
            &&& !(meaning::type_of(cols, c.args@[0]) is Null)
        }
    }
}

/// Whether the values of a call of a function of lists are read alike.
pub(super) open spec fn agrees_list_functions(q: Asked, c: Call) -> bool {
    &&& c.name@ == "mv_union"@ && c.args@.len() == 2 ==> agrees_union(
        meaning::value(q, c.args@[0]),
        meaning::value(q, c.args@[1]),
    )
    &&& c.name@ == "mv_slice"@ && c.args@.len() == 3 ==> agrees_slice(
        meaning::value(q, c.args@[0]),
        meaning::written_whole(c, 1),
        meaning::written_whole(c, 2),
    )
    &&& c.name@ == "mv_sort"@ && 1 <= c.args@.len() <= 2 ==> agrees_sort(q, c)
    &&& c.name@ == "greatest"@ || c.name@ == "least"@ ==> agrees_furthest(q, c)
}

/// An argument of addresses or versions.
pub(super) open spec fn fixed_order(q: Asked, c: Call, i: int) -> bool {
    &&& 0 <= i < c.args@.len()
    &&& meaning::type_of(q.cols, c.args@[i]) is Ip || meaning::type_of(
        q.cols,
        c.args@[i],
    ) is Version
}

/// The first argument of unknown type, where the mapping takes the second answer.
pub(super) open spec fn opened_order(q: Asked, c: Call, i: int) -> bool {
    &&& 0 <= i < c.args@.len()
    &&& meaning::type_of(q.cols, c.args@[i]) is Unknown
    &&& forall|j: int| 0 <= j < i ==> !(meaning::type_of(q.cols, #[trigger] c.args@[j]) is Unknown)
    &&& second(q.env, meaning::mapping_id(q, c.args@[i]))
}

/// Whether `meaning` asks the engine for a `GREATEST` or a `LEAST`.
pub(super) open spec fn meaning_boxes(q: Asked, c: Call) -> bool {
    (exists|i: int| #[trigger] fixed_order(q, c, i)) || (exists|i: int| #[trigger]
        opened_order(q, c, i))
}

/// The lowering and `meaning` differ for a `GREATEST` or a `LEAST`:
///
/// - The lowering goes by the first argument whose order is not its own, and
///   `meaning` asks the engine where any is an address or a version:
///   `EVAL a = GREATEST(x, source.ip)`, where the mapping says nothing of `x`.
/// - Where it asks the engine, it asks also where an argument is `null`, and a
///   box may give a list: `EVAL a = GREATEST(source.ip, destination.ip)` over an
///   event without one.
/// - Of values that are tied and not one, the sort gives the last as the
///   greatest and `meaning` the first. Elasticsearch refuses `GREATEST(x, y)`
///   of an `integer` and a `double`, so two values of one type that tie and
///   differ are `0.0` and `-0.0`, of which it gives `0.0` for the greatest and
///   `-0.0` for the least, in either order (measured).
/// - A `null` or a list within a list, which no column has.
pub(super) open spec fn agrees_furthest(q: Asked, c: Call) -> bool {
    let values = Seq::new(c.args@.len(), |i: int| meaning::value(q, c.args@[i]));
    let items = meaning::all_values(values);
    let present_all = forall|i: int| 0 <= i < values.len() ==> there(#[trigger] values[i]);
    &&& forall|i: int, j: int|
        0 <= i < j < c.args@.len() && meaning::type_of(q.cols, #[trigger] c.args@[i]) is Unknown
            && #[trigger] fixed_order(q, c, j) ==> second(q.env, meaning::mapping_id(q, c.args@[i]))
    &&& meaning_boxes(q, c) ==> present_all && !(meaning::call_box(q, c, values) is List)
    &&& !meaning_boxes(q, c) && present_all ==> {
        &&& forall|k: int|
            0 <= k < items.len() ==> !((#[trigger] items[k]) is Missing) && !(items[k] is List)
        &&& forall|a: int, b: int|
            0 <= a < items.len() && 0 <= b < items.len() && key(#[trigger] items[a]) == key(
                #[trigger] items[b],
            ) ==> items[a] == items[b]
    }
}

/// Whether no two of these values tie and differ: `0.0` and `-0.0` do, which are
/// one to `meaning` and to the module. Elasticsearch 9.5.6 keeps both in an
/// `MV_UNION` and puts `-0.0` first in an `MV_SORT` (measured).
#[verifier::opaque]
pub(super) open spec fn one_zero(items: Seq<Value>) -> bool {
    forall|a: int, b: int|
        0 <= a < items.len() && 0 <= b < items.len() && key(#[trigger] items[a]) == key(
            #[trigger] items[b],
        ) ==> items[a] == items[b]
}

/// Values that are there and no lists, as a column holds them.
pub(super) open spec fn plain_values(items: Seq<Value>) -> bool {
    forall|i: int|
        0 <= i < items.len() ==> !((#[trigger] items[i]) is List) && !(items[i] is Missing)
}

/// Where the lowering asks the engine to sort, for addresses, versions and a mapping that says
/// so, it asks with the list alone and also where there is none, and `meaning` asks with the
/// order too and only of a list that is there: `EVAL a = MV_SORT(source.ip, "ASC")`, and
/// `EVAL a = MV_SORT(source.ip)` over an event without one. Further, a list is one of a column,
/// with no `null` and no list in it, and no list is empty.
pub(super) open spec fn agrees_sort(q: Asked, c: Call) -> bool {
    let v = meaning::value(q, c.args@[0]);
    let t = meaning::type_of(q.cols, c.args@[0]);
    &&& v is Missing || there(v)
    &&& there(v) ==> plain_values(listed(v)) && fits_64(listed(v).len() as int)
    &&& one_zero(listed(v))
    &&& t is Ip || t is Version || (t is Unknown && second(
        q.env,
        meaning::mapping_id(q, c.args@[0]),
    )) ==> c.args@.len() == 1 && there(v)
}

/// A list of more values than can be counted is left out, and one that no column holds.
///
/// The lowering asks the engine for a negative place (`MV_SLICE(x, -1)`), where
/// `meaning` and Elasticsearch 9.5.6 give the last value, and `MV_SLICE(x, 0,
/// -1)` is refused by Elasticsearch ("Start and end offset have different
/// signs"), which `meaning` boxes.
pub(super) open spec fn agrees_slice(v: Value, start: Option<int>, end: Option<int>) -> bool {
    (start matches Some(s) && end matches Some(e) && there(v)) ==> {
        &&& fits_64(listed(v).len() as int)
        &&& plain_values(listed(v))
    }
}

/// A list with no value twice and no `null`.
pub(super) open spec fn deduplicated(v: Value) -> bool {
    v matches Value::List(items) && present(items) == items && different(items) == items
}

/// The two differ for a list that has a `null` or a list in it, which no column has, and for
/// more values than a list can be counted to. And both differ from Elasticsearch where a zero
/// has a sign ([`one_zero`]).
pub(super) open spec fn agrees_union(a: Value, b: Value) -> bool {
    &&& fits_64((listed(a).len() + listed(b).len()) as int)
    &&& there(a) ==> present(listed(a)) == listed(a) && plain_values(listed(a))
    &&& there(b) ==> present(listed(b)) == listed(b) && plain_values(listed(b))
    &&& one_zero(meaning::values_there(a) + meaning::values_there(b))
}

// Where the two differ: the functions of dates ---------------------------------------
/// Whether the date a function is given is read alike. A text that the query
/// writes is one that writes a date: the lowering asks the engine of any other,
/// where `meaning` has no value (`EVAL a = DAY_NAME("2024-03")`). And what the
/// query does not write is no text: `meaning` reads a date in it, and the
/// lowering converts a written text only, as in `DATE_EXTRACT("hour_of_day",
/// event.created)` over an event that holds the time as a text.
pub(super) open spec fn agrees_date_value(of: Expr, v: Value) -> bool {
    match meaning::text_literal(of) {
        Some(text) => meaning::dated(text) is Some && read_as_meant(text),
        None => !(v is Str),
    }
}

/// Whether what a function of dates is given is a time, or nothing to it.
pub(super) open spec fn instant(v: Value) -> bool {
    one(v) is Time || one(v) is Missing || one(v) is List
}

/// Whether an `integer` holds a number.
pub(super) open spec fn of_32_bits(n: int) -> bool {
    -0x8000_0000 <= n <= 0x7fff_ffff
}

/// Whether an `integer` holds how many minutes, hours, days, weeks, months and
/// years pass from one time to another. It does between any two times that a
/// module holds, which are of the years 1677 to 2262.
pub(super) open spec fn counts_fit(a: int, b: int) -> bool {
    let passed = |unit: DateUnit| of_32_bits(date_diff(a, b, unit, DateCount::Elapsed, "UTC"@));
    &&& passed(DateUnit::Minute)
    &&& passed(DateUnit::Hour)
    &&& passed(DateUnit::Day)
    &&& passed(DateUnit::Week)
    &&& passed(DateUnit::Month)
    &&& passed(DateUnit::Year)
}

/// Whether a date is read alike and is a time or nothing: what the query does
/// not write is no other value, which Elasticsearch refuses.
pub(super) open spec fn agrees_instant(q: Asked, of: Expr) -> bool {
    &&& agrees_date_value(of, meaning::value(q, of))
    &&& meaning::text_literal(of) is None ==> instant(meaning::value(q, of))
}

/// Whether a `DATE_DIFF` is counted alike: its dates are read alike, what the
/// query does not write is a time (Elasticsearch refuses another, as
/// `DATE_DIFF("ms", TO_LONG(a), b)`), and the count of a unit that the lowering
/// does not cut to 32 bits is within them ([`counts_fit`]).
pub(super) open spec fn agrees_difference(q: Asked, c: Call) -> bool {
    let from = meaning::value(q, c.args@[1]);
    let to = meaning::value(q, c.args@[2]);
    &&& agrees_date_value(c.args@[1], from)
    &&& agrees_date_value(c.args@[2], to)
    &&& meaning::text_literal(c.args@[1]) is None ==> instant(from)
    &&& meaning::text_literal(c.args@[2]) is None ==> instant(to)
    &&& (one(meaning::converted(Ty::Time, from)), one(meaning::converted(Ty::Time, to))) matches (
        Value::Time(a),
        Value::Time(b),
    ) ==> counts_fit(a, b)
}

/// Whether the values of a call of a function of dates are read alike.
#[verifier::opaque]
pub(super) open spec fn agrees_date_functions(q: Asked, c: Call) -> bool {
    &&& c.name@ == "date_diff"@ && c.args@.len() == 3 ==> agrees_difference(q, c)
    &&& c.name@ == "date_trunc"@ && c.args@.len() == 2 ==> agrees_instant(q, c.args@[1])
    &&& c.name@ == "bucket"@ && c.args@.len() == 2 ==> agrees_instant(
        q,
        c.args@[0],
    )
    // `@timestamp` is a date in every index that has one.
    &&& c.name@ == "tbucket"@ && c.args@.len() == 1 ==> instant(meaning::read(q, "@timestamp"@))
    &&& c.name@ == "date_extract"@ && c.args@.len() == 2 ==> agrees_date_value(
        c.args@[1],
        meaning::value(q, c.args@[1]),
    )
    &&& (c.name@ == "day_name"@ || c.name@ == "month_name"@) && c.args@.len() == 1
        ==> agrees_date_value(c.args@[0], meaning::value(q, c.args@[0]))
    &&& c.name@ == "date_format"@ && (c.args@.len() == 1 || c.args@.len() == 2)
        ==> agrees_date_format(q, c)
    &&& c.name@ == "date_parse"@ && c.args@.len() == 2 ==> agrees_date_parse(q, c)
}

/// `DATE_PARSE` is proved for a text, as the engine takes (it refuses another
/// type), and not for a format with a quote, which `meaning` has no word for
/// and the lowering reads as the text it is.
pub(super) open spec fn agrees_date_parse(q: Asked, c: Call) -> bool {
    let v = one(meaning::value(q, c.args@[1]));
    &&& v is Str || v is Missing || v is List
    &&& meaning::written_text(c, 0) matches Some(f) ==> !quoted(f)
}

/// `DATE_FORMAT` is proved for a date that is typed as one, as the others are,
/// and not for a list whose one value is a text (`meaning` converts that text,
/// and the lowering a list), nor for a format with a quote: `meaning` has no
/// word for what stands between quotes, and the lowering reads it as the text it
/// is (`DATE_FORMAT("yyyy-MM-dd'T'HH", d)`, a case).
pub(super) open spec fn agrees_date_format(q: Asked, c: Call) -> bool {
    let last = c.args@[c.args@.len() - 1];
    let v = meaning::value(q, last);
    &&& agrees_date_value(last, v)
    &&& !(v is List) || !(one(v) is Str)
    &&& c.args@.len() == 2 ==> (meaning::written_text(c, 0) matches Some(f) ==> !quoted(f))
}

} // verus!
