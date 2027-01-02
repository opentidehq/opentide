//! What the walk of an expression promises (#5243): what a lowering at work is asked as, and
//! for which expressions what it makes is said to be what the query means.
//!
//! `meaning` reads the query's tree and never the lowering. Here is what ties the two: an
//! `Asked` that is asked of the row the walk reads ([`asked`]), and the expressions that the
//! proof covers so far ([`covered`]), by what they say and by what the row holds. Of any
//! other expression nothing is claimed, whatever [`Kql::expr`](super::Kql) makes of it.
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: pending #5243
use std::rc::Rc;

use opentide_semantics::canonical::get;
use opentide_semantics::env::{Env, Event, Fate, Scope, Stop, as_map};
use opentide_semantics::form;
use opentide_semantics::json as formal;
use opentide_semantics::meaning::{World, term};
use opentide_semantics::module as means_as;
use opentide_semantics::truth::Truth;
use opentide_semantics::value::{Record, Text, Value, column, one};
use vstd::prelude::*;
use vstd::utf8::is_ascii_chars;

use super::arithmetic::{
    adds_in_pairs, all_worth, constants_in, operates, operates_at, summed, type_after, typed,
    types_in,
};
use super::choosing::{Choice, walks_choice};
use super::chosen_values::{
    choice_may, choice_named, choice_type, choice_value, fits_choice, is_asking, is_chosen,
    lemma_a_choice_fits, lemma_asks, lemma_chooses, lemma_chosen_apart, lemma_chosen_untimed,
    made_choice, types_said, values_said,
};
use super::compared::{
    between_may, brought_of, counts_ticks, fits, left_read, lemma_const_list, lemma_const_str,
    no_list, relation_of, right_read, said_of2,
};
use super::element::{finds_element, lemma_picked_means, picked};
use super::found::{are_plain, found_says, found_texts, is_open_text, lemma_found_says};
use super::listed::{
    among_texts, are_texts, are_worth, come_as, is_list, list_of, texts_come, texts_written,
    written_as,
};
use super::looked_up::{covers_column, looks_up};
use super::meaning::Tabled;
use super::meaning::calls::{all_values, typed_by, typeof_of};
use super::meaning::tables::grouped::is_aggregate;
use super::meaning::tables::unbound;
use super::meaning::texts::{among, listed_members, matches_regex, on_text, text_operator};
use super::meaning::values::{
    anything_said, as_written, asks, compared_sides, converted, either_revived, equality, negated,
    read_constant, reading, revived, revived_items, written,
};
use super::meaning::{
    self, Asked, Bound, constant, found, is_test, kept_as, loose, number_type, outside, type_of,
    whole_type,
};
use super::member::{is_member, lemma_looked_means, lemma_named_means, looked};
use super::minus::{has_minus, is_minus_written, is_negated, lemma_negated_constant, writes_minus};
use super::own::{constant_in, is_counted};
use super::reparsed::{
    is_read, is_reading, lemma_a_reading, lemma_json_is_no_row, reads_one, walks_json,
};
use super::rows::no_constant;
use super::scalar::{Expressed, Row};
use super::searched::{
    TextOp, lemma_pattern_says, lemma_text_says, looks, needle, negated_as, pattern_says,
    said_of_pattern, said_of_text, text_says, texts_only,
};
use super::searched::{lemma_row_says, row_says};
use super::sourced::piped;
use super::sourced::{at_hand, hand};
use super::staged::{all_apart, all_fit, in_window, sees};
use super::stands::{stand_name, stands_so};
use super::starred::{is_row, is_told_row, is_word, of_plain};
use super::texts::reads::lemma_text_worth;
use super::told_calls::{
    consts_in, is_the_call, is_told_so, is_way, lemma_no_way, lemma_told, lemma_told_name, told,
    told_type,
};
#[cfg(verus_keep_ghost)]
use super::told_times::{
    Timed, is_known, is_the_time, lemma_timed_apart, lemma_times, timed_by, times_say, times_told,
    times_type,
};
use super::tree::{
    Argument, Body, Call, Expr, Function, Let, Name, Of, Parameter, Primary, Says, Set, Sign,
    Stands, Tabular,
};
use super::types::Type;
use super::worded::{
    constants_said, fits_word, is_worded, lemma_is_worded, lemma_slice_named, lemma_word_means,
    lemma_worded_apart, typed_value, typed_word, walks_typed, walks_word, word_named, word_type,
    word_value,
};
use super::wording::Wording;
use super::{Held, Kql};
use crate::esql::value::doubled;
use crate::form::{Constant, Predicate, Term, Value as _};
use crate::made::{
    constant_says, dressed, each_says, lemma_dressed_term, plainly, says, says_plan, says_term,
};
use crate::profile::RowsSay;
use crate::told::exact::{
    May, all_of, any_of, comes_to, lemma_all_comes, lemma_any_comes, lemma_dressed_may,
    lemma_not_comes, lemma_wider, may_be, not_of,
};
use crate::told::outcomes::drafts::{
    lemma_constant_worth_any, lemma_wider_may_be, lemma_wider_worth_any,
};
use crate::told::outcomes::{
    Comes, as_truth, as_value, comes, just, lemma_bool_comes, lemma_plain_comes, lemma_truth_again,
    lemma_truth_of_comes, lemma_wider_worth, told_truth, told_value, worth_any,
};
use crate::told::{lemma_constant_is, value_in};
use crate::words::Quantor;

verus! {

// ------------------------------------------------------------------ the row
/// The columns of a row, as a meaning names them.
pub(in crate::kql) open spec fn known(columns: Seq<(String, Type)>) -> Seq<(Text, Type)> {
    columns.map_values(|c: (String, Type)| (c.0@, c.1))
}

/// Whether a row holds what KQL says its columns hold: "a `string` is never null", so a
/// column of that type has a text, where the query names it. A lowering reads the column as
/// it is, and puts the text in above the source for the columns that the query names alone.
pub(in crate::kql) open spec fn has_its_strings(q: Asked) -> bool {
    forall|name: Text| #[trigger]
        found(q.columns, name) == Some(Type::Str) && q.names.contains(name) ==> !(one(
            column(Value::Map(q.row), kept_as(q.stored, name)),
        ) is Missing)
}

/// Whether a meaning is asked of the row that a walk reads, with the rows of the profile that
/// the walk goes by. The row is one of a table alone: of no side of a `join`, with no window,
/// no aggregate and no text looked for in the whole of it.
pub(in crate::kql) open spec fn asked(k: Kql, row: Row, q: Asked) -> bool {
    &&& q.rows == k.s.follows().says().rows
    &&& q.columns == known(row.columns@)
    &&& q.open == row.open
    &&& q.stored == Map::<Text, Text>::empty()
    &&& row.side is None
    &&& row.search is None
    &&& row.aggregates is None
    &&& stands_so(
        match row.stands {
            Some(list) => Some(list@),
            None => None,
        },
        q,
    )
    &&& q.group is None ==> has_its_strings(q)
    &&& given_values(k.given@, q.given)
    &&& at_hand(hand(k), unbound(q))
}

/// The plans with a name, as a walk holds them.
pub(in crate::kql) type Named = Seq<(Text, formal::Json)>;

/// Whether a run has each plan with a name, and may go as deep as they are many.
pub(in crate::kql) open spec fn plans_there(named: Named, w: World) -> bool {
    &&& w.left >= named.len()
    &&& forall|i: int|
        0 <= i < named.len() ==> w.module.plans.contains_key((#[trigger] named[i]).0) && says_plan(
            named[i].1,
            w.module.plans[named[i].0],
        )
}

/// Whether each plan that had a name has it still, in its place: only new ones came.
pub(in crate::kql) open spec fn extends(was: Named, is: Named) -> bool {
    &&& was.len() <= is.len()
    &&& forall|i: int| 0 <= i < was.len() ==> #[trigger] is[i] == was[i]
}

/// Whether some plan is what a term says.
pub(in crate::kql) open spec fn says_some(j: formal::Json) -> bool {
    exists|p: means_as::Plan| #[trigger] says_plan(j, p)
}

/// [`plans_there`] of the plans that say something, which is what a walk asks: there is such a
/// run whatever the plans are ([`lemma_run_with`]).
#[verifier::opaque]
pub(in crate::kql) open spec fn plans_said(named: Named, w: World) -> bool {
    &&& w.left >= named.len()
    &&& forall|i: int|
        0 <= i < named.len() && says_some((#[trigger] named[i]).1) ==> w.module.plans.contains_key(
            named[i].0,
        ) && says_plan(named[i].1, w.module.plans[named[i].0])
}

/// A run that has every plan has those that say something.
pub(in crate::kql) proof fn lemma_said(named: Named, w: World)
    requires
        plans_there(named, w),
    ensures
        plans_said(named, w),
{
    reveal(plans_said);
}

/// A run that has more plans has the fewer.
pub(in crate::kql) proof fn lemma_fewer_plans(was: Named, is: Named, w: World)
    requires
        extends(was, is),
        plans_said(is, w),
    ensures
        plans_said(was, w),
{
    reveal(plans_said);
    assert forall|i: int|
        0 <= i < was.len() && says_some((#[trigger] was[i]).1) implies w.module.plans.contains_key(
        was[i].0,
    ) && says_plan(was[i].1, w.module.plans[was[i].0]) by {
        assert(is[i] == was[i]);
    }
}

/// A plan for each name whose term says one.
pub(in crate::kql) open spec fn planned(named: Named) -> Map<Text, means_as::Plan>
    decreases named.len(),
{
    if named.len() == 0 {
        Map::empty()
    } else {
        let rest = planned(named.drop_last());
        let (name, j) = named.last();
        if says_some(j) {
            rest.insert(name, choose|p: means_as::Plan| says_plan(j, p))
        } else {
            rest
        }
    }
}

proof fn lemma_planned(named: Named)
    requires
        forall|i: int, j: int|
            0 <= i < j < named.len() ==> (#[trigger] named[i]).0 != (#[trigger] named[j]).0,
    ensures
        forall|i: int|
            0 <= i < named.len() && says_some((#[trigger] named[i]).1) ==> planned(
                named,
            ).contains_key(named[i].0) && says_plan(named[i].1, planned(named)[named[i].0]),
    decreases named.len(),
{
    if named.len() > 0 {
        let rest = named.drop_last();
        assert forall|i: int, j: int| 0 <= i < j < rest.len() implies (#[trigger] rest[i]).0 != (
        #[trigger] rest[j]).0 by {
            assert(rest[i] == named[i] && rest[j] == named[j]);
        }
        lemma_planned(rest);
        assert forall|i: int|
            0 <= i < named.len() && says_some((#[trigger] named[i]).1) implies planned(
            named,
        ).contains_key(named[i].0) && says_plan(named[i].1, planned(named)[named[i].0]) by {
            if i < rest.len() {
                assert(rest[i] == named[i]);
                assert(named[i].0 != named[named.len() - 1].0);
            }
        }
    }
}

/// From a run that a meaning sees, one that has the plans too.
pub(in crate::kql) proof fn lemma_run_with(q: Asked, w: World, named: Named) -> (v: World)
    requires
        sees(q, w),
        all_apart(named),
    ensures
        sees(q, v),
        plans_said(named, v),
{
    let v = World {
        module: means_as::Module { plans: planned(named), ..w.module },
        left: named.len(),
        ..w
    };
    lemma_planned(named);
    reveal(plans_said);
    v
}

/// Of what a term is asked beside its columns: the environment, the tokenizers of the module,
/// the time of the run, the row, the plans with a name and the events of the time looked at.
pub(in crate::kql) type Moment = (Env, Map<Text, Text>, int, Record, Named, Seq<Event>);

/// That of a meaning, with these plans.
pub(in crate::kql) open spec fn moment(q: Asked, named: Named) -> Moment {
    (q.env, q.own, q.now, q.row, named, q.events)
}

/// Whether a world and a place in it are of a moment ([`asks`]).
pub(in crate::kql) open spec fn is_then(m: Moment, w: World, at: Scope) -> bool {
    &&& w.env == m.0
    &&& w.module.tokenizers == m.1
    &&& w.run.now == m.2
    &&& plans_said(m.4, w)
    &&& in_window(w.run) == m.5
    &&& at == (Scope {
        row: m.3,
        of: Map::empty(),
        params: Map::empty(),
        elements: Map::empty(),
        site: at.site,
    })
}

/// What a walk holds for a number ([`super::tree::Stands::Given`]): what it was given last.
pub(in crate::kql) open spec fn last_held(given: Seq<(usize, Held)>, number: nat) -> Option<Held>
    decreases given.len(),
{
    if given.len() == 0 {
        None
    } else if given.last().0 == number {
        Some(given.last().1)
    } else {
        last_held(given.drop_last(), number)
    }
}

/// Whether what a walk holds is a value that a parameter has.
pub(in crate::kql) open spec fn holds_value(held: Held, of: Bound, m: Moment) -> bool {
    of matches Bound::Value(may, ty, settled) ==> held matches Held::Value(t, got) && {
        &&& got == ty
        &&& plainly(t.formal())
        &&& get(t.formal(), "row"@) is None
        &&& constant_in(t) == settled
        &&& is_counted(t)
        &&& get(t.formal(), "const"@) is Some ==> settled is Some
        &&& forall|w: World, at: Scope| #[trigger] is_then(m, w, at) ==> worth_any(w, t, at, may)
    }
}

/// Whether what is held is a value.
pub(in crate::kql) open spec fn is_a_value(held: Option<Held>) -> bool {
    held matches Some(held) && held is Value
}

/// Whether a walk holds some value for each parameter that a meaning has one for: so much is
/// so also past a limit.
#[verifier::opaque]
pub(in crate::kql) open spec fn given_values(
    given: Seq<(usize, Held)>,
    of: Map<nat, Bound>,
) -> bool {
    forall|n: nat| #[trigger]
        of.dom().contains(n) && of[n] is Value ==> is_a_value(last_held(given, n))
}

/// A walk that holds the value of each parameter holds some value for it.
pub(in crate::kql) proof fn lemma_given_values(
    given: Seq<(usize, Held)>,
    of: Map<nat, Bound>,
    m: Moment,
)
    requires
        given_holds(given, of, m),
    ensures
        given_values(given, of),
{
    reveal(given_holds);
    reveal(given_values);
    assert forall|n: nat| #[trigger] of.dom().contains(n) && of[n] is Value implies is_a_value(
        last_held(given, n),
    ) by {
        assert(holds_value(last_held(given, n)->0, of[n], m));
    }
}

/// Whether a walk holds the value of each parameter, whatever row it reads.
pub(in crate::kql) open spec fn given_everywhere(
    given: Seq<(usize, Held)>,
    of: Map<nat, Bound>,
    q: Asked,
    named: Named,
) -> bool {
    given_always(given, of, q.env, q.own, q.now, q.events, named)
}

/// The same of the environment, the tokenizers and the time of the run.
#[verifier::opaque]
pub(in crate::kql) open spec fn given_always(
    given: Seq<(usize, Held)>,
    of: Map<nat, Bound>,
    env: Env,
    own: Map<Text, Text>,
    now: int,
    events: Seq<Event>,
    named: Named,
) -> bool {
    forall|row: Record| #[trigger] given_holds(given, of, (env, own, now, row, named, events))
}

/// With more plans a held value is what it was.
pub(in crate::kql) proof fn lemma_held_later(held: Held, of: Bound, q: Asked, was: Named, is: Named)
    requires
        holds_value(held, of, moment(q, was)),
        extends(was, is),
    ensures
        holds_value(held, of, moment(q, is)),
{
    if let Bound::Value(may, _, _) = of {
        if let Held::Value(t, _) = held {
            assert forall|w: World, at: Scope| #[trigger]
                is_then(moment(q, is), w, at) implies worth_any(w, t, at, may) by {
                lemma_fewer_plans(was, is, w);
                assert(is_then(moment(q, was), w, at));
            }
        }
    }
}

/// With more plans a walk holds what it held.
pub(in crate::kql) proof fn lemma_given_later(
    given: Seq<(usize, Held)>,
    of: Map<nat, Bound>,
    q: Asked,
    was: Named,
    is: Named,
)
    requires
        given_holds(given, of, moment(q, was)),
        extends(was, is),
    ensures
        given_holds(given, of, moment(q, is)),
{
    reveal(given_holds);
    assert forall|n: nat| #[trigger] of.dom().contains(n) && of[n] is Value implies last_held(
        given,
        n,
    ) is Some && holds_value(last_held(given, n)->0, of[n], moment(q, is)) by {
        lemma_held_later(last_held(given, n)->0, of[n], q, was, is);
    }
}

/// The same whatever row it reads.
pub(in crate::kql) proof fn lemma_given_always_later(
    given: Seq<(usize, Held)>,
    of: Map<nat, Bound>,
    q: Asked,
    was: Named,
    is: Named,
)
    requires
        given_everywhere(given, of, q, was),
        extends(was, is),
    ensures
        given_everywhere(given, of, q, is),
{
    reveal(given_always);
    assert forall|row: Record| #[trigger]
        given_holds(given, of, (q.env, q.own, q.now, row, is, q.events)) by {
        let one = Asked { row, ..q };
        assert(given_holds(given, of, (q.env, q.own, q.now, row, was, q.events)));
        lemma_given_later(given, of, one, was, is);
    }
}

/// What a walk holds whatever row it reads it holds at this one.
pub(in crate::kql) proof fn lemma_given_here(
    given: Seq<(usize, Held)>,
    of: Map<nat, Bound>,
    q: Asked,
    row: Record,
    named: Named,
)
    requires
        given_everywhere(given, of, q, named),
    ensures
        given_values(given, of),
        given_holds(given, of, (q.env, q.own, q.now, row, named, q.events)),
{
    reveal(given_always);
    assert(given_holds(given, of, (q.env, q.own, q.now, row, named, q.events)));
    lemma_given_values(given, of, (q.env, q.own, q.now, row, named, q.events));
}

/// Whether a walk holds the value of each parameter that a meaning has one for.
#[verifier::opaque]
pub(in crate::kql) open spec fn given_holds(
    given: Seq<(usize, Held)>,
    of: Map<nat, Bound>,
    m: Moment,
) -> bool {
    forall|n: nat| #[trigger]
        of.dom().contains(n) && of[n] is Value ==> last_held(given, n) is Some && holds_value(
            last_held(given, n)->0,
            of[n],
            m,
        )
}

// ------------------------------------------------------------------ what is covered
/// Whether a comparison is said of these two sides: [`super::compared::said_of2`], by what the
/// query says and not by the terms made of it. Left out, beside what that leaves out: a text
/// at the left of a value of another type, and what Kusto refuses (two sides that nothing
/// brings to one type, two `dynamic`s), of which the meaning says nothing.
pub(in crate::kql) open spec fn compares(q: Asked, op: Text, left: Expr, right: Expr) -> bool {
    &&& !(equality(op) && type_of(q, left) == Type::Dyn && type_of(q, right) == Type::Dyn)
    &&& compares_as(
        q,
        op,
        (meaning::value(q, left), type_of(q, left), constant(q, left)),
        (meaning::value(q, right), type_of(q, right), constant(q, right)),
    )
}

/// [`compares`] of what each side comes to, its type and the constant it is.
pub(in crate::kql) open spec fn compares_as(
    q: Asked,
    op: Text,
    left: (Comes, Type, Option<Value>),
    right: (Comes, Type, Option<Value>),
) -> bool {
    let (a, ta, ca) = left;
    let (b, tb, cb) = right;
    let eq = equality(op);
    &&& !(eq && counts_ticks(ta, tb))
    &&& tb == Type::Bool && number_type(ta) ==> !(cb matches Some(Value::Real(_)))
    &&& ta == Type::Str ==> tb == Type::Str || (loose(tb) && !(cb matches Some(Value::Real(_))))
    &&& brought_of(q, op, a, ta, b, tb) is Some || right_read(op, ta, tb, cb) is Some
    &&& brought_of(q, op, a, ta, b, tb) matches Some((x, y)) ==> fits(x, y, ta, tb, eq)
    &&& left_read(op, ta, tb, ca) matches Some((to, w)) ==> fits(just(w), b, ta, tb, eq)
    &&& right_read(op, ta, tb, cb) matches Some(v) ==> fits(a, just(v), ta, tb, eq)
}

/// Whether an operator of texts is said of these two sides: a text that the query writes,
/// not empty, looked for in a `string` that is always a text. Microsoft's Kusto emulator
/// refuses these operators beside a number, a `bool`, a time or a `guid`.
pub(in crate::kql) open spec fn searches(q: Asked, op: Text, left: Expr, right: Expr) -> bool {
    &&& text_operator(op) is Some
    &&& type_of(q, right) == Type::Str
    &&& constant(q, right) matches Some(Value::Str(s)) && s.len() > 0 && meaning::value(q, right)
        == just(Value::Str(s))
    &&& type_of(q, left) == Type::Str
    &&& constant(q, left) matches Some(c) ==> read_constant(type_of(q, left), Type::Str, c) is None
    &&& texts_only(converted(q, meaning::value(q, left), type_of(q, left), Type::Str))
}

/// Whether `matches regex` is said of these two sides: a pattern that the query writes, looked
/// for in a `string` that is always a text.
pub(in crate::kql) open spec fn matches_pattern(
    q: Asked,
    op: Text,
    left: Expr,
    right: Expr,
) -> bool {
    &&& op == "matches regex"@
    &&& !(left.says is Star) && !(right.says is Star)
    &&& type_of(q, right) == Type::Str
    &&& constant(q, right) matches Some(Value::Str(s)) && meaning::value(q, right) == just(
        Value::Str(s),
    )
    &&& type_of(q, left) == Type::Str
    &&& texts_only(converted(q, meaning::value(q, left), type_of(q, left), Type::Str))
}

/// Whether a search of every column is covered: `* has "x"`, of a table with a column of texts and
/// none that the module's row leaves out ([`is_told_row`]), and a row that has no field but its columns' ([`of_plain`]).
#[verifier::opaque]
pub(in crate::kql) open spec fn searches_row(q: Asked, op: Text, right: Expr) -> bool {
    &&& of_plain(q)
    &&& is_told_row(q.columns, q.open)
    &&& type_of(q, right) == Type::Str
    &&& constant(q, right) matches Some(Value::Str(s)) && is_word(op, s) && meaning::value(q, right)
        == just(Value::Str(s))
}

/// What the value of a `let` is asked as while the row of its use is still at hand: a `let`
/// names no column, so [`meaning`] reads it outside every row ([`meaning::outside`]).
pub(in crate::kql) open spec fn inside(q: Asked) -> Asked {
    Asked { row: q.row, ..outside(q) }
}

/// Whether a value means the same whatever the row is.
pub(in crate::kql) open spec fn reads_no_row(q: Asked, of: Expr) -> bool {
    &&& meaning::value(outside(q), of) == meaning::value(inside(q), of)
    &&& type_of(outside(q), of) == type_of(inside(q), of)
    &&& constant(outside(q), of) == constant(inside(q), of)
}

/// Whether a parameter of a function takes a value of a type as it is: one that is declared
/// with it. Kusto converts any other.
pub(in crate::kql) open spec fn takes(p: Parameter, ty: Type) -> bool {
    !p.is_table && p.ty == Some(ty)
}

/// Whether some `let`s stand for another thing than a value.
pub(in crate::kql) open spec fn declares_tables(lets: Seq<Rc<Let>>) -> bool {
    exists|i: int| 0 <= i < lets.len() && !((#[trigger] lets[i]).of is Value)
}

/// Whether a parameter has a literal of its type as its default.
pub(in crate::kql) open spec fn has_default(p: Parameter) -> bool {
    p.default matches Some(d) && d.says matches Says::Literal(of) && of.value matches Some((c, ty))
        && value_in(c) is Some && takes(p, ty)
}

/// What the body of a function is asked as while the row of its call is still at hand: with
/// its parameters, and, as the value of a `let` is ([`inside`]), outside every row.
pub(in crate::kql) open spec fn entered(q: Asked, e: Expr) -> Asked {
    Asked {
        given: meaning::bound(
            q,
            e,
            match e.says {
                Says::Call(c) => match meaning::own_function(c) {
                    Some(f) => f.takes@.len(),
                    None => 0,
                },
                _ => 0,
            },
        ),
        ..inside(q)
    }
}

/// The type of `typeof(…)` with no parentheses around it or around the name: the only
/// one that the walk reads.
pub(in crate::kql) open spec fn bare_typeof(a: Argument) -> Option<Type> {
    match a {
        Argument::Of(e) => if e.at != e.outer {
            None
        } else {
            match e.says {
                Says::Call(c) => match c.args@[0] {
                    Argument::Of(of) => if of.at != of.outer {
                        None
                    } else {
                        typeof_of(a)
                    },
                    _ => None,
                },
                _ => None,
            }
        },
        _ => None,
    }
}

/// Whether an argument is a literal of this type.
pub(in crate::kql) open spec fn literal_of(a: Argument, ty: Type) -> bool {
    a matches Argument::Of(e) && e.says matches Says::Literal(l) && l.value matches Some((_, t))
        && t == ty
}

/// Whether a call is `extract` with a literal pattern and number, and a type to give.
/// Not a name that `super::meaning::type_named` does not know.
pub(in crate::kql) open spec fn asks_type(c: Call) -> bool {
    &&& c.name@ == "extract"@
    &&& c.args@.len() == 4
    &&& bare_typeof(c.args@[3]) matches Some(to) && to != Type::Unknown
    &&& literal_of(c.args@[0], Type::Str)
    &&& literal_of(c.args@[1], Type::Long) || literal_of(c.args@[1], Type::Int)
}

/// The expressions of which a walk's answer is proved: literals, the columns of the row,
/// a `let` of one of these that is no test and reads no row, a parameter of a function,
/// calls of a function of the query's whose body is such a value, with arguments of the types
/// that it declares, in their order, and literals as its defaults,
/// `and`, `or`, `not`, comparisons of these where [`compares`], operators of texts where
/// [`searches`], and `between` where both of its comparisons are covered and no span ends
/// a range of times, `in` and `!in` of texts where the tested `string` holds no list,
/// `has_any` and `has_all` of texts where [`finds_texts`], each of the texts a query writes
/// ([`set_texts`]), `dynamic(…)` where [`is_json`],
/// members of a loose value, its elements at a number or a name that the query writes, calls
/// that [`is_told_so`] tells, those of the functions of times that [`times_told`] tells, that
/// [`is_chosen`] chooses, that [`is_worded`] makes of texts and that read JSON
/// ([`is_reading`]),
/// and chains of `+`, `-`, `*`, `/` and `%` where every sign has two sides of
/// known types that KQL has it for ([`operates`]), but for sums of so many whole numbers that
/// they are added in pairs.
pub(in crate::kql) open spec fn covered(q: Asked, e: Expr) -> bool
    decreases e, 1nat,
{
    match e.says {
        Says::All(of) => forall|i: int| 0 <= i < of@.len() ==> holds(q, #[trigger] of@[i]),
        Says::Any(of) => forall|i: int| 0 <= i < of@.len() ==> holds(q, #[trigger] of@[i]),
        Says::Not(call) => call.args@.len() == 1 && match call.args@[0] {
            Argument::Of(of) => holds(q, of),
            _ => false,
        },
        Says::Compare(op, left, right) => if left.says is Star {
            covered(q, *right) && searches_row(q, op@, *right)
        } else {
            &&& covered(q, *left)
            &&& covered(q, *right)
            &&& (relation_of(op@) is Some && compares(q, op@, *left, *right)) || searches(
                q,
                op@,
                *left,
                *right,
            ) || matches_pattern(q, op@, *left, *right)
        },
        Says::Between(op, of, low, high) => {
            &&& op@ == "between"@ || op@ == "!between"@
            &&& covered(q, *of)
            &&& covered(q, *low)
            &&& covered(q, *high)
            &&& !(type_of(q, *high) == Type::Span && (type_of(q, *of) == Type::Time || type_of(
                q,
                *low,
            ) == Type::Time))
            &&& compares(q, ">="@, *of, *low)
            &&& compares(q, "<="@, *of, *high)
        },
        Says::Name(name) => match found(q.columns, name.text@) {
            // Kusto refuses a column outside an aggregate, a key's too.
            Some(ty) => q.group is None && doubled(name.text@) == name.text@ && (ty == Type::Str
                ==> q.names.contains(name.text@)),
            None => match name.stands {
                Stands::Let(one) => match one.of {
                    Of::Value(value) => covered(inside(q), value) && !is_test(value)
                        && reads_no_row(q, value),
                    _ => false,
                },
                Stands::Given(number) => q.given.dom().contains(number as nat) && (
                q.given[number as nat] matches Bound::Value(may, _, settled) && (
                settled matches Some(c) ==> may == just(c))),
                _ => false,
            },
        },
        Says::Literal(of) => of.value matches Some((c, _)) && value_in(c) is Some,
        Says::Among(op, left, set) => {
            &&& covered(q, *left)
            &&& type_of(q, *left) == Type::Str
            &&& among_rows(q, op@, *left, set) || (set_texts(q, set) matches Some(ss) && (((op@
                == "in"@ || op@ == "!in"@) && no_list(meaning::value(q, *left), false)) || ((op@
                == "has_any"@ || op@ == "has_all"@) && finds_texts(q, *left, ss))))
        },
        Says::Dynamic(c) => is_json(c),
        Says::Scalar(t) => (q.reads)(q.given, *t) && is_rows(Seq::empty(), *t),
        Says::Chain(first, rest) => {
            &&& 0 < rest@.len() <= super::DEEPEST
            &&& covered(q, *first)
            &&& forall|i: int| 0 <= i < rest@.len() ==> covered(q, (#[trigger] rest@[i]).1)
            &&& operates(signs_of(e), types_of(q, e))
            &&& !adds_in_pairs(signs_of(e), types_of(q, e))
        },
        Says::Plus(of) => {
            &&& covered(q, *of)
            &&& typed(type_of(q, *of))
            &&& type_of(q, *of) != Type::Int
            &&& constant(q, *of) is None
        },
        Says::Minus(of) => {
            &&& covered(q, *of)
            &&& has_minus(type_of(q, *of))
            &&& constant(q, *of) is None || writes_minus(*of)
        },
        Says::Call(c) if meaning::own_function(c) is Some => covers_own(q, e),
        // An aggregate of a grouped row is the column that it stands as, which the row
        // holds with the one value that the meaning gives it.
        Says::Call(c) if q.group is Some && is_aggregate(c.name@) => {
            let name = stand_name(type_of(q, e), c.at.start as nat);
            let v = column(Value::Map(q.row), name);
            &&& as_map(q.row).dom().contains(name)
            &&& one(v) == v
            &&& meaning::value(q, e)(Ok::<Value, Stop>(v))
            &&& type_of(q, e) == Type::Str ==> !(v is Missing)
        },
        // A column by what the call is, and what the query gives instead of it.
        Says::Call(c) if looks_up(c) => {
            &&& covers_column(q, c)
            &&& c.args@.len() == 2 ==> (c.args@[1] matches Argument::Of(a) && covered(q, a))
        },
        Says::Call(c) => {
            &&& forall|i: int|
                0 <= i < c.args@.len() && !(i == 3 && asks_type(c)) ==> (
                #[trigger] c.args@[i] matches Argument::Of(a) && covered(q, a))
            &&& ({
                ||| is_known(
                    q.rows,
                    c.name@,
                    c.args@,
                    meaning::arguments(q, e),
                    meaning::argument_types(q, e),
                    meaning::constants(q, c),
                )
                ||| is_chosen(q, c.name@, values_of(c.args@))
                ||| typed_by(c.args@) is None && settles_its_list(q, c) && is_worded(
                    q,
                    c.name@,
                    values_said(q, values_of(c.args@)),
                    types_said(q, values_of(c.args@)),
                    constants_said(q, values_of(c.args@)),
                )
                ||| is_reading(q, c)
                ||| asks_type(c) && fits_word(
                    q,
                    Wording::Extract,
                    values_said(q, values_of(c.args@).take(3)),
                    types_said(q, values_of(c.args@).take(3)),
                    constants_said(q, values_of(c.args@).take(3)),
                )
            })
        },
        // What the query writes may be a list of one bag, which has no members, and a module
        // reads as the bag.
        Says::Member(of, _) => {
            &&& covered(q, *of)
            &&& loose(type_of(q, *of))
            &&& constant(q, *of) is None
            &&& !meaning::written_here(q, *of)
        },
        // The same of an element of such a list.
        Says::Index(of, index) => {
            &&& covered(q, *of)
            &&& covered(q, *index)
            &&& loose(type_of(q, *of))
            &&& constant(q, *of) is None
            &&& !meaning::written_here(q, *of)
            &&& match constant(q, *index) {
                Some(Value::Int(_)) => whole_type(type_of(q, *index)),
                Some(Value::Str(_)) => type_of(q, *index) == Type::Str,
                _ => false,
            }
        },
        _ => false,
    }
}

/// Whether the parameters and the `let`s of a function have a name each: Kusto refuses two of
/// one name.
#[verifier::opaque]
pub(in crate::kql) open spec fn is_apart(f: Function) -> bool {
    forall|i: int, j: int|
        0 <= i < j < f.takes@.len() + f.lets@.len() ==> #[trigger] name_in(f, i)
            != #[trigger] name_in(f, j)
}

/// The names of a function's parameters, and after them those of its `let`s.
pub(in crate::kql) open spec fn name_in(f: Function, i: int) -> Text {
    if i < f.takes@.len() {
        f.takes@[i].name@
    } else {
        f.lets@[i - f.takes@.len()].name@
    }
}

/// The calls of a function of the query's own that are covered.
pub(in crate::kql) open spec fn covers_own(q: Asked, e: Expr) -> bool
    decreases e, 0nat,
{
    match e.says {
        Says::Call(c) => match meaning::own_function(c) {
            Some(f) => {
                &&& c.args@.len() <= f.takes@.len()
                &&& !declares_tables(f.lets@)
                &&& is_apart(f)
                &&& forall|i: int|
                    0 <= i < c.args@.len() ==> (#[trigger] c.args@[i] matches Argument::Of(a)
                        && covered(q, a) && takes(f.takes@[i], type_of(q, a)))
                &&& forall|i: int|
                    c.args@.len() <= i < f.takes@.len() ==> has_default(#[trigger] f.takes@[i])
                &&& f.body matches Body::Value(v) && {
                    let there = entered(q, e);
                    &&& covered(there, v)
                    &&& reads_no_row(there, v)
                    &&& type_of(outside(there), v) == type_of(q, e)
                    &&& constant(there, v) is None
                }
            },
            None => false,
        },
        _ => false,
    }
}

/// Whether an expression is a literal text.
pub(in crate::kql) open spec fn writes_text(q: Asked, e: Expr) -> bool {
    e.says matches Says::Literal(of) && of.value matches Some((c, Type::Str)) && value_in(c) is Some
        && constant(q, e) matches Some(Value::Str(_))
}

/// Whether a `dynamic(…)` is said of. Left out are a whole number by itself, and what KQL's reader
/// of JSON changes: a text that is a date, and a `guid` in capitals.
pub(in crate::kql) open spec fn is_json(c: Constant) -> bool {
    c is Json && (written(c) matches Some(v) && !(v is Int) && revived(v) == v)
}

/// The texts of a `dynamic(…)` that is a list of some and of nothing else.
pub(in crate::kql) open spec fn list_texts(c: Constant) -> Option<Seq<Text>> {
    match written(c) {
        Some(Value::List(all)) => if is_json(c) && all.len() > 0 && forall|i: int|
            0 <= i < all.len() ==> (#[trigger] all[i]) is Str {
            Some(all.map_values(|v: Value| text_said(Some(v))))
        } else {
            None
        },
        _ => None,
    }
}

/// The text that a constant is.
pub(in crate::kql) open spec fn text_said(c: Option<Value>) -> Text {
    match c {
        Some(Value::Str(s)) => s,
        _ => Seq::empty(),
    }
}

/// Whether what the grammar reads as a table has rows, by what the query writes alone: a
/// pipeline with a stage, or the name of a `let` of a table where no column has it.
pub(in crate::kql) open spec fn is_rows(columns: Seq<(Text, Type)>, t: Tabular) -> bool {
    t.stages@.len() > 0 || ((*t.source).is matches Primary::Named(name) && found(
        columns,
        name.text@,
    ) is None && (name.stands matches Stands::Let(one) && one.of is Table))
}

/// Whether it is `a in (T)` or `a !in (T)` of what [`is_rows`].
pub(in crate::kql) open spec fn in_rows(e: Expr, columns: Seq<(Text, Type)>) -> bool {
    e.says matches Says::Among(op, _, Set::Table(t)) && (op@ == "in"@ || op@ == "!in"@) && is_rows(
        columns,
        *t,
    )
}

/// Whether each value that may come is a text, or none.
pub(in crate::kql) open spec fn gives_texts(a: Comes) -> bool {
    forall|v: Value| #[trigger] a(Ok(v)) ==> one(v) is Str || one(v) is Missing
}

/// Whether what an expression may be is always a value: it never makes the query fail.
pub(in crate::kql) open spec fn no_stop(a: Comes) -> bool {
    forall|f: Fate<Value>| #[trigger] a(f) ==> f is Ok
}

/// Whether the first column of a table holds texts and nothing else, as a `string` column of
/// Kusto does. A row of events may hold another value there, such as a number, and a set
/// counts the numbers `1` and `1.0` as one value where their texts are two.
pub(in crate::kql) open spec fn holds_texts(q: Asked, t: Tabled) -> bool {
    forall|rows: Seq<Record>, i: int|
        #![trigger (t.may)(Ok::<Seq<Record>, Stop>(rows)), rows[i]]
        (t.may)(Ok::<Seq<Record>, Stop>(rows)) && all_fit(q, t, rows) && 0 <= i < rows.len()
            ==> one(column(Value::Map(rows[i]), t.columns[0].0)) is Str
}

/// Whether `in` or `!in` looks for a text with no list in it among the texts of a table that
/// the reader of the theorem has shown covered.
pub(in crate::kql) open spec fn among_rows(q: Asked, op: Text, left: Expr, set: Set) -> bool {
    &&& op == "in"@ || op == "!in"@
    &&& no_list(meaning::value(q, left), false)
    &&& no_stop(meaning::value(q, left))
    &&& gives_texts(meaning::value(q, left))
    &&& set matches Set::Table(t) && is_rows(q.columns, *t) && (q.reads)(q.given, *t) && piped(
        outside(q),
        *t,
    ).columns[0].1 == Type::Str && holds_texts(outside(q), piped(outside(q), *t))
}

/// The texts that the set of `in` or `has_any` is said of: literals, one `dynamic` list of
/// texts, or the name of a `let` of such a list.
pub(in crate::kql) open spec fn set_texts(q: Asked, set: Set) -> Option<Seq<Text>> {
    match set {
        Set::Listed(of) => if of@.len() == 1 && of@[0].says is Dynamic {
            match of@[0].says {
                Says::Dynamic(c) => list_texts(c),
                _ => None,
            }
        } else if of@.len() > 0 && forall|i: int|
            0 <= i < of@.len() ==> writes_text(q, #[trigger] of@[i]) {
            Some(of@.map_values(|e: Expr| text_said(constant(q, e))))
        } else {
            None
        },
        Set::Table(t) => if t.stages@.len() == 0 {
            match (*t.source).is {
                Primary::Named(name) => match (found(q.columns, name.text@), name.stands) {
                    (None, Stands::Let(one)) => match one.of {
                        Of::Value(value) => match value.says {
                            Says::Dynamic(c) => list_texts(c),
                            _ => None,
                        },
                        _ => None,
                    },
                    _ => None,
                },
                _ => None,
            }
        } else {
            None
        },
    }
}

/// Whether `has_any` and `has_all` are said of a `string` that is always a text, and of
/// texts of ASCII of which none is empty.
pub(in crate::kql) open spec fn finds_texts(q: Asked, left: Expr, ss: Seq<Text>) -> bool {
    &&& constant(q, left) matches Some(c) ==> read_constant(Type::Str, Type::Str, c) is None
    &&& texts_only(meaning::value(q, left))
    &&& are_plain(ss)
}

/// The values of a chain, in their order.
pub(in crate::kql) open spec fn parts_of(e: Expr) -> Seq<Expr> {
    match e.says {
        Says::Chain(first, rest) => seq![*first] + rest@.map_values(|one: (Sign, Expr)| one.1),
        _ => Seq::empty(),
    }
}

/// The signs between them.
pub(in crate::kql) open spec fn signs_of(e: Expr) -> Seq<Sign> {
    match e.says {
        Says::Chain(_, rest) => rest@.map_values(|one: (Sign, Expr)| one.0),
        _ => Seq::empty(),
    }
}

/// The types that KQL gives them.
pub(in crate::kql) open spec fn types_of(q: Asked, e: Expr) -> Seq<Type> {
    parts_of(e).map_values(|one: Expr| type_of(q, one))
}

/// The same of an expression that is asked as a test: one that is no test by its shape is a
/// `bool`.
pub(in crate::kql) open spec fn holds(q: Asked, e: Expr) -> bool
    decreases e, 2nat,
{
    covered(q, e) && type_of(q, e) == Type::Bool
}

// ------------------------------------------------------------------ what a step promises
/// Whether whatever was at hand still is.
pub(in crate::kql) open spec fn keeps_hand(before: Kql, after: Kql) -> bool {
    forall|u: Asked| at_hand(hand(before), u) ==> #[trigger] at_hand(hand(after), u)
}

/// Whether what the tables of a query are read by stays as it was: its names, the catalogue
/// and what the parameters of a function stand for. More tables of `let`s may be made, if each
/// is what its `let` says.
pub(in crate::kql) open spec fn reads_alike(before: Kql, after: Kql) -> bool {
    &&& after.names == before.names
    &&& after.told == before.told
    &&& after.ordered == before.ordered
    &&& after.catalog == before.catalog
    &&& keeps_hand(before, after)
    &&& after.given@ == before.given@
}

/// Whether a walk goes on by what it went by, and has what it had of its limits' marks and
/// of the plans with a name, each in its place, with their names still apart.
pub(in crate::kql) open spec fn goes_on(before: Kql, after: Kql) -> bool {
    &&& after.s.follows() == before.s.follows()
    &&& extends(before.s.named(), after.s.named())
    &&& all_apart(before.s.named()) ==> all_apart(after.s.named())
    &&& after.s.large().len() >= before.s.large().len()
    &&& after.work >= before.work
    &&& reads_alike(before, after)
}

/// Whether what was at hand for one query, if it was, still is. A walk that reads a body in
/// an expression may make a table of a `let`, which is right only for a query whose body is
/// covered: so the walks say this of each query that they say what they made of.
pub(in crate::kql) open spec fn hand_goes(u: Asked, before: Kql, after: Kql) -> bool {
    at_hand(hand(before), u) ==> at_hand(hand(after), u)
}

/// [`goes_on`], with what is at hand for this one query.
pub(in crate::kql) open spec fn goes_with(u: Asked, before: Kql, after: Kql) -> bool {
    &&& after.s.follows() == before.s.follows()
    &&& extends(before.s.named(), after.s.named())
    &&& all_apart(before.s.named()) ==> all_apart(after.s.named())
    &&& after.s.large().len() >= before.s.large().len()
    &&& after.work >= before.work
    &&& after.names == before.names
    &&& after.told == before.told
    &&& after.ordered == before.ordered
    &&& after.catalog == before.catalog
    &&& hand_goes(u, before, after)
    &&& after.given@ == before.given@
}

/// Whether a walk met no limit from here to there: no part was too large for a module
/// (`Session::too_large`), and not too much was made (`Kql::is_too_much`), after which the
/// query is one box.
pub(in crate::kql) open spec fn had_room(before: Kql, after: Kql) -> bool {
    after.s.large().len() == before.s.large().len() && after.work < super::MOST_WORK
}

/// The same of a walk that begins with the value of each parameter that the meaning has, in a
/// run that has the plans which the walk named: what it makes is then what the query means.
pub(in crate::kql) open spec fn ready(q: Asked, w: World, before: Kql, after: Kql) -> bool {
    &&& had_room(before, after)
    &&& given_holds(before.given@, q.given, moment(q, before.s.named()))
    &&& plans_said(after.s.named(), w)
}

/// A walk that is ready at its end is ready for each part of it.
pub(in crate::kql) proof fn lemma_ready_at(q: Asked, w: World, before: Kql, mid: Kql, after: Kql)
    requires
        ready(q, w, before, after),
        goes_with(unbound(q), before, mid),
        goes_with(unbound(q), mid, after),
    ensures
        ready(q, w, before, mid),
        ready(q, w, mid, after),
{
    lemma_fewer_plans(mid.s.named(), after.s.named(), w);
    lemma_given_later(before.given@, q.given, q, before.s.named(), mid.s.named());
}

/// What the walk of `*` promises, which is no value of the query's: the module's row.
pub(in crate::kql) open spec fn star_read(
    before: Kql,
    row0: Row,
    after: Kql,
    row1: Row,
    r: Expressed,
) -> bool {
    &&& goes_on(before, after)
    &&& row1 == row0
    &&& had_room(before, after) ==> (r matches Expressed::Value(t, ty) && ty == Type::Dyn && is_row(
        t,
    ))
}

/// The same once the walk has counted its depth and said where the row stands.
pub(in crate::kql) proof fn lemma_star_placed(
    k: Kql,
    deeper: Kql,
    row0: Row,
    done: Kql,
    after: Kql,
    row1: Row,
    read: Expressed,
    bare: Expressed,
    r: Expressed,
)
    requires
        star_read(deeper, row0, done, row1, read),
        deeper.s == k.s && deeper.work == k.work && reads_alike(k, deeper),
        goes_on(done, after),
        bare == read && after.s == done.s && after.work == done.work || after.s.large().len()
            > done.s.large().len(),
        bare matches Expressed::Value(t, ty) ==> (r matches Expressed::Value(u, uy) && uy == ty
            && dressed(u.formal(), t.formal())),
    ensures
        star_read(k, row0, after, row1, r),
{
    if had_room(k, after) {
        assert(had_room(deeper, done));
        let (t, u) = match (bare, r) {
            (Expressed::Value(t, _), Expressed::Value(u, _)) => (t, u),
            _ => arbitrary(),
        };
        reveal_strlit("at");
        reveal_strlit("via");
        reveal_strlit("written");
        reveal_strlit("row");
        assert(get(u.formal(), "row"@) == get(t.formal(), "row"@));
        assert forall|x: means_as::Term| #[trigger] says_term(u.formal(), x) implies x
            == means_as::Term::Row by {
            lemma_dressed_term(u.formal(), t.formal(), x);
        }
    }
}

/// What a search of the row promises, whatever the terms are of.
pub(in crate::kql) open spec fn tells_starred(
    before: Kql,
    op: Text,
    left: (Term, Type),
    right: (Term, Type),
    r: Expressed,
) -> bool {
    text_operator(op) matches Some((looked, cs, negated)) ==> is_row(left.0) ==> exists|how: TextOp|

        looks(how, looked, cs) && #[trigger] row_says(
            before.s.follows().says().rows,
            how,
            op,
            left.0,
            right,
            test_in(r),
        )
}

/// The same of the operator that the walk took.
pub(in crate::kql) proof fn lemma_starred(
    before: Kql,
    how: TextOp,
    op: Text,
    left: (Term, Type),
    right: (Term, Type),
    r: Predicate,
)
    requires
        is_row(left.0) ==> row_says(before.s.follows().says().rows, how, op, left.0, right, r),
        text_operator(op) matches Some((looked, cs, negated)) ==> looks(how, looked, cs),
    ensures
        tells_starred(before, op, left, right, Expressed::Test(r)),
{
    assert(test_in(Expressed::Test(r)) == r);
}

/// Nothing is claimed of a search of a row that the lowering asks column by column.
pub(in crate::kql) proof fn lemma_star_apart(k: Kql, row: Row, of: Expr)
    requires
        of.says matches Says::Compare(_, left, _) && left.says is Star,
        !is_told_row(known(row.columns@), row.open),
    ensures
        forall|q: Asked| #[trigger] asked(k, row, q) ==> !covered(q, of),
{
    reveal(searches_row);
}

/// `* has "x"`: the walk of both sides and of the comparison is the search of the row.
proof fn lemma_sides_starred(
    k3: Kql,
    k2: Kql,
    q: Asked,
    w: World,
    at: Scope,
    of: Expr,
    left: (Term, Type),
    right: (Term, Type),
    r: Expressed,
)
    requires
        asks(q, w, at),
        q.rows == k3.s.follows().says().rows,
        of.says matches Says::Compare(op, l, h) && l.says is Star && searches_row(q, op@, *h)
            && means(Expressed::Value(right.0, right.1), q, w, at, *h) && tells_searched(
            k3,
            k2,
            op@,
            left,
            right,
            r,
        ) && tells_starred(k3, op@, left, right, r),
        is_row(left.0),
    ensures
        means(r, q, w, at, of),
{
    reveal(searches_row);
    let (op, l, h) = match of.says {
        Says::Compare(op, l, h) => (op, l, h),
        _ => arbitrary(),
    };
    let s = match constant(q, *h) {
        Some(Value::Str(s)) => s,
        _ => arbitrary(),
    };
    let (looked, cs, negated) = text_operator(op@)->0;
    let how = choose|how: TextOp|
        looks(how, looked, cs) && #[trigger] row_says(
            k3.s.follows().says().rows,
            how,
            op@,
            left.0,
            right,
            test_in(r),
        );
    assert(needle(w, right.0, at, s));
    lemma_row_says(q.rows, how, op@, left.0, right, test_in(r), q, w, at, s);
    assert(is_test(of));
    assert(meaning::test(q, of) == meaning::texts::star(
        q,
        op@,
        meaning::value(q, *h),
        type_of(q, *h),
        constant(q, *h),
    ));
}

/// Whether what was made is what the query means by an expression: a value has its type and
/// comes to its outcomes, and is a constant just where the query settles it; a test comes to
/// its truth values.
pub(in crate::kql) open spec fn means(
    r: Expressed,
    q: Asked,
    w: World,
    at: Scope,
    of: Expr,
) -> bool {
    match r {
        Expressed::Value(t, ty) => {
            &&& worth_any(w, t, at, meaning::value(q, of))
            &&& is_valued(t, ty, q, of)
        },
        Expressed::Test(p) => gives_test(q, of) && may_be(w, p, at, test_may(q, of)),
    }
}

/// Whether an expression may be made a test: one that is one by its shape, or a `bool` that
/// the query does not settle.
pub(in crate::kql) open spec fn gives_test(q: Asked, of: Expr) -> bool {
    is_test(of) || (type_of(q, of) == Type::Bool && constant(q, of) is None)
}

/// What such a test comes to: every truth value that the expression's value may be.
pub(in crate::kql) open spec fn test_may(q: Asked, of: Expr) -> May {
    if is_test(of) {
        meaning::test(q, of)
    } else {
        truths(meaning::value(q, of))
    }
}

/// The truth values that these outcomes hold.
pub(in crate::kql) open spec fn truths(may: Comes) -> May {
    |t: Fate<Truth>| may(as_value(t))
}

/// What a term says of itself beside what it comes to.
pub(in crate::kql) open spec fn is_valued(
    t: crate::form::Term,
    ty: Type,
    q: Asked,
    of: Expr,
) -> bool {
    &&& ty == type_of(q, of)
    &&& get(t.formal(), "row"@) is None
    &&& constant_in(t) == constant(q, of)
    &&& is_counted(t)
    &&& get(t.formal(), "const"@) is Some ==> constant(q, of) is Some
}

/// What each step of the walk promises of the expression it reads: where the walk had room,
/// what it made is what the query means.
pub(in crate::kql) open spec fn walks(
    before: Kql,
    row0: Row,
    after: Kql,
    row1: Row,
    of: Expr,
    r: Expressed,
) -> bool {
    forall|q: Asked, w: World, at: Scope|
        #![trigger asked(before, row0, q), asks(q, w, at)]
        asked(before, row0, q) && asks(q, w, at) && covered(q, of) ==> {
            &&& goes_with(unbound(q), before, after)
            &&& row1 == row0
            &&& ready(q, w, before, after) ==> means(r, q, w, at, of)
        }
}

/// Whether a row has no column and is of nothing: what a `let` reads.
pub(in crate::kql) open spec fn is_nothing(row: Row) -> bool {
    row.columns@.len() == 0 && !row.open && row.side is None && row.search is None
        && row.aggregates is None && row.stands is None
}

/// What the walk of a `let`'s value promises: what [`walks`] does, of a row of nothing.
pub(in crate::kql) open spec fn walks_let(before: Kql, after: Kql, of: Expr, r: Expressed) -> bool {
    forall|q: Asked, w: World, at: Scope|
        #![trigger asks(q, w, at), covered(q, of)]
        q.rows == before.s.follows().says().rows && q.columns.len() == 0 && !q.open && q.stored
            == Map::<Text, Text>::empty() && q.group is None && given_values(before.given@, q.given)
            && at_hand(hand(before), unbound(q)) && asks(q, w, at) && covered(q, of) ==> goes_with(
            unbound(q),
            before,
            after,
        ) && (ready(q, w, before, after) ==> means(r, q, w, at, of))
}

/// Whether a term is one that no other step takes for the whole row.
pub(in crate::kql) open spec fn is_part(r: Expressed) -> bool {
    r matches Expressed::Value(t, _) ==> plainly(t.formal())
}

} // verus!

verus! {

// ------------------------------------------------------------------ the same of terms and tests
/// [`walks`] of a step that gives a term and its type.
pub(in crate::kql) open spec fn walks_term(
    before: Kql,
    row0: Row,
    after: Kql,
    row1: Row,
    of: Expr,
    r: (Term, Type),
) -> bool {
    walks(before, row0, after, row1, of, Expressed::Value(r.0, r.1))
}

/// The same of a step that gives a predicate.
pub(in crate::kql) open spec fn walks_test(
    before: Kql,
    row0: Row,
    after: Kql,
    row1: Row,
    of: Expr,
    r: Predicate,
) -> bool {
    forall|q: Asked, w: World, at: Scope|
        #![trigger asked(before, row0, q), asks(q, w, at)]
        asked(before, row0, q) && asks(q, w, at) && holds(q, of) ==> {
            &&& goes_with(unbound(q), before, after)
            &&& row1 == row0
            &&& ready(q, w, before, after) ==> may_be(w, r, at, meaning::test(q, of))
        }
}

/// The same of the tests of several expressions.
pub(in crate::kql) open spec fn walks_each(
    before: Kql,
    row0: Row,
    after: Kql,
    row1: Row,
    of: Seq<Expr>,
    r: Seq<Predicate>,
) -> bool {
    &&& r.len() == of.len()
    &&& forall|q: Asked, w: World, at: Scope|
        #![trigger asked(before, row0, q), asks(q, w, at)]
        asked(before, row0, q) && asks(q, w, at) && (forall|i: int|
            0 <= i < of.len() ==> holds(q, #[trigger] of[i])) ==> {
            &&& goes_with(unbound(q), before, after)
            &&& row1 == row0
            &&& ready(q, w, before, after) ==> forall|i: int|
                0 <= i < of.len() ==> may_be(w, #[trigger] r[i], at, meaning::test(q, of[i]))
        }
}

/// What a comparison of two terms promises, whatever the terms are of.
pub(in crate::kql) open spec fn tells_compared(
    before: Kql,
    after: Kql,
    op: Text,
    left: (Term, Type),
    right: (Term, Type),
    r: Expressed,
) -> bool {
    &&& goes_on(before, after)
    &&& relation_of(op) is Some && get(left.0.formal(), "row"@) is None && !(left.1 == Type::Str
        && right.1 == Type::Real) ==> {
        &&& after == before
        &&& r is Test
        &&& forall|q: Asked, w: World, at: Scope, a: Comes, b: Comes|
            #![trigger asks(q, w, at), worth_any(w, left.0, at, a), worth_any(w, right.0, at, b)]
            q.rows == before.s.follows().says().rows && asks(q, w, at) && worth_any(
                w,
                left.0,
                at,
                a,
            ) && worth_any(w, right.0, at, b) && said_of2(
                q,
                op,
                a,
                left.1,
                b,
                right.1,
                left.0,
                right.0,
            ) ==> may_be(
                w,
                test_in(r),
                at,
                compared_sides(
                    q,
                    op,
                    a,
                    left.1,
                    constant_in(left.0),
                    b,
                    right.1,
                    constant_in(right.0),
                ),
            )
    }
}

/// What a test by an operator of texts promises, whatever the terms are of.
pub(in crate::kql) open spec fn tells_searched(
    before: Kql,
    after: Kql,
    op: Text,
    left: (Term, Type),
    right: (Term, Type),
    r: Expressed,
) -> bool {
    &&& op == "matches regex"@ ==> r is Test && (right.1 == Type::Str ==> pattern_says(
        before.s.follows().says().rows,
        left,
        right.0,
        test_in(r),
    ))
    &&& text_operator(op) matches Some((looked, cs, negated)) ==> {
        &&& r is Test
        &&& negated == negated_as(op)
        &&& exists|how: TextOp|
            looks(how, looked, cs) && #[trigger] text_says(
                before.s.follows().says().rows,
                how,
                op,
                left,
                right,
                test_in(r),
            )
    }
}

/// What a test of a range promises, whatever the terms are of ([`super::compared::between`]).
pub(in crate::kql) open spec fn tells_ranged(
    rows: RowsSay,
    op: Text,
    x: (Term, Type),
    low: (Term, Type),
    high: (Term, Type),
    r: Predicate,
) -> bool {
    op == "between"@ || op == "!between"@ ==> forall|
        q: Asked,
        w: World,
        at: Scope,
        a: Comes,
        lo: Comes,
        hi: Comes,
    |
        #![trigger asks(q, w, at), worth_any(w, x.0, at, a), worth_any(w, low.0, at, lo), worth_any(w, high.0, at, hi)]
        q.rows == rows && asks(q, w, at) && worth_any(w, x.0, at, a) && worth_any(w, low.0, at, lo)
            && worth_any(w, high.0, at, hi) && !(high.1 == Type::Span && (x.1 == Type::Time || low.1
            == Type::Time)) && said_of2(q, ">="@, a, x.1, lo, low.1, x.0, low.0) && said_of2(
            q,
            "<="@,
            a,
            x.1,
            hi,
            high.1,
            x.0,
            high.0,
        ) ==> may_be(
            w,
            r,
            at,
            between_may(
                q,
                op,
                a,
                x.1,
                constant_in(x.0),
                lo,
                low.1,
                constant_in(low.0),
                hi,
                high.1,
                constant_in(high.0),
            ),
        )
}

/// The term of what is a value.
pub(in crate::kql) open spec fn term_in(r: Expressed) -> Term {
    match r {
        Expressed::Value(t, _) => t,
        _ => arbitrary(),
    }
}

/// The predicate of what is a test.
pub(in crate::kql) open spec fn test_in(r: Expressed) -> Predicate {
    match r {
        Expressed::Test(p) => p,
        _ => arbitrary(),
    }
}

/// Whether a term is a predicate as a value.
pub(in crate::kql) open spec fn is_bool_of(t: Term, p: Predicate) -> bool {
    &&& get(t.formal(), "const"@) is None
    &&& get(t.formal(), "row"@) is None
    &&& forall|x: means_as::Term| #[trigger]
        says_term(t.formal(), x) ==> (x matches means_as::Term::Bool(o) && says(p.formal(), *o))
}

/// Whether a term is a column of the row, or of a side of it.
pub(in crate::kql) open spec fn is_column(t: Term, name: Text, side: Option<&'static str>) -> bool {
    &&& get(t.formal(), "const"@) is None
    &&& get(t.formal(), "row"@) is None
    &&& side is None ==> forall|x: means_as::Term| #[trigger]
        says_term(t.formal(), x) ==> x == means_as::Term::Field(name, None)
}

/// What a term is as one of another type ([`super::convert::converted`]).
pub(in crate::kql) open spec fn is_converted(
    rows: RowsSay,
    term: Term,
    from: Type,
    to: Type,
    r: Term,
) -> bool {
    &&& plainly(r.formal())
    &&& from == to ==> r == term
    &&& forall|q: Asked, w: World, at: Scope, may: Comes|
        #![trigger asks(q, w, at), worth_any(w, term, at, may)]
        q.rows == rows && asks(q, w, at) && worth_any(w, term, at, may) ==> worth_any(
            w,
            r,
            at,
            as_written(converted(q, may, from, to), from, to, constant_in(term)),
        )
}

// ------------------------------------------------------------------ the steps
/// A constant that the query settles is what the expression comes to.
pub(in crate::kql) proof fn lemma_settled_value(q: Asked, e: Expr)
    requires
        covered(q, e),
        constant(q, e) is Some,
    ensures
        meaning::value(q, e) == just(constant(q, e)->0),
        !is_test(e),
    decreases e,
{
    if let Says::Minus(of) = e.says {
        lemma_settled_value(q, *of);
        lemma_negated_constant(constant(q, *of)->0, constant(q, e)->0, type_of(q, *of));
    }
    if let Says::Dynamic(c) = e.says {
        lemma_not_revived(constant(q, e)->0);
    }
    if let Says::Name(name) = e.says {
        if let Stands::Let(one) = name.stands {
            if let Of::Value(value) = one.of {
                assert(constant(q, e) == constant(outside(q), value));
                assert(meaning::value(q, e) == meaning::value(outside(q), value));
                lemma_settled_value(inside(q), value);
            }
        }
    }
}

/// A value that KQL's reader of JSON leaves as it is comes to itself.
proof fn lemma_not_revived(v: Value)
    requires
        revived(v) == v,
    ensures
        either_revived(just(v)) == just(v),
{
    assert forall|f: Fate<Value>| either_revived(just(v))(f) == #[trigger] just(v)(f) by {}
    assert(either_revived(just(v)) =~= just(v));
}

/// Of a test by its shape nothing is settled, and it is a `bool`.
proof fn lemma_test_settles_nothing(q: Asked, e: Expr)
    requires
        is_test(e),
    ensures
        constant(q, e) is None,
        type_of(q, e) == Type::Bool,
{
}

/// What an expression made is, as a term.
pub(in crate::kql) proof fn lemma_as_term(
    k: Kql,
    row0: Row,
    after: Kql,
    row1: Row,
    of: Expr,
    was: Expressed,
    r: (Term, Type),
)
    requires
        walks(k, row0, after, row1, of, was),
        was matches Expressed::Value(t, ty) ==> r == (t, ty),
        was matches Expressed::Test(p) ==> is_bool_of(r.0, p) && r.1 == Type::Bool,
    ensures
        walks_term(k, row0, after, row1, of, r),
{
    if let Expressed::Test(p) = was {
        assert forall|q: Asked, w: World, at: Scope|
            #![trigger asked(k, row0, q), asks(q, w, at)]
            asked(k, row0, q) && asks(q, w, at) && covered(q, of) && ready(
                q,
                w,
                k,
                after,
            ) implies means(Expressed::Value(r.0, r.1), q, w, at, of) by {
            assert(means(was, q, w, at, of));
            if is_test(of) {
                lemma_test_settles_nothing(q, of);
            }
            assert forall|x: means_as::Term| #[trigger] says_term(r.0.formal(), x) implies comes(
                w,
                x,
                at,
                meaning::value(q, of),
            ) by {
                let o = match x {
                    means_as::Term::Bool(o) => o,
                    _ => arbitrary(),
                };
                lemma_bool_comes(w, *o, at, test_may(q, of));
                let (told, more) = (told_value(test_may(q, of)), meaning::value(q, of));
                assert forall|f: Fate<Value>| #[trigger] told(f) implies more(f) by {}
                lemma_wider_worth(w, x, at, told, more);
            }
        }
    }
}

/// What an expression made is, as a predicate.
pub(in crate::kql) proof fn lemma_as_test(
    k: Kql,
    row0: Row,
    after: Kql,
    row1: Row,
    of: Expr,
    was: Expressed,
    whole: Option<Term>,
    bare: Predicate,
    r: Predicate,
)
    requires
        walks(k, row0, after, row1, of, was),
        dressed(r.formal(), bare.formal()),
        was matches Expressed::Test(p) ==> bare == p,
        was matches Expressed::Value(t, ty) ==> (whole matches Some(u) && is_converted(
            after.s.follows().says().rows,
            t,
            ty,
            Type::Bool,
            u,
        ) && is_truth_of(bare, u)),
    ensures
        walks_test(k, row0, after, row1, of, r),
{
    assert forall|q: Asked, w: World, at: Scope|
        #![trigger asked(k, row0, q), asks(q, w, at)]
        asked(k, row0, q) && asks(q, w, at) && holds(q, of) && ready(q, w, k, after) implies may_be(
        w,
        r,
        at,
        meaning::test(q, of),
    ) by {
        assert(means(was, q, w, at, of));
        if let Expressed::Value(t, ty) = was {
            let u = whole->0;
            let v = meaning::value(q, of);
            assert(worth_any(
                w,
                u,
                at,
                as_written(converted(q, v, ty, Type::Bool), ty, Type::Bool, constant_in(t)),
            ));
            if constant(q, of) is Some {
                lemma_settled_value(q, of);
            }
            lemma_truth_of_value(
                q,
                w,
                at,
                of,
                u,
                bare,
                as_written(v, Type::Bool, Type::Bool, constant(q, of)),
            );
        } else if !is_test(of) {
            lemma_truths_again(q, of);
            lemma_wider_may_be(w, bare, at, test_may(q, of), meaning::test(q, of));
        }
        lemma_dressed_may(w, r, bare, at, meaning::test(q, of));
    }
}

/// The truth values that a `bool` holds are what it comes to as a test.
proof fn lemma_truths_again(q: Asked, of: Expr)
    requires
        type_of(q, of) == Type::Bool,
        !is_test(of),
    ensures
        forall|t: Fate<Truth>| #[trigger] test_may(q, of)(t) ==> meaning::test(q, of)(t),
{
    broadcast use lemma_truth_again;

    let more = meaning::test(q, of);
    let v = meaning::value(q, of);
    assert forall|t: Fate<Truth>| #[trigger] test_may(q, of)(t) implies more(t) by {
        assert(v(as_value(t)));
        assert(as_truth(as_value(t)) == t);
    }
}

/// Whether a predicate is the truth of a term.
pub(in crate::kql) open spec fn is_truth_of(p: Predicate, t: Term) -> bool {
    forall|x: means_as::Predicate| #[trigger]
        says(p.formal(), x) ==> (x matches means_as::Predicate::Truth(y) && says_term(
            t.formal(),
            y,
        ))
}

/// The truth of a `bool` that is what an expression means is what its test means.
proof fn lemma_truth_of_value(
    q: Asked,
    w: World,
    at: Scope,
    of: Expr,
    t: Term,
    p: Predicate,
    may: Comes,
)
    requires
        worth_any(w, t, at, may),
        is_truth_of(p, t),
        type_of(q, of) == Type::Bool,
        forall|f: Fate<Value>| #[trigger] may(f) ==> meaning::value(q, of)(f),
    ensures
        may_be(w, p, at, meaning::test(q, of)),
{
    broadcast use lemma_truth_again;

    let told = meaning::test(q, of);
    assert forall|x: means_as::Predicate| #[trigger] says(p.formal(), x) implies comes_to(
        w,
        x,
        at,
        told,
    ) by {
        let y = match x {
            means_as::Predicate::Truth(y) => y,
            _ => arbitrary(),
        };
        lemma_truth_of_comes(w, y, at, may);
        assert forall|t: Fate<Truth>| #[trigger] told_truth(may)(t) implies told(t) by {
            let f = choose|f: Fate<Value>| #[trigger] may(f) && t == as_truth(f);
            assert(meaning::value(q, of)(f));
            if is_test(of) {
                let s = choose|s: Fate<Truth>| #[trigger]
                    meaning::shaped(q, of)(s) && f == as_value(s);
                assert(as_truth(as_value(s)) == s);
            }
        }
        lemma_wider(w, x, at, told_truth(may), told);
    }
}

/// Where an expression is says nothing of what it means.
pub(in crate::kql) proof fn lemma_placed(
    k: Kql,
    row0: Row,
    after: Kql,
    row1: Row,
    of: Expr,
    bare: Expressed,
    r: Expressed,
)
    requires
        walks(k, row0, after, row1, of, bare),
        r is Test == bare is Test,
        bare matches Expressed::Value(t, ty) ==> (r matches Expressed::Value(u, uy) && uy == ty
            && dressed(u.formal(), t.formal()) && u.const_member() == t.const_member()),
        bare matches Expressed::Test(p) ==> (r matches Expressed::Test(o) && dressed(
            o.formal(),
            p.formal(),
        )),
    ensures
        walks(k, row0, after, row1, of, r),
{
    assert forall|q: Asked, w: World, at: Scope|
        #![trigger asked(k, row0, q), asks(q, w, at)]
        asked(k, row0, q) && asks(q, w, at) && covered(q, of) && ready(
            q,
            w,
            k,
            after,
        ) implies means(r, q, w, at, of) by {
        assert(means(bare, q, w, at, of));
        match bare {
            Expressed::Value(t, ty) => {
                let u = term_in(r);
                reveal_strlit("at");
                reveal_strlit("via");
                reveal_strlit("written");
                reveal_strlit("row");
                reveal_strlit("const");
                reveal_strlit("type");
                reveal(opentide_semantics::form::constant);
                assert(get(u.formal(), "const"@) == get(t.formal(), "const"@));
                assert(get(u.formal(), "type"@) == get(t.formal(), "type"@));
                assert(get(u.formal(), "row"@) == get(t.formal(), "row"@));
                assert forall|x: means_as::Term| #[trigger] says_term(u.formal(), x) implies comes(
                    w,
                    x,
                    at,
                    meaning::value(q, of),
                ) by {
                    lemma_dressed_term(u.formal(), t.formal(), x);
                }
            },
            Expressed::Test(p) => {
                lemma_dressed_may(w, test_in(r), p, at, test_may(q, of));
            },
        }
    }
}

/// How deep a walk is says nothing of what it reads, and what was too large is a mark.
pub(in crate::kql) proof fn lemma_level(
    k: Kql,
    deeper: Kql,
    row0: Row,
    done: Kql,
    after: Kql,
    row1: Row,
    of: Expr,
    read: Expressed,
    r: Expressed,
)
    requires
        walks(deeper, row0, done, row1, of, read),
        deeper.s == k.s && deeper.work == k.work && reads_alike(k, deeper),
        goes_on(done, after),
        r == read && after.s == done.s && after.work == done.work || after.s.large().len()
            > done.s.large().len(),
    ensures
        walks(k, row0, after, row1, of, r),
{
    assert forall|q: Asked, w: World, at: Scope|
        #![trigger asked(k, row0, q), asks(q, w, at)]
        asked(k, row0, q) && asks(q, w, at) && covered(q, of) implies goes_with(
        unbound(q),
        k,
        after,
    ) && row1 == row0 && (ready(q, w, k, after) ==> means(r, q, w, at, of)) by {
        assert(asked(deeper, row0, q));
    }
}

/// A literal is its value.
pub(in crate::kql) proof fn lemma_literal(k: Kql, row: Row, of: Expr, t: Term, ty: Type)
    requires
        of.says matches Says::Literal(literal) && literal.value matches Some((c, said)) && said
            == ty && is_constant(t, c),
    ensures
        walks(k, row, k, row, of, Expressed::Value(t, ty)),
{
    let literal = match of.says {
        Says::Literal(literal) => literal,
        _ => arbitrary(),
    };
    let c = (literal.value->0).0;
    assert forall|q: Asked, w: World, at: Scope|
        #![trigger asked(k, row, q), asks(q, w, at)]
        asked(k, row, q) && asks(q, w, at) && covered(q, of) implies means(
        Expressed::Value(t, ty),
        q,
        w,
        at,
        of,
    ) by {
        let v = value_in(c)->0;
        assert(written(c) == Some(v));
        assert forall|x: means_as::Term| #[trigger] says_term(t.formal(), x) implies comes(
            w,
            x,
            at,
            just(v),
        ) by {
            let u = match x {
                means_as::Term::Const(u) => u,
                _ => arbitrary(),
            };
            lemma_constant_is(c, u);
            lemma_plain_comes(w, x, at);
        }
        assert(constant_in(t) == Some(v));
    }
}

/// A `dynamic(…)` is the JSON that it holds.
pub(in crate::kql) proof fn lemma_dynamic(k: Kql, row: Row, of: Expr, t: Term)
    requires
        of.says matches Says::Dynamic(c) && {
            &&& get(t.formal(), "row"@) is None
            &&& get(t.formal(), "const"@) == Some(c.says().0)
            &&& c.says().1 is None ==> get(t.formal(), "type"@) is None
            &&& forall|x: means_as::Term| #[trigger]
                says_term(t.formal(), x) ==> (x matches means_as::Term::Const(v) && constant_says(
                    c.says(),
                    v,
                ))
        },
    ensures
        walks(k, row, k, row, of, Expressed::Value(t, Type::Dyn)),
{
    let c = match of.says {
        Says::Dynamic(c) => c,
        _ => arbitrary(),
    };
    assert forall|q: Asked, w: World, at: Scope|
        #![trigger asked(k, row, q), asks(q, w, at)]
        asked(k, row, q) && asks(q, w, at) && covered(q, of) implies means(
        Expressed::Value(t, Type::Dyn),
        q,
        w,
        at,
        of,
    ) by {
        let v = written(c)->0;
        lemma_settled_value(q, of);
        assert forall|x: means_as::Term| #[trigger] says_term(t.formal(), x) implies comes(
            w,
            x,
            at,
            just(v),
        ) by {
            lemma_plain_comes(w, x, at);
        }
        assert(constant_in(t) == Some(v)) by {
            reveal(form::constant);
        }
    }
}

/// Whether a term writes a constant and nothing else.
pub(in crate::kql) open spec fn is_constant(t: Term, c: Constant) -> bool {
    &&& get(t.formal(), "row"@) is None
    &&& get(t.formal(), "const"@) is Some
    &&& value_in(c) is Some ==> constant_in(t) == value_in(c) && is_counted(t)
    &&& forall|x: means_as::Term| #[trigger]
        says_term(t.formal(), x) ==> (x matches means_as::Term::Const(v) && constant_says(
            c.says(),
            v,
        ))
}

/// Whether a term is a column of the row, or of a side of it, as the row has it.
pub(in crate::kql) open spec fn is_held(t: Term, name: Text, side: Option<&'static str>) -> bool {
    &&& get(t.formal(), "const"@) is None
    &&& get(t.formal(), "row"@) is None
    &&& side is None ==> forall|x: means_as::Term| #[trigger]
        says_term(t.formal(), x) ==> x == means_as::Term::Held(name, None)
}

/// A name of a column of a loose type may be read as the row has it: what it holds is one of
/// the things that it may come to.
pub(in crate::kql) proof fn lemma_named_held(k: Kql, row: Row, of: Expr, r: Expressed)
    requires
        of.says matches Says::Name(name) && (found(known(row.columns@), name.text@) matches Some(ty)
            && loose(ty) && (r matches Expressed::Value(t, got) && got == ty && is_held(
            t,
            name.text@,
            row.side,
        ))),
    ensures
        walks(k, row, k, row, of, r),
{
    let name = match of.says {
        Says::Name(name) => name,
        _ => arbitrary(),
    };
    assert forall|q: Asked, w: World, at: Scope|
        #![trigger asked(k, row, q), asks(q, w, at)]
        asked(k, row, q) && asks(q, w, at) && covered(q, of) implies goes_on(k, k) && means(
        r,
        q,
        w,
        at,
        of,
    ) by {
        let ty = found(q.columns, name.text@)->0;
        let t = term_in(r);
        let held = column(Value::Map(q.row), name.text@);
        assert(kept_as(q.stored, name.text@) == name.text@);
        assert(meaning::value(q, of) == meaning::read(q, name.text@, ty));
        let may = meaning::value(q, of);
        assert forall|x: means_as::Term| #[trigger] says_term(t.formal(), x) implies comes(
            w,
            x,
            at,
            may,
        ) by {
            assert(x == means_as::Term::Held(name.text@, None));
            assert(may(Ok::<Value, Stop>(held))) by {
                assert(just(held)(Ok::<Value, Stop>(held)));
                assert(reading(held, false, held));
            }
            reveal(comes);
            assert forall|here: Scope| #[trigger] crate::told::alike(here, at) implies may(
                term(w, x, here),
            ) by {
                broadcast use opentide_semantics::spelled::lemma_held;

            }
        }
    }
}

/// A name of a column is what the row has there.
pub(in crate::kql) proof fn lemma_named(k: Kql, row: Row, after: Kql, of: Expr, r: Expressed)
    requires
        of.says matches Says::Name(name) && (found(known(row.columns@), name.text@) matches Some(ty)
            && after == k && (r matches Expressed::Value(t, got) && got == ty && is_column(
            t,
            name.text@,
            row.side,
        ))),
    ensures
        walks(k, row, after, row, of, r),
{
    let name = match of.says {
        Says::Name(name) => name,
        _ => arbitrary(),
    };
    assert forall|q: Asked, w: World, at: Scope|
        #![trigger asked(k, row, q), asks(q, w, at)]
        asked(k, row, q) && asks(q, w, at) && covered(q, of) implies goes_with(unbound(q), k, after)
        && means(r, q, w, at, of) by {
        let ty = found(q.columns, name.text@)->0;
        let t = term_in(r);
        let held = column(Value::Map(q.row), name.text@);
        assert(kept_as(q.stored, name.text@) == name.text@);
        assert(meaning::value(q, of) == meaning::read(q, name.text@, ty));
        let may = meaning::value(q, of);
        assert forall|x: means_as::Term| #[trigger] says_term(t.formal(), x) implies comes(
            w,
            x,
            at,
            may,
        ) by {
            assert(x == means_as::Term::Field(name.text@, None));
            lemma_plain_comes(w, x, at);
            assert(may(Ok::<Value, Stop>(one(held)))) by {
                if loose(ty) {
                    assert(just(held)(Ok::<Value, Stop>(held)));
                    assert(reading(held, false, one(held)));
                }
            }
            lemma_wider_worth(w, x, at, just(one(held)), may);
        }
    }
}

/// What is said of each part is said of what the module's list of them reads as.
proof fn lemma_parts_come(
    q: Asked,
    w: World,
    at: Scope,
    of: Expr,
    es: Seq<Expr>,
    parts: Seq<Predicate>,
    ps: Seq<means_as::Predicate>,
)
    requires
        match of.says {
            Says::All(has) | Says::Any(has) => es == has@,
            _ => false,
        },
        parts.len() == es.len(),
        each_says(parts, ps),
        forall|i: int|
            0 <= i < es.len() ==> may_be(w, #[trigger] parts[i], at, meaning::test(q, es[i])),
    ensures
        ps.len() == meaning::tests(q, of).len(),
        forall|i: int|
            0 <= i < ps.len() ==> comes_to(w, #[trigger] ps[i], at, meaning::tests(q, of)[i]),
{
    assert forall|i: int| 0 <= i < ps.len() implies comes_to(
        w,
        #[trigger] ps[i],
        at,
        meaning::tests(q, of)[i],
    ) by {
        assert(says(parts[i].formal(), ps[i]));
        assert(may_be(w, parts[i], at, meaning::test(q, es[i])));
        assert(meaning::tests(q, of)[i] == meaning::test(q, es[i]));
    }
}

/// `and` is all of its parts' tests.
pub(in crate::kql) proof fn lemma_every(
    k: Kql,
    row0: Row,
    after: Kql,
    row1: Row,
    of: Expr,
    parts: Seq<Predicate>,
    r: Predicate,
)
    requires
        of.says matches Says::All(es) && walks_each(k, row0, after, row1, es@, parts),
        forall|p: means_as::Predicate| #[trigger]
            says(r.formal(), p) ==> (p matches means_as::Predicate::All(ps) && each_says(
                parts,
                ps,
            )),
    ensures
        walks(k, row0, after, row1, of, Expressed::Test(r)),
{
    let es = match of.says {
        Says::All(es) => es,
        _ => arbitrary(),
    };
    assert forall|q: Asked, w: World, at: Scope|
        #![trigger asked(k, row0, q), asks(q, w, at)]
        asked(k, row0, q) && asks(q, w, at) && covered(q, of) implies goes_with(
        unbound(q),
        k,
        after,
    ) && row1 == row0 && (ready(q, w, k, after) ==> means(Expressed::Test(r), q, w, at, of)) by {
        if ready(q, w, k, after) {
            let may = meaning::tests(q, of);
            assert(meaning::test(q, of) == all_of(may));
            assert forall|p: means_as::Predicate| #[trigger] says(r.formal(), p) implies comes_to(
                w,
                p,
                at,
                all_of(may),
            ) by {
                let ps = match p {
                    means_as::Predicate::All(ps) => ps,
                    _ => arbitrary(),
                };
                lemma_parts_come(q, w, at, of, es@, parts, ps);
                lemma_all_comes(w, ps, at, may);
            }
        }
    }
}

/// `or` is any of its parts' tests.
pub(in crate::kql) proof fn lemma_some(
    k: Kql,
    row0: Row,
    after: Kql,
    row1: Row,
    of: Expr,
    parts: Seq<Predicate>,
    r: Predicate,
)
    requires
        of.says matches Says::Any(es) && walks_each(k, row0, after, row1, es@, parts),
        forall|p: means_as::Predicate| #[trigger]
            says(r.formal(), p) ==> (p matches means_as::Predicate::Any(ps) && each_says(
                parts,
                ps,
            )),
    ensures
        walks(k, row0, after, row1, of, Expressed::Test(r)),
{
    let es = match of.says {
        Says::Any(es) => es,
        _ => arbitrary(),
    };
    assert forall|q: Asked, w: World, at: Scope|
        #![trigger asked(k, row0, q), asks(q, w, at)]
        asked(k, row0, q) && asks(q, w, at) && covered(q, of) implies goes_with(
        unbound(q),
        k,
        after,
    ) && row1 == row0 && (ready(q, w, k, after) ==> means(Expressed::Test(r), q, w, at, of)) by {
        if ready(q, w, k, after) {
            let may = meaning::tests(q, of);
            assert(meaning::test(q, of) == any_of(may));
            assert forall|p: means_as::Predicate| #[trigger] says(r.formal(), p) implies comes_to(
                w,
                p,
                at,
                any_of(may),
            ) by {
                let ps = match p {
                    means_as::Predicate::Any(ps) => ps,
                    _ => arbitrary(),
                };
                lemma_parts_come(q, w, at, of, es@, parts, ps);
                lemma_any_comes(w, ps, at, may);
            }
        }
    }
}

/// `not` turns its argument's test.
pub(in crate::kql) proof fn lemma_negated(
    k: Kql,
    row0: Row,
    after: Kql,
    row1: Row,
    of: Expr,
    one: Expr,
    part: Predicate,
    r: Predicate,
)
    requires
        of.says matches Says::Not(call) && call.args@.len() > 0 && call.args@[0] == Argument::Of(
            one,
        ),
        walks_test(k, row0, after, row1, one, part),
        forall|p: means_as::Predicate| #[trigger]
            says(r.formal(), p) ==> (p matches means_as::Predicate::Not(o) && says(
                part.formal(),
                *o,
            )),
    ensures
        walks(k, row0, after, row1, of, Expressed::Test(r)),
{
    assert forall|q: Asked, w: World, at: Scope|
        #![trigger asked(k, row0, q), asks(q, w, at)]
        asked(k, row0, q) && asks(q, w, at) && covered(q, of) implies goes_with(
        unbound(q),
        k,
        after,
    ) && row1 == row0 && (ready(q, w, k, after) ==> means(Expressed::Test(r), q, w, at, of)) by {
        assert(holds(q, one));
        if ready(q, w, k, after) {
            let may = meaning::test(q, one);
            assert forall|p: means_as::Predicate| #[trigger] says(r.formal(), p) implies comes_to(
                w,
                p,
                at,
                not_of(may),
            ) by {
                let o = match p {
                    means_as::Predicate::Not(o) => o,
                    _ => arbitrary(),
                };
                lemma_not_comes(w, *o, at, may);
            }
        }
    }
}

/// The tests of some expressions, and of one more.
pub(in crate::kql) proof fn lemma_one_more(
    k: Kql,
    row0: Row,
    k1: Kql,
    row1: Row,
    k2: Kql,
    row2: Row,
    of: Seq<Expr>,
    i: int,
    made: Seq<Predicate>,
    one: Predicate,
)
    requires
        0 <= i < of.len(),
        walks_each(k, row0, k1, row1, of.take(i), made),
        walks_test(k1, row1, k2, row2, of[i], one),
    ensures
        walks_each(k, row0, k2, row2, of.take(i + 1), made.push(one)),
{
    let more = of.take(i + 1);
    let all = made.push(one);
    assert forall|q: Asked, w: World, at: Scope|
        #![trigger asked(k, row0, q), asks(q, w, at)]
        asked(k, row0, q) && asks(q, w, at) && (forall|j: int|
            0 <= j < more.len() ==> holds(q, #[trigger] more[j])) implies goes_with(
        unbound(q),
        k,
        k2,
    ) && row2 == row0 && (ready(q, w, k, k2) ==> forall|j: int|
        0 <= j < more.len() ==> may_be(w, #[trigger] all[j], at, meaning::test(q, more[j]))) by {
        assert forall|j: int| 0 <= j < i implies holds(q, #[trigger] of.take(i)[j]) by {
            assert(more[j] == of.take(i)[j]);
        }
        assert(more[i] == of[i]);
        assert(asked(k1, row1, q));
        if ready(q, w, k, k2) {
            lemma_ready_at(q, w, k, k1, k2);
            assert forall|j: int| 0 <= j < more.len() implies may_be(
                w,
                #[trigger] all[j],
                at,
                meaning::test(q, more[j]),
            ) by {
                if j < i {
                    assert(all[j] == made[j]);
                    assert(more[j] == of.take(i)[j]);
                }
            }
        }
    }
}

/// The operators that compare values are none of texts.
pub(in crate::kql) proof fn lemma_no_text_operator(op: Text)
    requires
        relation_of(op) is Some,
    ensures
        op != "matches regex"@,
        text_operator(op) is None,
{
    letters!["==" "!=" "<>" "<" "<=" ">" ">=" "matches regex" "!contains" "!contains_cs" "!endswith" "!endswith_cs" "!has" "!has_cs" "!hasprefix" "!hasprefix_cs" "!hassuffix" "!hassuffix_cs" "!startswith" "!startswith_cs" "!~" ":" "=~" "contains" "contains_cs" "containscs" "endswith" "endswith_cs" "has" "has_cs" "hasprefix" "hasprefix_cs" "hassuffix" "hassuffix_cs" "letters_digits" "like" "likecs" "notcontains" "notcontainscs" "notlike" "notlikecs" "startswith" "startswith_cs"];
}

/// An operator of texts compares no values.
pub(in crate::kql) proof fn lemma_no_relation(op: Text)
    ensures
        text_operator(op) is Some ==> relation_of(op) is None && op != "matches regex"@,
        op == "matches regex"@ ==> relation_of(op) is None,
{
    if relation_of(op) is Some {
        lemma_no_text_operator(op);
    }
    letters!["matches regex" "!contains" "!contains_cs" "!endswith" "!endswith_cs" "!has" "!has_cs" "!hasprefix" "!hasprefix_cs" "!hassuffix" "!hassuffix_cs" "!startswith" "!startswith_cs" "!~" ":" "=~" "contains" "contains_cs" "containscs" "endswith" "endswith_cs" "has" "has_cs" "hasprefix" "hasprefix_cs" "hassuffix" "hassuffix_cs" "letters_digits" "like" "likecs" "notcontains" "notcontainscs" "notlike" "notlikecs" "startswith" "startswith_cs"];
}

/// What KQL says of a comparison by its two sides, when neither is `*` or guessed.
pub(in crate::kql) proof fn lemma_test_of_sides(q: Asked, of: Expr, op: Text, l: Expr, h: Expr)
    requires
        of.says matches Says::Compare(o, x, y) && o@ == op && *x == l && *y == h,
        !(l.says is Star),
        !(h.says is Star),
        !meaning::guessed(q, l),
        op != "matches regex"@,
        text_operator(op) is None,
    ensures
        equality(op) && type_of(q, l) == Type::Dyn && type_of(q, h) == Type::Dyn ==> meaning::test(
            q,
            of,
        ) == anything_said(),
        !(equality(op) && type_of(q, l) == Type::Dyn && type_of(q, h) == Type::Dyn)
            ==> meaning::test(q, of) == compared_sides(
            q,
            op,
            meaning::value(q, l),
            type_of(q, l),
            constant(q, l),
            meaning::value(q, h),
            type_of(q, h),
            constant(q, h),
        ),
{
    assert(meaning::test(q, of) == meaning::shaped(q, of));
}

/// What the proof covers is neither `*` nor guessed.
proof fn lemma_plain_side(q: Asked, e: Expr)
    requires
        covered(q, e),
    ensures
        !(e.says is Star),
        !meaning::guessed(q, e),
{
    if e.says is Chain {
        lemma_sure_after(q, e, signs_of(e).len());
        lemma_sure(q, parts_of(e)[0]);
    } else if let Says::Plus(of) = e.says {
        lemma_sure(q, *of);
    } else if let Says::Minus(of) = e.says {
        lemma_sure(q, *of);
    }
}

/// What the proof covers and has a known type has it for sure.
proof fn lemma_sure(q: Asked, e: Expr)
    requires
        covered(q, e),
        typed(type_of(q, e)),
    ensures
        !meaning::unsure(q, e),
    decreases e, 1nat, 0nat,
{
    match e.says {
        Says::Chain(first, rest) => {
            assert(operates_at(signs_of(e), types_of(q, e), 0));
            assert(types_of(q, e)[0] == type_of(q, *first));
            lemma_sure(q, *first);
            lemma_sure_after(q, e, rest@.len());
        },
        Says::Plus(of) => lemma_sure(q, *of),
        Says::Minus(of) => lemma_sure(q, *of),
        _ => {},
    }
}

/// The same of the first `n` values after the first of a chain.
proof fn lemma_sure_after(q: Asked, e: Expr, n: nat)
    requires
        covered(q, e),
        e.says is Chain,
        n <= signs_of(e).len(),
    ensures
        !meaning::unsure_after(q, e, n),
        typed(type_of(q, parts_of(e)[0])),
        covered(q, parts_of(e)[0]),
    decreases e, 0nat, n,
{
    if let Says::Chain(first, rest) = e.says {
        assert(operates_at(signs_of(e), types_of(q, e), 0));
        assert(types_of(q, e)[0] == type_of(q, *first));
        if n > 0 {
            assert(operates_at(signs_of(e), types_of(q, e), n - 1));
            assert(types_of(q, e)[n as int] == type_of(q, rest@[n - 1].1));
            assert(covered(q, rest@[n - 1].1));
            lemma_sure(q, rest@[n - 1].1);
            lemma_sure_after(q, e, (n - 1) as nat);
        }
    }
}

/// Where the proof covers a comparison by what the query says, it does by the terms made.
proof fn lemma_said_of_sides(
    q: Asked,
    op: Text,
    a: Comes,
    ta: Type,
    b: Comes,
    tb: Type,
    left: Term,
    right: Term,
)
    requires
        compares_as(q, op, (a, ta, constant_in(left)), (b, tb, constant_in(right))),
    ensures
        said_of2(q, op, a, ta, b, tb, left, right),
        !(ta == Type::Str && tb == Type::Real),
{
}

/// One comparison: of two sides that are what the query means, what is made is too.
proof fn lemma_sides_compared(
    k3: Kql,
    k2: Kql,
    q: Asked,
    w: World,
    at: Scope,
    of: Expr,
    left: (Term, Type),
    right: (Term, Type),
    r: Expressed,
)
    requires
        covered(q, of),
        of.says matches Says::Compare(_, l, _) && !(l.says is Star),
        of.says matches Says::Compare(op, l, h) && relation_of(op@) is Some && compares(
            q,
            op@,
            *l,
            *h,
        ),
        asks(q, w, at),
        q.rows == k3.s.follows().says().rows,
        ready(q, w, k3, k2),
        of.says matches Says::Compare(op, l, h) && means(
            Expressed::Value(left.0, left.1),
            q,
            w,
            at,
            *l,
        ) && means(Expressed::Value(right.0, right.1), q, w, at, *h) && tells_compared(
            k3,
            k2,
            op@,
            left,
            right,
            r,
        ),
    ensures
        means(r, q, w, at, of),
{
    let (op, l, h) = match of.says {
        Says::Compare(op, l, h) => (op, l, h),
        _ => arbitrary(),
    };
    let (a, b) = (meaning::value(q, *l), meaning::value(q, *h));
    assert(compares(q, op@, *l, *h) && relation_of(op@) is Some);
    assert(covered(q, *l) && covered(q, *h));
    lemma_plain_side(q, *l);
    lemma_plain_side(q, *h);
    lemma_no_text_operator(op@);
    lemma_said_of_sides(q, op@, a, left.1, b, right.1, left.0, right.0);
    lemma_test_of_sides(q, of, op@, *l, *h);
    let made = compared_sides(
        q,
        op@,
        a,
        left.1,
        constant_in(left.0),
        b,
        right.1,
        constant_in(right.0),
    );
    assert(worth_any(w, left.0, at, a) && worth_any(w, right.0, at, b));
    assert(may_be(w, test_in(r), at, made));
    lemma_may_be_wider(w, test_in(r), at, made, meaning::test(q, of));
}

/// What a predicate may come to, it may of a wider set.
proof fn lemma_may_be_wider(w: World, r: Predicate, at: Scope, some: May, more: May)
    requires
        may_be(w, r, at, some),
        forall|t: Fate<Truth>| #[trigger] some(t) ==> more(t),
    ensures
        may_be(w, r, at, more),
{
    assert forall|p: means_as::Predicate| #[trigger] says(r.formal(), p) implies comes_to(
        w,
        p,
        at,
        more,
    ) by {
        lemma_wider(w, p, at, some, more);
    }
}

/// What the test of one text gives is what [`tells_searched`] asks.
pub(in crate::kql) proof fn lemma_searched(
    before: Kql,
    after: Kql,
    how: TextOp,
    op: Text,
    left: (Term, Type),
    right: (Term, Type),
    r: Predicate,
)
    requires
        text_says(before.s.follows().says().rows, how, op, left, right, r),
        text_operator(op) matches Some((looked, cs, negated)) ==> looks(how, looked, cs) && negated
            == negated_as(op),
        op == "matches regex"@ && right.1 == Type::Str ==> pattern_says(
            before.s.follows().says().rows,
            left,
            right.0,
            r,
        ),
    ensures
        tells_searched(before, after, op, left, right, Expressed::Test(r)),
{
    assert(test_in(Expressed::Test(r)) == r);
}

/// The same of `matches regex`.
proof fn lemma_sides_matched(
    k3: Kql,
    k2: Kql,
    q: Asked,
    w: World,
    at: Scope,
    of: Expr,
    left: (Term, Type),
    right: (Term, Type),
    r: Expressed,
)
    requires
        covered(q, of),
        asks(q, w, at),
        q.rows == k3.s.follows().says().rows,
        of.says matches Says::Compare(op, l, h) && matches_pattern(q, op@, *l, *h) && means(
            Expressed::Value(left.0, left.1),
            q,
            w,
            at,
            *l,
        ) && means(Expressed::Value(right.0, right.1), q, w, at, *h) && tells_searched(
            k3,
            k2,
            op@,
            left,
            right,
            r,
        ),
    ensures
        means(r, q, w, at, of),
{
    let (op, l, h) = match of.says {
        Says::Compare(op, l, h) => (op, l, h),
        _ => arbitrary(),
    };
    let s = match constant(q, *h) {
        Some(Value::Str(s)) => s,
        _ => arbitrary(),
    };
    lemma_plain_side(q, *l);
    lemma_plain_side(q, *h);
    let a = meaning::value(q, *l);
    assert(needle(w, right.0, at, s));
    assert(said_of_pattern(q, a, left, right, s));
    lemma_pattern_says(q, w, at, left, right, test_in(r), a, s);
    assert(meaning::test(q, of) == meaning::shaped(q, of));
    assert(meaning::test(q, of) == matches_regex(q, a, type_of(q, *l), constant(q, *h)));
}

/// The same of an operator of texts.
proof fn lemma_sides_searched(
    k3: Kql,
    k2: Kql,
    q: Asked,
    w: World,
    at: Scope,
    of: Expr,
    left: (Term, Type),
    right: (Term, Type),
    r: Expressed,
)
    requires
        covered(q, of),
        of.says matches Says::Compare(_, l, _) && !(l.says is Star),
        asks(q, w, at),
        q.rows == k3.s.follows().says().rows,
        of.says matches Says::Compare(op, l, h) && searches(q, op@, *l, *h) && means(
            Expressed::Value(left.0, left.1),
            q,
            w,
            at,
            *l,
        ) && means(Expressed::Value(right.0, right.1), q, w, at, *h) && tells_searched(
            k3,
            k2,
            op@,
            left,
            right,
            r,
        ),
    ensures
        means(r, q, w, at, of),
{
    let (op, l, h) = match of.says {
        Says::Compare(op, l, h) => (op, l, h),
        _ => arbitrary(),
    };
    let s = match constant(q, *h) {
        Some(Value::Str(s)) => s,
        _ => arbitrary(),
    };
    lemma_no_relation(op@);
    lemma_plain_side(q, *l);
    lemma_plain_side(q, *h);
    let (looked, cs, negated) = text_operator(op@)->0;
    let how = choose|how: TextOp|
        looks(how, looked, cs) && #[trigger] text_says(q.rows, how, op@, left, right, test_in(r));
    let a = meaning::value(q, *l);
    assert(said_of_text(q, how, op@, a, left, right, s));
    lemma_text_says(q, w, at, how, op@, left, right, test_in(r), a, s);
    lemma_test_of_texts(q, of, op@, *l, *h);
}

/// What KQL says of an operator of texts by its two sides.
proof fn lemma_test_of_texts(q: Asked, of: Expr, op: Text, l: Expr, h: Expr)
    requires
        of.says matches Says::Compare(o, x, y) && o@ == op && *x == l && *y == h,
        !(l.says is Star),
        !(h.says is Star),
        op != "matches regex"@,
        text_operator(op) is Some,
    ensures
        meaning::test(q, of) == on_text(
            q,
            op,
            meaning::value(q, l),
            type_of(q, l),
            meaning::value(q, h),
            type_of(q, h),
            constant(q, h),
        ),
{
    assert(meaning::test(q, of) == meaning::shaped(q, of));
}

/// Two sides that are what the query means, compared.
pub(in crate::kql) proof fn lemma_two_compared(
    k: Kql,
    row0: Row,
    k1: Kql,
    row1: Row,
    k3: Kql,
    row2: Row,
    k2: Kql,
    of: Expr,
    left: (Term, Type),
    right: (Term, Type),
    r: Expressed,
)
    requires
        of.says matches Says::Compare(op, l, h) && walks_term(k, row0, k1, row1, *l, left) && (
        l.says is Star ==> star_read(k, row0, k1, row1, Expressed::Value(left.0, left.1))
            && tells_starred(k3, op@, left, right, r)) && walks_term(k1, row1, k3, row2, *h, right)
            && tells_compared(k3, k2, op@, left, right, r) && tells_searched(
            k3,
            k2,
            op@,
            left,
            right,
            r,
        ),
    ensures
        walks(k, row0, k2, row2, of, r),
{
    let (op, l, h) = match of.says {
        Says::Compare(op, l, h) => (op, l, h),
        _ => arbitrary(),
    };
    assert forall|q: Asked, w: World, at: Scope|
        #![trigger asked(k, row0, q), asks(q, w, at)]
        asked(k, row0, q) && asks(q, w, at) && covered(q, of) implies goes_with(unbound(q), k, k2)
        && row2 == row0 && (ready(q, w, k, k2) ==> means(r, q, w, at, of)) by {
        assert(l.says is Star ==> goes_with(unbound(q), k, k1) && row1 == row0);
        assert(!(l.says is Star) ==> covered(q, *l));
        assert(covered(q, *h));
        assert(goes_with(unbound(q), k, k1) && row1 == row0);
        assert(asked(k1, row1, q));
        assert(goes_with(unbound(q), k1, k3));
        assert(goes_with(unbound(q), k3, k2)) by {
            reveal(tells_compared);
        }
        if ready(q, w, k, k2) {
            lemma_ready_at(q, w, k, k1, k2);
            lemma_ready_at(q, w, k1, k3, k2);
            if l.says is Star {
                lemma_sides_starred(k3, k2, q, w, at, of, left, right, r);
            } else if searches(q, op@, *l, *h) {
                lemma_sides_searched(k3, k2, q, w, at, of, left, right, r);
            } else if matches_pattern(q, op@, *l, *h) {
                lemma_sides_matched(k3, k2, q, w, at, of, left, right, r);
            } else {
                lemma_sides_compared(k3, k2, q, w, at, of, left, right, r);
            }
        }
    }
}

/// What KQL says of `between` that no span ends.
proof fn lemma_test_of_range(q: Asked, of: Expr, op: Text, x: Expr, low: Expr, high: Expr)
    requires
        of.says matches Says::Between(o, a, b, c) && o@ == op && *a == x && *b == low && *c == high,
        op == "between"@ || op == "!between"@,
        !(type_of(q, high) == Type::Span && (type_of(q, x) == Type::Time || type_of(q, low)
            == Type::Time)),
    ensures
        forall|t: Fate<Truth>| #[trigger]
            between_may(
                q,
                op,
                meaning::value(q, x),
                type_of(q, x),
                constant(q, x),
                meaning::value(q, low),
                type_of(q, low),
                constant(q, low),
                meaning::value(q, high),
                type_of(q, high),
                constant(q, high),
            )(t) ==> meaning::test(q, of)(t),
{
    letters!["between" "!between"];
    assert("between"@[0] != "!between"@[0]);
    assert(meaning::test(q, of) == meaning::shaped(q, of));
}

/// A value and the two ends of a range that are what the query means, compared.
pub(in crate::kql) proof fn lemma_ranged(
    k: Kql,
    row0: Row,
    k1: Kql,
    row1: Row,
    k2: Kql,
    row2: Row,
    k3: Kql,
    row3: Row,
    of: Expr,
    x: (Term, Type),
    low: (Term, Type),
    high: (Term, Type),
    r: Predicate,
)
    requires
        of.says matches Says::Between(op, a, b, c) && walks_term(k, row0, k1, row1, *a, x)
            && walks_term(k1, row1, k2, row2, *b, low) && walks_term(k2, row2, k3, row3, *c, high)
            && tells_ranged(k3.s.follows().says().rows, op@, x, low, high, r),
    ensures
        walks(k, row0, k3, row3, of, Expressed::Test(r)),
{
    let (op, a, b, c) = match of.says {
        Says::Between(op, a, b, c) => (op, a, b, c),
        _ => arbitrary(),
    };
    assert forall|q: Asked, w: World, at: Scope|
        #![trigger asked(k, row0, q), asks(q, w, at)]
        asked(k, row0, q) && asks(q, w, at) && covered(q, of) implies goes_with(unbound(q), k, k3)
        && row3 == row0 && (ready(q, w, k, k3) ==> means(Expressed::Test(r), q, w, at, of)) by {
        assert(asked(k1, row1, q));
        assert(asked(k2, row2, q));
        if ready(q, w, k, k3) {
            lemma_ready_at(q, w, k, k1, k3);
            lemma_ready_at(q, w, k1, k2, k3);
            lemma_range_means(q, w, at, of, op@, *a, *b, *c, x, low, high, r);
        }
    }
}

/// The same in one world.
proof fn lemma_range_means(
    q: Asked,
    w: World,
    at: Scope,
    of: Expr,
    op: Text,
    a: Expr,
    b: Expr,
    c: Expr,
    x: (Term, Type),
    low: (Term, Type),
    high: (Term, Type),
    r: Predicate,
)
    requires
        covered(q, of),
        asks(q, w, at),
        of.says matches Says::Between(o, x, y, z) && o@ == op && *x == a && *y == b && *z == c,
        means(Expressed::Value(x.0, x.1), q, w, at, a),
        means(Expressed::Value(low.0, low.1), q, w, at, b),
        means(Expressed::Value(high.0, high.1), q, w, at, c),
        tells_ranged(q.rows, op, x, low, high, r),
    ensures
        means(Expressed::Test(r), q, w, at, of),
{
    let (v, lo, hi) = (meaning::value(q, a), meaning::value(q, b), meaning::value(q, c));
    lemma_said_of_sides(q, ">="@, v, x.1, lo, low.1, x.0, low.0);
    lemma_said_of_sides(q, "<="@, v, x.1, hi, high.1, x.0, high.0);
    assert(worth_any(w, x.0, at, v) && worth_any(w, low.0, at, lo) && worth_any(w, high.0, at, hi));
    let made = between_may(
        q,
        op,
        v,
        x.1,
        constant_in(x.0),
        lo,
        low.1,
        constant_in(low.0),
        hi,
        high.1,
        constant_in(high.0),
    );
    assert(may_be(w, r, at, made));
    lemma_test_of_range(q, of, op, a, b, c);
    lemma_may_be_wider(w, r, at, made, meaning::test(q, of));
}

/// The walk of a `let`'s value, between the steps that begin and end an expansion.
pub(in crate::kql) proof fn lemma_let_value(
    k: Kql,
    entered: Kql,
    row0: Row,
    done: Kql,
    row1: Row,
    after: Kql,
    of: Expr,
    r: Expressed,
)
    requires
        is_nothing(row0),
        walks(entered, row0, done, row1, of, r),
        entered.s.follows() == k.s.follows(),
        entered.s.large() == k.s.large(),
        entered.s.named() == k.s.named(),
        entered.work == k.work,
        reads_alike(k, entered),
        goes_on(done, after),
    ensures
        walks_let(k, after, of, r),
{
    assert forall|q: Asked, w: World, at: Scope|
        #![trigger asks(q, w, at), covered(q, of)]
        q.rows == k.s.follows().says().rows && q.columns.len() == 0 && !q.open && q.stored == Map::<
            Text,
            Text,
        >::empty() && q.group is None && given_values(k.given@, q.given) && at_hand(
            hand(k),
            unbound(q),
        ) && asks(q, w, at) && covered(q, of) implies goes_with(unbound(q), k, after) && (ready(
        q,
        w,
        k,
        after,
    ) ==> means(r, q, w, at, of)) by {
        assert(q.columns =~= known(row0.columns@));
        assert(asked(entered, row0, q));
        assert(goes_with(unbound(q), entered, done));
        assert(goes_with(unbound(q), k, after));
        if ready(q, w, k, after) {
            lemma_ready_at(q, w, entered, done, after);
            assert(ready(q, w, entered, done));
        }
    }
}

/// A name of a `let` is the value of it.
pub(in crate::kql) proof fn lemma_a_let(
    k: Kql,
    row: Row,
    after: Kql,
    of: Expr,
    value: Expr,
    r: Expressed,
)
    requires
        of.says matches Says::Name(name) && found(known(row.columns@), name.text@) is None && (
        name.stands matches Stands::Let(one) && one.of == Of::Value(value)),
        walks_let(k, after, value, r),
    ensures
        walks(k, row, after, row, of, r),
{
    assert forall|q: Asked, w: World, at: Scope|
        #![trigger asked(k, row, q), asks(q, w, at)]
        asked(k, row, q) && asks(q, w, at) && covered(q, of) implies goes_with(unbound(q), k, after)
        && (ready(q, w, k, after) ==> means(r, q, w, at, of)) by {
        let here = inside(q);
        assert(covered(here, value));
        assert(asks(here, w, at));
        assert(meaning::value(q, of) == meaning::value(outside(q), value));
        assert(type_of(q, of) == type_of(outside(q), value));
        assert(constant(q, of) == constant(outside(q), value));
    }
}

/// What it is for a name of a parameter to be covered.
proof fn lemma_parameter_covered(q: Asked, of: Expr, n: nat)
    requires
        covered(q, of),
        of.says matches Says::Name(name) && found(q.columns, name.text@) is None && (
        name.stands matches Stands::Given(number) && number == n),
    ensures
        q.given.dom().contains(n),
        q.given[n] matches Bound::Value(may, ty, settled) && {
            &&& type_of(q, of) == ty
            &&& constant(q, of) == settled
            &&& forall|f: Fate<Value>| #[trigger] may(f) ==> meaning::value(q, of)(f)
        },
        !is_test(of),
{
}

/// A name of a parameter is what its function was given.
pub(in crate::kql) proof fn lemma_a_parameter(
    k: Kql,
    row: Row,
    after: Kql,
    of: Expr,
    t: Term,
    ty: Type,
    r: Expressed,
)
    requires
        of.says matches Says::Name(name) && found(known(row.columns@), name.text@) is None && (
        name.stands matches Stands::Given(number) && (last_held(
            k.given@,
            number as nat,
        ) matches Some(Held::Value(held, got)) && held.formal() == t.formal()
            && crate::form::is_int(held.const_member()) == crate::form::is_int(t.const_member())
            && got == ty)),
        goes_on(k, after),
        plainly(t.formal()) ==> r == Expressed::Value(t, ty),
    ensures
        walks(k, row, after, row, of, r),
{
    hide(covered);
    assert forall|q: Asked, w: World, at: Scope|
        #![trigger asked(k, row, q), asks(q, w, at)]
        asked(k, row, q) && asks(q, w, at) && covered(q, of) implies goes_with(unbound(q), k, after)
        && (ready(q, w, k, after) ==> means(r, q, w, at, of)) by {
        if ready(q, w, k, after) {
            let n = match of.says {
                Says::Name(name) => match name.stands {
                    Stands::Given(number) => number as nat,
                    _ => 0,
                },
                _ => 0,
            };
            lemma_parameter_covered(q, of, n);
            reveal(given_holds);
            let held = last_held(k.given@, n)->0;
            assert(holds_value(held, q.given[n], moment(q, k.s.named())));
            lemma_fewer_plans(k.s.named(), after.s.named(), w);
            assert(is_then(moment(q, k.s.named()), w, at));
            reveal(comes_to);
            assert(worth_any(w, t, at, meaning::value(q, of)));
        }
    }
}

/// Of a name that is neither a column nor a `let` of a value nothing is claimed.
pub(in crate::kql) proof fn lemma_unlisted(k: Kql, row: Row, after: Kql, of: Expr, r: Expressed)
    requires
        of.says matches Says::Name(name) && found(known(row.columns@), name.text@) is None && !(
        name.stands matches Stands::Let(one) && one.of is Value),
        of.says matches Says::Name(name) && (name.stands matches Stands::Given(number) ==> !(
        last_held(k.given@, number as nat) matches Some(held) && held is Value)),
    ensures
        walks(k, row, after, row, of, r),
{
    reveal(given_values);
}

/// A `let` of a number is covered wherever its name is read and is no column.
proof fn lemma_a_let_is_covered(q: Asked, e: Expr, value: Expr)
    requires
        e.says matches Says::Name(name) && found(q.columns, name.text@) is None && (
        name.stands matches Stands::Let(one) && one.of == Of::Value(value)),
        value.says matches Says::Literal(of) && of.value == Some((Constant::Int(5), Type::Long)),
    ensures
        covered(q, e),
{
    assert(meaning::value(outside(q), value) == meaning::value(inside(q), value));
    assert(type_of(outside(q), value) == type_of(inside(q), value));
    assert(constant(outside(q), value) == constant(inside(q), value));
    assert(covered(inside(q), value));
}

// ------------------------------------------------------------------ lists of texts
/// Whether a term is a text that the query writes.
pub(in crate::kql) open spec fn is_written_text(of: (Term, Type)) -> bool {
    &&& of.1 == Type::Str
    &&& get(of.0.formal(), "const"@) matches Some(j) && j is Str
    &&& !(get(of.0.formal(), "type"@) matches Some(kind) && kind is Str)
}

/// A literal text is what the query writes, of its type, and no name of a table.
proof fn lemma_writes_text(q: Asked, e: Expr)
    requires
        writes_text(q, e),
    ensures
        covered(q, e),
        !(e.says is Dynamic),
        !(e.says is Name),
        type_of(q, e) == Type::Str,
        meaning::value(q, e) == just(constant(q, e)->0),
        meaning::table_named(q, e) is None,
{
}

/// The members of a list of literal texts are those texts.
proof fn lemma_members_of_list(q: Asked, of: Expr, list: Seq<Expr>, ss: Seq<Text>)
    requires
        of.says matches Says::Among(_, _, Set::Listed(l)) && l@ == list,
        ss.len() == list.len(),
        ss.len() > 0,
        forall|i: int| 0 <= i < list.len() ==> writes_text(q, #[trigger] list[i]),
        forall|i: int|
            0 <= i < list.len() ==> constant(q, #[trigger] list[i]) == Some(Value::Str(ss[i])),
    ensures
        meaning::members(q, of) == listed_members(texts_come(ss), texts_written(ss)),
{
    let values = meaning::member_values(q, of);
    let kinds = meaning::member_kinds(q, of);
    assert forall|i: int| 0 <= i < list.len() implies #[trigger] values[i] == texts_come(ss)[i] by {
        lemma_writes_text(q, list[i]);
    }
    assert forall|i: int| 0 <= i < list.len() implies #[trigger] kinds[i] == texts_written(
        ss,
    )[i] by {
        lemma_writes_text(q, list[i]);
    }
    assert(values =~= texts_come(ss));
    assert(kinds =~= texts_written(ss));
    lemma_writes_text(q, list[0]);
}

/// What KQL says of `in` of a list beside a `string` whose type is sure.
proof fn lemma_shaped_among(q: Asked, of: Expr, op: Text, left: Expr)
    requires
        of.says matches Says::Among(o, l, _) && o@ == op && *l == left,
        !(left.says is Star),
        !meaning::guessed(q, left),
        type_of(q, left) == Type::Str,
    ensures
        meaning::test(q, of) == among(
            q,
            op,
            meaning::value(q, left),
            Type::Str,
            constant(q, left),
            meaning::members(q, of),
        ),
{
    let set = match of.says {
        Says::Among(_, _, set) => set,
        _ => arbitrary(),
    };
    assert(!meaning::refused_among(q, op, Type::Str, set));
    assert(meaning::test(q, of) == meaning::shaped(q, of));
}

/// What a test of a list of texts promises, whatever the terms are of
/// ([`super::compared::among`], [`super::searched::on_text`]).
pub(in crate::kql) open spec fn tells_listed(
    rows: RowsSay,
    op: Text,
    left: (Term, Type),
    made: Seq<(Term, Type)>,
    r: Predicate,
) -> bool {
    &&& op == "has_any"@ ==> found_says(rows, op, left, made, Quantor::Any, r)
    &&& op == "has_all"@ ==> found_says(rows, op, left, made, Quantor::All, r)
    &&& made.len() > 0 && left.1 == Type::Str && (op == "in"@ || op == "!in"@) ==> forall|
        q: Asked,
        w: World,
        at: Scope,
        a: Comes,
        ss: Seq<Text>,
    |
        #![trigger asks(q, w, at), worth_any(w, left.0, at, a), are_texts(made, ss)]
        q.rows == rows && asks(q, w, at) && worth_any(w, left.0, at, a) && are_texts(made, ss)
            && are_worth(w, at, made, ss) && no_list(a, false) ==> may_be(
            w,
            r,
            at,
            among_texts(q, op, a, constant_in(left.0), made[0].1, ss),
        )
}

/// The test of a list of texts comes to what KQL's `among` says of them.
proof fn lemma_tells_listed(
    q: Asked,
    w: World,
    at: Scope,
    op: Text,
    left: (Term, Type),
    made: Seq<(Term, Type)>,
    r: Predicate,
    a: Comes,
    ss: Seq<Text>,
)
    requires
        tells_listed(q.rows, op, left, made, r),
        made.len() > 0,
        asks(q, w, at),
        worth_any(w, left.0, at, a),
        are_texts(made, ss),
        are_worth(w, at, made, ss),
        left.1 == Type::Str,
        (op == "in"@ || op == "!in"@) && no_list(a, false) || (op == "has_any"@ || op == "has_all"@)
            && is_open_text(left) && texts_only(a) && are_plain(ss),
    ensures
        may_be(w, r, at, among_texts(q, op, a, constant_in(left.0), made[0].1, ss)),
{
    reveal_strlit("in");
    reveal_strlit("!in");
    reveal_strlit("has_any");
    reveal_strlit("has_all");
    reveal_strlit("!");
    reveal_strlit("not");
    if op == "has_any"@ || op == "has_all"@ {
        let how = if op == "has_any"@ {
            Quantor::Any
        } else {
            Quantor::All
        };
        assert(op.take(1)[0] == 'h');
        assert(op.take(3)[0] == 'h');
        assert(!negated_as(op));
        lemma_found_says(q, w, at, op, left, made, how, r, a, ss);
        let ty = made[0].1;
        assert(found_texts(q, how, a, constant_in(left.0), ty, ss) == among_texts(
            q,
            op,
            a,
            constant_in(left.0),
            ty,
            ss,
        ));
    }
}

/// `in`, `has_any` and their like, of literal texts, come to what the query means by them.
pub(in crate::kql) proof fn lemma_one_of(
    k: Kql,
    row0: Row,
    k1: Kql,
    row1: Row,
    after: Kql,
    row2: Row,
    of: Expr,
    left: (Term, Type),
    made: Seq<(Term, Type)>,
    r: Predicate,
)
    requires
        of.says matches Says::Among(op, lhs, set) && (set matches Set::Listed(list) && (forall|
            i: int,
        |
            0 <= i < list@.len() ==> (#[trigger] list@[i]).says is Literal) && walks_term(
            k,
            row0,
            k1,
            row1,
            *lhs,
            left,
        ) && walks_terms(k1, row1, after, row2, list@, made) && (left.1 == Type::Str && (op@
            == "in"@ || op@ == "!in"@ || op@ == "has_any"@ || op@ == "has_all"@) && (forall|i: int|
            0 <= i < made.len() ==> is_written_text(#[trigger] made[i])) ==> tells_listed(
            after.s.follows().says().rows,
            op@,
            left,
            made,
            r,
        ))),
    ensures
        walks(k, row0, after, row2, of, Expressed::Test(r)),
{
    let (op, lhs, list) = match of.says {
        Says::Among(op, lhs, Set::Listed(list)) => (op, lhs, list),
        _ => arbitrary(),
    };
    assert forall|q: Asked, w: World, at: Scope|
        #![trigger asked(k, row0, q), asks(q, w, at)]
        asked(k, row0, q) && asks(q, w, at) && covered(q, of) implies goes_with(
        unbound(q),
        k,
        after,
    ) && row2 == row0 && (ready(q, w, k, after) ==> means(Expressed::Test(r), q, w, at, of)) by {
        assert(asked(k1, row1, q));
        assert forall|i: int| 0 <= i < list@.len() implies covered(q, #[trigger] list@[i]) by {
            assert(writes_text(q, list@[i]));
        }
        if ready(q, w, k, after) {
            lemma_ready_at(q, w, k, k1, after);
            let ss = list@.map_values(|e: Expr| text_said(constant(q, e)));
            assert forall|i: int| 0 <= i < made.len() implies (#[trigger] made[i]).1 == Type::Str
                && constant_in(made[i].0) == Some(Value::Str(ss[i])) && is_written_text(made[i])
                && worth_any(w, made[i].0, at, just(Value::Str(ss[i]))) && constant(q, list@[i])
                == Some(Value::Str(ss[i])) by {
                assert(writes_text(q, list@[i]));
                assert(means_term(made[i], q, w, at, list@[i]));
                lemma_settled_value(q, list@[i]);
                lemma_const_str(made[i].0, ss[i]);
            }
            assert(are_texts(made, ss));
            assert(are_worth(w, at, made, ss));
            assert forall|i: int| 0 <= i < list@.len() implies constant(q, #[trigger] list@[i])
                == Some(Value::Str(ss[i])) by {
                assert(made[i].1 == Type::Str);
            }
            lemma_plain_side(q, *lhs);
            lemma_members_of_list(q, of, list@, ss);
            lemma_shaped_among(q, of, op@, *lhs);
            assert(among_texts(q, op@, meaning::value(q, *lhs), constant_in(left.0), Type::Str, ss)
                == meaning::test(q, of));
            let a = meaning::value(q, *lhs);
            lemma_tells_listed(q, w, at, op@, left, made, r, a, ss);
        }
    }
}

/// Whether a term is a list of texts that the query writes, and of nothing else.
pub(in crate::kql) open spec fn is_text_list(of: (Term, Type)) -> bool {
    &&& of.1 == Type::Dyn
    &&& get(of.0.formal(), "const"@) matches Some(formal::Json::List(all)) && all.len() > 0
        && forall|i: int| 0 <= i < all.len() ==> (#[trigger] all[i]) is Str
    &&& !(get(of.0.formal(), "type"@) matches Some(kind) && kind is Str)
}

/// Whether the set of `in` is this one expression: the only one in it, or a name in the
/// place of a table.
pub(in crate::kql) open spec fn is_set_of(set: Set, one: Expr) -> bool {
    match set {
        Set::Listed(of) => of@.len() == 1 && of@[0] == one && one.says is Dynamic,
        Set::Table(t) => t.stages@.len() == 0 && match (*t.source).is {
            Primary::Named(name) => one.says == Says::Name(name),
            _ => false,
        },
    }
}

/// The operators that are said of a list.
pub(in crate::kql) open spec fn is_listing(op: Text) -> bool {
    op == "in"@ || op == "!in"@ || op == "has_any"@ || op == "has_all"@
}

/// Whether an expression is one of them with a list that the query writes, a literal each.
pub(in crate::kql) open spec fn is_literal_list(of: Expr) -> bool {
    of.says matches Says::Among(op, _, set) && is_listing(op@) && (set matches Set::Listed(all)
        && forall|i: int| 0 <= i < all@.len() ==> (#[trigger] all@[i]).says is Literal)
}

/// Whether a name is that of a `let` of a `dynamic(…)`.
pub(in crate::kql) open spec fn names_list(name: Name) -> bool {
    name.stands matches Stands::Let(one) && (one.of matches Of::Value(value)
        && value.says is Dynamic)
}

/// Of a set that is neither literals nor one list, nothing is claimed.
pub(in crate::kql) proof fn lemma_in_no_list(
    k: Kql,
    row0: Row,
    after: Kql,
    row1: Row,
    of: Expr,
    r: Expressed,
)
    requires
        of.says matches Says::Among(op, _, set) && (!is_listing(op@) || match set {
            Set::Listed(all) => !(all@.len() == 1 && all@[0].says is Dynamic) && !(forall|i: int|
                0 <= i < all@.len() ==> (#[trigger] all@[i]).says is Literal),
            Set::Table(t) => !(t.stages@.len() == 0 && ((*t.source).is matches Primary::Named(name)
                && names_list(name))),
        }),
        !in_rows(of, known(row0.columns@)),
    ensures
        walks(k, row0, after, row1, of, r),
{
    assert forall|q: Asked| #[trigger] asked(k, row0, q) implies !covered(q, of) by {
        if let Says::Among(_, _, Set::Listed(all)) = of.says {
            if covered(q, of) {
                assert forall|i: int| 0 <= i < all@.len() implies (
                #[trigger] all@[i]).says is Literal by {
                    assert(writes_text(q, all@[i]));
                }
            }
        }
    }
}

/// A set that is one list of texts is covered as that list, and has its texts.
proof fn lemma_set_of(q: Asked, of: Expr, set: Set, one: Expr, ss: Seq<Text>)
    requires
        of.says matches Says::Among(_, _, s) && s == set,
        is_set_of(set, one),
        set_texts(q, set) == Some(ss),
    ensures
        covered(q, one),
        ss.len() > 0,
        type_of(q, one) == Type::Dyn,
        constant(q, one) == Some(list_of(ss)),
        meaning::value(q, one) == just(list_of(ss)),
        meaning::members(q, of) == listed_members(
            come_as(Type::Dyn, ss),
            written_as(Type::Dyn, ss),
        ),
{
    let c = match set {
        Set::Listed(all) => match all@[0].says {
            Says::Dynamic(c) => c,
            _ => arbitrary(),
        },
        Set::Table(t) => match (*t.source).is {
            Primary::Named(name) => match name.stands {
                Stands::Let(l) => match l.of {
                    Of::Value(value) => match value.says {
                        Says::Dynamic(c) => c,
                        _ => arbitrary(),
                    },
                    _ => arbitrary(),
                },
                _ => arbitrary(),
            },
            _ => arbitrary(),
        },
    };
    assert(list_texts(c) == Some(ss));
    let all = match written(c) {
        Some(Value::List(all)) => all,
        _ => arbitrary(),
    };
    assert(all =~= ss.map_values(|s: Text| Value::Str(s)));
    lemma_not_revived(list_of(ss));
    if let Set::Table(t) = set {
        if let Primary::Named(name) = (*t.source).is {
            if let Stands::Let(l) = name.stands {
                if let Of::Value(value) = l.of {
                    assert(covered(inside(q), value));
                    assert(reads_no_row(q, value));
                    assert(constant(outside(q), value) == Some(list_of(ss)));
                    assert(meaning::value(outside(q), value) == just(list_of(ss)));
                    assert(come_as(Type::Dyn, ss) =~= seq![meaning::value(outside(q), value)]);
                }
            }
        }
    } else {
        assert(meaning::member_values(q, of) =~= come_as(Type::Dyn, ss));
        assert(meaning::member_kinds(q, of) =~= written_as(Type::Dyn, ss));
        assert(meaning::table_named(q, one) is None);
    }
}

/// `in`, `has_any` and their like, of one list, come to what the query means by them.
pub(in crate::kql) proof fn lemma_in_a_list(
    k: Kql,
    row0: Row,
    k1: Kql,
    row1: Row,
    after: Kql,
    row2: Row,
    of: Expr,
    one: Expr,
    left: (Term, Type),
    made: (Term, Type),
    r: Predicate,
)
    requires
        !in_rows(of, known(row0.columns@)),
        of.says matches Says::Among(op, lhs, set) && is_set_of(set, one) && walks_term(
            k,
            row0,
            k1,
            row1,
            *lhs,
            left,
        ) && walks_term(k1, row1, after, row2, one, made) && (left.1 == Type::Str && (op@ == "in"@
            || op@ == "!in"@ || op@ == "has_any"@ || op@ == "has_all"@) && is_text_list(made)
            ==> tells_listed(after.s.follows().says().rows, op@, left, seq![made], r)),
    ensures
        walks(k, row0, after, row2, of, Expressed::Test(r)),
{
    let (op, lhs, set) = match of.says {
        Says::Among(op, lhs, set) => (op, lhs, set),
        _ => arbitrary(),
    };
    assert forall|q: Asked, w: World, at: Scope|
        #![trigger asked(k, row0, q), asks(q, w, at)]
        asked(k, row0, q) && asks(q, w, at) && covered(q, of) implies goes_with(
        unbound(q),
        k,
        after,
    ) && row2 == row0 && (ready(q, w, k, after) ==> means(Expressed::Test(r), q, w, at, of)) by {
        let ss = set_texts(q, set)->0;
        assert(!among_rows(q, op@, *lhs, set));
        lemma_set_of(q, of, set, one, ss);
        assert(asked(k1, row1, q));
        if ready(q, w, k, after) {
            lemma_ready_at(q, w, k, k1, after);
            assert(means_term(made, q, w, at, one));
            let all = seq![made];
            assert(constant_in(all[0].0) == Some(list_of(ss)));
            lemma_const_list(made.0, ss);
            assert(is_text_list(made));
            assert(is_list(all, ss));
            assert(are_texts(all, ss));
            assert(are_worth(w, at, all, ss));
            lemma_plain_side(q, *lhs);
            lemma_shaped_among(q, of, op@, *lhs);
            let a = meaning::value(q, *lhs);
            lemma_tells_listed(q, w, at, op@, left, all, r, a, ss);
        }
    }
}

/// `s in (l)` and `s has_any (l)` are covered where a `let` names `l` as a list of texts, and so
/// is the list written in its place.
proof fn check_in_a_list(q: Asked, e: Expr, left: Expr, set: Set, one: Expr, c: Constant)
    requires
        e.says matches Says::Among(op, l, s) && (op@ == "in"@ || op@ == "!in"@ || op@ == "has_any"@)
            && *l == left && s == set,
        left.says matches Says::Name(name) && name.text@ == "User"@ && found(q.columns, "User"@)
            == Some(Type::Str) && q.names.contains("User"@),
        q.group is None,
        has_its_strings(q),
        no_list(meaning::value(q, left), false),
        texts_only(meaning::value(q, left)),
        is_set_of(set, one),
        one.says matches Says::Dynamic(d) ==> d == c,
        one.says matches Says::Name(name) ==> found(q.columns, name.text@) is None && (
        name.stands matches Stands::Let(l) && (l.of matches Of::Value(v) && v.says == Says::Dynamic(
            c,
        ))),
        c is Json && c.says().0 == formal::Json::List(
            seq![formal::Json::Str("admin"@), formal::Json::Str("root"@)],
        ),
    ensures
        covered(q, e),
{
    letters!["User" "admin" "root" "in" "!in" "has_any" "has_all"];
    let ss = seq!["admin"@, "root"@];
    let v = written(c)->0;
    let js = seq![formal::Json::Str("admin"@), formal::Json::Str("root"@)];
    assert(v == formal::value_of(formal::Json::List(js)));
    let all = match v {
        Value::List(all) => all,
        _ => arbitrary(),
    };
    assert forall|i: int| 0 <= i < 2 implies #[trigger] all[i] == Value::Str(ss[i]) by {
        assert(all[i] == formal::value_of(js[i]));
    }
    assert(all =~= ss.map_values(|s: Text| Value::Str(s)));
    reveal_with_fuel(revived_items, 3);
    assert(revived(v) == v) by {
        assert(revived(all[0]) == all[0]);
        assert(revived(all[1]) == all[1]);
        assert(revived_items(all, 2) =~= all);
    }
    let said = all.map_values(|v: Value| text_said(Some(v)));
    assert(said =~= ss);
    assert(set_texts(q, set) == Some(said));
    assert(are_plain(ss)) by {
        assert(is_ascii_chars("admin"@));
        assert(is_ascii_chars("root"@));
    }
    assert(doubled("User"@) == "User"@);
    assert(covered(q, left));
}

// ------------------------------------------------------------------ arithmetic
/// What the walk of several values promises, one after the other.
pub(in crate::kql) open spec fn walks_terms(
    before: Kql,
    row0: Row,
    after: Kql,
    row1: Row,
    of: Seq<Expr>,
    r: Seq<(Term, Type)>,
) -> bool {
    &&& r.len() == of.len()
    &&& forall|q: Asked, w: World, at: Scope|
        #![trigger asked(before, row0, q), asks(q, w, at)]
        asked(before, row0, q) && asks(q, w, at) && (forall|i: int|
            0 <= i < of.len() ==> covered(q, #[trigger] of[i])) ==> {
            &&& goes_with(unbound(q), before, after)
            &&& row1 == row0
            &&& ready(q, w, before, after) ==> forall|i: int|
                0 <= i < of.len() ==> means_term(#[trigger] r[i], q, w, at, of[i])
        }
}

/// [`means`] of a term and its type.
pub(in crate::kql) open spec fn means_term(
    r: (Term, Type),
    q: Asked,
    w: World,
    at: Scope,
    of: Expr,
) -> bool {
    means(Expressed::Value(r.0, r.1), q, w, at, of)
}

/// The first of several values.
pub(in crate::kql) proof fn lemma_first_term(
    k: Kql,
    row0: Row,
    after: Kql,
    row1: Row,
    of: Seq<Expr>,
    r: Seq<(Term, Type)>,
)
    requires
        of.len() > 0,
        r.len() == 1,
        walks_term(k, row0, after, row1, of[0], r[0]),
    ensures
        walks_terms(k, row0, after, row1, of.take(1), r),
{
    assert forall|q: Asked, w: World, at: Scope|
        #![trigger asked(k, row0, q), asks(q, w, at)]
        asked(k, row0, q) && asks(q, w, at) && (forall|i: int|
            0 <= i < 1 ==> covered(q, #[trigger] of.take(1)[i])) implies goes_with(
        unbound(q),
        k,
        after,
    ) && row1 == row0 && (ready(q, w, k, after) ==> means_term(r[0], q, w, at, of[0])) by {
        assert(of.take(1)[0] == of[0]);
    }
}

/// One more of them.
pub(in crate::kql) proof fn lemma_one_more_term(
    k: Kql,
    row0: Row,
    k1: Kql,
    row1: Row,
    k2: Kql,
    row2: Row,
    of: Seq<Expr>,
    i: int,
    made: Seq<(Term, Type)>,
    one: (Term, Type),
)
    requires
        0 <= i < of.len(),
        walks_terms(k, row0, k1, row1, of.take(i), made),
        walks_term(k1, row1, k2, row2, of[i], one),
    ensures
        walks_terms(k, row0, k2, row2, of.take(i + 1), made.push(one)),
{
    let more = of.take(i + 1);
    let all = made.push(one);
    assert forall|q: Asked, w: World, at: Scope|
        #![trigger asked(k, row0, q), asks(q, w, at)]
        asked(k, row0, q) && asks(q, w, at) && (forall|j: int|
            0 <= j < more.len() ==> covered(q, #[trigger] more[j])) implies goes_with(
        unbound(q),
        k,
        k2,
    ) && row2 == row0 && (ready(q, w, k, k2) ==> forall|j: int|
        0 <= j < more.len() ==> means_term(#[trigger] all[j], q, w, at, more[j])) by {
        assert forall|j: int| 0 <= j < i implies covered(q, #[trigger] of.take(i)[j]) by {
            assert(more[j] == of.take(i)[j]);
        }
        assert(more[i] == of[i]);
        assert(asked(k1, row1, q));
        if ready(q, w, k, k2) {
            lemma_ready_at(q, w, k, k1, k2);
            assert forall|j: int| 0 <= j < more.len() implies means_term(
                #[trigger] all[j],
                q,
                w,
                at,
                more[j],
            ) by {
                if j < i {
                    assert(all[j] == made[j]);
                    assert(more[j] == of.take(i)[j]);
                }
            }
        }
    }
}

/// `+a` is `a`.
pub(in crate::kql) proof fn lemma_kept(
    k: Kql,
    row0: Row,
    after: Kql,
    row1: Row,
    of: Expr,
    a: Expr,
    r: (Term, Type),
)
    requires
        of.says matches Says::Plus(one) && *one == a,
        walks_term(k, row0, after, row1, a, r),
    ensures
        walks_term(k, row0, after, row1, of, r),
{
    assert forall|q: Asked, w: World, at: Scope|
        #![trigger asked(k, row0, q), asks(q, w, at)]
        asked(k, row0, q) && asks(q, w, at) && covered(q, of) implies goes_with(
        unbound(q),
        k,
        after,
    ) && row1 == row0 && (ready(q, w, k, after) ==> means_term(r, q, w, at, of)) by {
        assert(meaning::value(q, of) == meaning::value(q, a));
    }
}

/// `-a` comes to what KQL means by it.
pub(in crate::kql) proof fn lemma_minus(
    k: Kql,
    row0: Row,
    after: Kql,
    row1: Row,
    of: Expr,
    a: Expr,
    made: (Term, Type),
    r: (Term, Type),
)
    requires
        of.says matches Says::Minus(one) && *one == a,
        walks_term(k, row0, after, row1, a, made),
        is_negated(made.0, made.1, r),
        !writes_minus(a),
    ensures
        walks_term(k, row0, after, row1, of, r),
{
    assert forall|q: Asked, w: World, at: Scope|
        #![trigger asked(k, row0, q), asks(q, w, at)]
        asked(k, row0, q) && asks(q, w, at) && covered(q, of) implies goes_with(
        unbound(q),
        k,
        after,
    ) && row1 == row0 && (ready(q, w, k, after) ==> means_term(r, q, w, at, of)) by {
        if ready(q, w, k, after) {
            assert(means_term(made, q, w, at, a));
            let v = meaning::value(q, a);
            assert(meaning::value(q, of) == negated(v, type_of(q, a)));
            assert(worth_any(w, made.0, at, v));
        }
    }
}

/// The minus of a literal is the constant that is made of it.
pub(in crate::kql) proof fn lemma_minus_written(
    k: Kql,
    row: Row,
    of: Expr,
    a: Expr,
    c: Constant,
    t: Term,
    ty: Type,
)
    requires
        of.says matches Says::Minus(one) && *one == a,
        is_minus_written(a, c, ty),
        is_constant(t, c),
    ensures
        walks(k, row, k, row, of, Expressed::Value(t, ty)),
{
    assert forall|q: Asked, w: World, at: Scope|
        #![trigger asked(k, row, q), asks(q, w, at)]
        asked(k, row, q) && asks(q, w, at) && covered(q, of) implies means(
        Expressed::Value(t, ty),
        q,
        w,
        at,
        of,
    ) by {
        let v = value_in(c)->0;
        assert(constant(q, of) == Some(v));
        lemma_settled_value(q, of);
        lemma_constant_worth_any(w, c, t, at);
    }
}

/// The values that a call is given, where each is one.
pub(in crate::kql) open spec fn values_of(args: Seq<Argument>) -> Seq<Expr> {
    args.map_values(
        |a: Argument|
            match a {
                Argument::Of(e) => e,
                _ => arbitrary(),
            },
    )
}

/// An aggregate of a grouped row is what the row has in the column that it stands as; of one
/// that is not listed nothing is claimed.
pub(in crate::kql) proof fn lemma_a_standing(
    k: Kql,
    row: Row,
    after: Kql,
    of: Expr,
    c: Call,
    r: Expressed,
)
    requires
        of.says matches Says::Call(one) && one == c,
        meaning::own_function(c) is None,
        is_aggregate(c.name@),
        row.stands matches Some(list) && ((after == k && (r matches Expressed::Value(t, ty)
            && list@.contains((c.at.start, ty)) && is_column(
            t,
            stand_name(ty, c.at.start as nat),
            None,
        ))) || (forall|i: int| 0 <= i < list@.len() ==> (#[trigger] list@[i]).0 != c.at.start)),
    ensures
        walks(k, row, after, row, of, r),
{
    let list = row.stands->0@;
    assert forall|q: Asked, w: World, at: Scope|
        #![trigger asked(k, row, q), asks(q, w, at)]
        asked(k, row, q) && asks(q, w, at) && covered(q, of) implies goes_with(unbound(q), k, after)
        && (ready(q, w, k, after) ==> means(r, q, w, at, of)) by {
        let ty = type_of(q, of);
        let name = stand_name(ty, c.at.start as nat);
        assert(as_map(q.row).dom().contains(name));
        let i = choose|i: int|
            0 <= i < list.len() && (#[trigger] list[i]).0 as nat == c.at.start as nat && list[i].1
                == ty;
        assert(list[i].0 == c.at.start);
        let got = match r {
            Expressed::Value(_, got) => got,
            _ => arbitrary(),
        };
        assert(list.contains((c.at.start, got)));
        let j = choose|j: int| 0 <= j < list.len() && list[j] == (c.at.start, got);
        assert(i == j);
        let t = term_in(r);
        let held = column(Value::Map(q.row), name);
        let may = meaning::value(q, of);
        lemma_not_settled(q, of, c);
        assert forall|x: means_as::Term| #[trigger] says_term(t.formal(), x) implies comes(
            w,
            x,
            at,
            may,
        ) by {
            assert(x == means_as::Term::Field(name, None));
            lemma_plain_comes(w, x, at);
            lemma_wider_worth(w, x, at, just(one(held)), may);
        }
    }
}

/// A call of a function that the query does not define is no constant.
proof fn lemma_not_settled(q: Asked, of: Expr, c: Call)
    requires
        of.says matches Says::Call(one) && one == c,
        meaning::own_function(c) is None,
    ensures
        constant(q, of) is None,
{
}

/// Of a call that is not told nothing is claimed.
pub(in crate::kql) proof fn lemma_untold_call(
    k: Kql,
    row0: Row,
    after: Kql,
    row1: Row,
    of: Expr,
    c: Call,
    r: Expressed,
)
    requires
        of.says matches Says::Call(one) && one == c,
        meaning::own_function(c) is None,
        row0.stands is None || !is_aggregate(c.name@),
        row0.aggregates is Some || !all_values(c.args@) || (is_way(
            None,
            k.s.follows().says().rows,
            c.name@,
            c.args@.len(),
        ) && choice_named(c.name@, c.args@.len()) is None && timed_by(c.name@, c.args@) is None
            && word_named(c.name@, c.args@.len()) is None && !reads_one(c) && !asks_type(c)
            && !looks_up(c)),
    ensures
        walks(k, row0, after, row1, of, r),
{
    assert forall|q: Asked, w: World, at: Scope|
        #![trigger asked(k, row0, q), asks(q, w, at)]
        asked(k, row0, q) && asks(q, w, at) implies !covered(q, of) by {
        let types = meaning::argument_types(q, of);
        assert(types.len() == c.args@.len());
        if is_way(None, q.rows, c.name@, types.len()) {
            lemma_no_way(q.rows, c.name@, types);
            let parts = values_of(c.args@);
            lemma_is_worded(
                q,
                c.name@,
                values_said(q, parts),
                types_said(q, parts),
                constants_said(q, parts),
            );
            if is_chosen(q, c.name@, values_of(c.args@)) {
                lemma_chosen_apart(q, c.name@, values_of(c.args@));
            }
        }
    }
}

/// `extract` of a type is the group, made that type.
pub(in crate::kql) proof fn lemma_a_typed_extract(
    k: Kql,
    row0: Row,
    after: Kql,
    row1: Row,
    of: Expr,
    c: Call,
    to: Type,
    inner: Expressed,
    term: Term,
)
    requires
        of.says matches Says::Call(one) && one == c,
        meaning::own_function(c) is None,
        all_values(c.args@),
        asks_type(c),
        bare_typeof(c.args@[3]) == Some(to),
        walks_typed(k, row0, after, row1, values_of(c.args@).take(3), to, inner, term),
    ensures
        walks(k, row0, after, row1, of, Expressed::Value(term, to)),
{
    let parts = values_of(c.args@);
    let three = parts.take(3);
    assert forall|q: Asked, w: World, at: Scope|
        #![trigger asked(k, row0, q), asks(q, w, at)]
        asked(k, row0, q) && asks(q, w, at) && covered(q, of) implies goes_with(
        unbound(q),
        k,
        after,
    ) && row1 == row0 && (ready(q, w, k, after) ==> means(
        Expressed::Value(term, to),
        q,
        w,
        at,
        of,
    )) by {
        lemma_typed_covered(q, of, c, to);
        assert forall|i: int| 0 <= i < three.len() implies covered(q, #[trigger] three[i]) by {
            assert(c.args@[i] is Of);
        }
        if ready(q, w, k, after) {
            let (vs, ts, cs) = (
                values_said(q, three),
                types_said(q, three),
                constants_said(q, three),
            );
            assert(fits_word(q, typed_word(to), vs, ts, cs));
            if let Expressed::Value(t, _) = inner {
                lemma_wider_worth_any(
                    w,
                    term,
                    at,
                    typed_value(q, to, vs, ts, cs),
                    meaning::value(q, of),
                );
            }
        }
    }
}

/// A name that KQL has a lowering of, with four arguments, is no other kind of call.
#[verifier::spinoff_prover]
proof fn lemma_extract_alone(
    q: Asked,
    name: Text,
    given: Seq<Argument>,
    args: Seq<Comes>,
    types: Seq<Type>,
    consts: Seq<Option<Value>>,
)
    requires
        name == "extract"@,
        given.len() == 4,
        types.len() == 4,
    ensures
        !is_known(q.rows, name, given, args, types, consts),
        choice_named(name, 4) is None,
        word_named(name, 4) is None,
        !meaning::calls::is_window(name),
        !meaning::calls::is_parse_json(name),
        !super::told_calls::is_a_row(name),
{
    reveal_strlit("extract");
    reveal_strlit("strcat");
    reveal_strlit("strcat_delim");
    reveal_strlit("row_number");
    reveal_strlit("row_cumsum");
    reveal_strlit("parse_json");
    reveal_strlit("todynamic");
    reveal_strlit("parsejson");
    reveal_strlit("prev");
    reveal_strlit("next");
    assert("strcat"@.len() != "extract"@.len() && "strcat_delim"@.len() != "extract"@.len());
    // A name that KQL has a lowering of is no row's.
    assert(crate::kql::calls::is_named(crate::kql::calls::Known::Extract, "extract"@));
    lemma_told_name(q.rows, name, types);
}

/// The ways in which a call with a type behind its arguments is covered.
spec fn extract_ways(q: Asked, of: Expr, c: Call) -> bool {
    ||| is_known(
        q.rows,
        c.name@,
        c.args@,
        meaning::arguments(q, of),
        meaning::argument_types(q, of),
        meaning::constants(q, c),
    )
    ||| is_chosen(q, c.name@, values_of(c.args@))
    ||| typed_by(c.args@) is None
    ||| is_reading(q, c)
    ||| fits_word(
        q,
        Wording::Extract,
        values_said(q, values_of(c.args@).take(3)),
        types_said(q, values_of(c.args@).take(3)),
        constants_said(q, values_of(c.args@).take(3)),
    )
}

#[verifier::spinoff_prover]
proof fn lemma_extract_ways(q: Asked, of: Expr, c: Call)
    requires
        covered(q, of),
        of.says matches Says::Call(one) && one == c,
        meaning::own_function(c) is None,
        asks_type(c),
    ensures
        q.group is None || !is_aggregate(c.name@),
        forall|i: int|
            0 <= i < 3 ==> (#[trigger] c.args@[i] matches Argument::Of(a) && covered(q, a)),
        extract_ways(q, of, c),
{
    super::stands::lemma_are_of_a_row();
}

/// Of these it is the last.
#[verifier::spinoff_prover]
proof fn lemma_extract_way(q: Asked, of: Expr, c: Call)
    requires
        extract_ways(q, of, c),
        asks_type(c),
        typed_by(c.args@) is Some,
        meaning::argument_types(q, of).len() == 4,
    ensures
        fits_word(
            q,
            Wording::Extract,
            values_said(q, values_of(c.args@).take(3)),
            types_said(q, values_of(c.args@).take(3)),
            constants_said(q, values_of(c.args@).take(3)),
        ),
{
    lemma_extract_alone(
        q,
        c.name@,
        c.args@,
        meaning::arguments(q, of),
        meaning::argument_types(q, of),
        meaning::constants(q, c),
    );
    if is_chosen(q, c.name@, values_of(c.args@)) {
        lemma_chosen_apart(q, c.name@, values_of(c.args@));
    }
}

/// What it is for such a call to be covered.
#[verifier::spinoff_prover]
proof fn lemma_extract_apart(q: Asked, of: Expr, c: Call)
    requires
        covered(q, of),
        of.says matches Says::Call(one) && one == c,
        meaning::own_function(c) is None,
        all_values(c.args@),
        asks_type(c),
    ensures
        q.group is None || !is_aggregate(c.name@),
        forall|i: int| 0 <= i < 3 ==> covered(q, #[trigger] values_of(c.args@)[i]),
        fits_word(
            q,
            Wording::Extract,
            values_said(q, values_of(c.args@).take(3)),
            types_said(q, values_of(c.args@).take(3)),
            constants_said(q, values_of(c.args@).take(3)),
        ),
{
    lemma_extract_ways(q, of, c);
    lemma_type_behind(c);
    assert(meaning::argument_types(q, of).len() == c.args@.len());
    lemma_extract_way(q, of, c);
    assert forall|i: int| 0 <= i < 3 implies covered(q, #[trigger] values_of(c.args@)[i]) by {
        assert(c.args@[i] is Of);
    }
}

proof fn lemma_type_behind(c: Call)
    requires
        asks_type(c),
    ensures
        typed_by(c.args@) == bare_typeof(c.args@[3]),
{
}

/// What KQL means by the call, of what each argument is said to be.
#[verifier::spinoff_prover]
proof fn lemma_typed_covered(q: Asked, of: Expr, c: Call, to: Type)
    requires
        covered(q, of),
        of.says matches Says::Call(one) && one == c,
        meaning::own_function(c) is None,
        all_values(c.args@),
        asks_type(c),
        bare_typeof(c.args@[3]) == Some(to),
    ensures
        forall|i: int| 0 <= i < 3 ==> covered(q, #[trigger] values_of(c.args@)[i]),
        fits_word(
            q,
            Wording::Extract,
            values_said(q, values_of(c.args@).take(3)),
            types_said(q, values_of(c.args@).take(3)),
            constants_said(q, values_of(c.args@).take(3)),
        ),
        type_of(q, of) == to,
        constant(q, of) is None,
        forall|f: Fate<Value>| #[trigger]
            typed_value(
                q,
                to,
                values_said(q, values_of(c.args@).take(3)),
                types_said(q, values_of(c.args@).take(3)),
                constants_said(q, values_of(c.args@).take(3)),
            )(f) ==> meaning::value(q, of)(f),
{
    lemma_extract_apart(q, of, c);
    lemma_typed_means(q, of, c, to);
}

/// The second half of it, which asks nothing of what is covered.
#[verifier::spinoff_prover]
proof fn lemma_typed_means(q: Asked, of: Expr, c: Call, to: Type)
    requires
        of.says matches Says::Call(one) && one == c,
        meaning::own_function(c) is None,
        all_values(c.args@),
        asks_type(c),
        bare_typeof(c.args@[3]) == Some(to),
        q.group is None || !is_aggregate(c.name@),
        fits_word(
            q,
            Wording::Extract,
            values_said(q, values_of(c.args@).take(3)),
            types_said(q, values_of(c.args@).take(3)),
            constants_said(q, values_of(c.args@).take(3)),
        ),
    ensures
        type_of(q, of) == to,
        constant(q, of) is None,
        forall|f: Fate<Value>| #[trigger]
            typed_value(
                q,
                to,
                values_said(q, values_of(c.args@).take(3)),
                types_said(q, values_of(c.args@).take(3)),
                constants_said(q, values_of(c.args@).take(3)),
            )(f) ==> meaning::value(q, of)(f),
{
    let three = values_of(c.args@).take(3);
    let types = meaning::argument_types(q, of);
    assert(types.len() == c.args@.len());
    lemma_extract_alone(
        q,
        c.name@,
        c.args@,
        meaning::arguments(q, of),
        types,
        meaning::constants(q, c),
    );
    lemma_arguments(q, of, c);
    let consts = meaning::constants(q, c);
    assert(meaning::arguments(q, of).take(3) =~= values_said(q, three));
    assert(meaning::argument_types(q, of).take(3) =~= types_said(q, three));
    assert(consts.take(3) =~= constants_said(q, three));
    assert(typed_by(c.args@) == Some(to));
    lemma_extract_of_a_type(
        q,
        meaning::arguments(q, of),
        meaning::argument_types(q, of),
        consts,
        meaning::writtens(q, c),
        to,
    );
    lemma_builtin_type(q, of, c);
    assert(consts[0] == meaning::constant_argument(q, c, 0));
    lemma_builtin(q, of, c);
}

/// What KQL means by such a call.
proof fn lemma_extract_of_a_type(
    q: Asked,
    args: Seq<Comes>,
    types: Seq<Type>,
    consts: Seq<Option<Value>>,
    written: Seq<bool>,
    to: Type,
)
    requires
        args.len() == 4,
        types.len() == 4,
        consts.len() == 4,
        fits_word(q, Wording::Extract, args.take(3), types.take(3), consts.take(3)),
    ensures
        meaning::calls::builtin_type(q.rows, "extract"@, types, consts[0], Some(to), q.columns)
            == to,
        forall|f: Fate<Value>| #[trigger]
            typed_value(q, to, args.take(3), types.take(3), consts.take(3))(f)
                ==> meaning::calls::builtin(q, "extract"@, args, types, consts, written, Some(to))(
                f,
            ),
{
}

/// What it is for a call to be covered.
proof fn lemma_call_covered(q: Asked, of: Expr, c: Call)
    requires
        !looks_up(c),
        covered(q, of),
        q.group is None || !is_aggregate(c.name@),
        of.says matches Says::Call(one) && one == c,
        choice_named(c.name@, c.args@.len()) is None,
        meaning::own_function(c) is None,
        word_named(c.name@, c.args@.len()) is None,
        !reads_one(c),
        !asks_type(c),
    ensures
        forall|i: int| 0 <= i < c.args@.len() ==> covered(q, #[trigger] values_of(c.args@)[i]),
        is_known(
            q.rows,
            c.name@,
            c.args@,
            meaning::arguments(q, of),
            meaning::argument_types(q, of),
            meaning::constants(q, c),
        ),
{
    if is_chosen(q, c.name@, values_of(c.args@)) {
        lemma_chosen_apart(q, c.name@, values_of(c.args@));
    }
    let parts = values_of(c.args@);
    lemma_is_worded(
        q,
        c.name@,
        values_said(q, parts),
        types_said(q, parts),
        constants_said(q, parts),
    );
    assert forall|i: int| 0 <= i < c.args@.len() implies covered(q, #[trigger] parts[i]) by {
        assert(c.args@[i] is Of);
    }
}

/// The values, the types and the constants of the arguments of a call are those of the values
/// it is given.
proof fn lemma_arguments(q: Asked, of: Expr, c: Call)
    requires
        of.says matches Says::Call(one) && one == c,
        all_values(c.args@),
    ensures
        meaning::arguments(q, of) =~= values_of(c.args@).map_values(
            |one: Expr| meaning::value(q, one),
        ),
        meaning::argument_types(q, of) =~= values_of(c.args@).map_values(
            |one: Expr| type_of(q, one),
        ),
        meaning::constants(q, c) =~= values_of(c.args@).map_values(|one: Expr| constant(q, one)),
{
    assert forall|i: int| 0 <= i < c.args@.len() implies #[trigger] c.args@[i] is Of by {}
}

/// The type of a call of a function that the query does not define.
pub(in crate::kql) proof fn lemma_builtin_type(q: Asked, of: Expr, c: Call)
    requires
        of.says matches Says::Call(one) && one == c,
        meaning::own_function(c) is None,
        q.group is None || !is_aggregate(c.name@),
    ensures
        type_of(q, of) == meaning::calls::builtin_type(
            q.rows,
            c.name@,
            meaning::argument_types(q, of),
            meaning::constant_argument(q, c, 0),
            typed_by(c.args@),
            q.columns,
        ),
        constant(q, of) is None,
{
    assert(type_of(q, of) == meaning::call_type(q, of));
}

/// What a call of a function that the query does not define comes to.
pub(in crate::kql) proof fn lemma_builtin(q: Asked, of: Expr, c: Call)
    requires
        of.says matches Says::Call(one) && one == c,
        all_values(c.args@),
        meaning::own_function(c) is None,
        q.group is None || !is_aggregate(c.name@),
        !meaning::calls::is_window(c.name@),
        !meaning::calls::is_parse_json(c.name@),
    ensures
        forall|f: Fate<Value>| #[trigger]
            meaning::calls::builtin(
                q,
                c.name@,
                meaning::arguments(q, of),
                meaning::argument_types(q, of),
                meaning::constants(q, c),
                meaning::writtens(q, c),
                typed_by(c.args@),
            )(f) ==> meaning::value(q, of)(f),
{
    assert(meaning::value(q, of) == meaning::plain(q, of));
    assert(meaning::plain(q, of) == meaning::call(q, of));
}

/// What KQL means by a call that is covered.
proof fn lemma_call_means(q: Asked, of: Expr, c: Call)
    requires
        of.says matches Says::Call(one) && one == c,
        all_values(c.args@),
        is_told_so(q.rows, c.name@, meaning::argument_types(q, of), meaning::constants(q, c)),
        meaning::own_function(c) is None,
        q.group is None || !is_aggregate(c.name@),
    ensures
        type_of(q, of) == told_type(q.rows, c.name@, meaning::argument_types(q, of)),
        constant(q, of) is None,
        forall|f: Fate<Value>| #[trigger]
            told(
                q,
                c.name@,
                meaning::arguments(q, of),
                meaning::argument_types(q, of),
                meaning::constants(q, c),
            )(f) ==> meaning::value(q, of)(f),
{
    lemma_arguments(q, of, c);
    let consts = meaning::constants(q, c);
    lemma_told(
        q,
        c.name@,
        meaning::arguments(q, of),
        meaning::argument_types(q, of),
        consts,
        meaning::writtens(q, c),
        typed_by(c.args@),
    );
    assert(meaning::constant_argument(q, c, 0) == consts[0]);
    lemma_builtin_type(q, of, c);
    lemma_builtin(q, of, c);
}

/// What KQL means by a call of a function of times that is covered.
pub(in crate::kql) proof fn lemma_timed_means(q: Asked, of: Expr, c: Call, timed: Timed)
    requires
        of.says matches Says::Call(one) && one == c,
        all_values(c.args@),
        timed_by(c.name@, c.args@) == Some(timed),
        times_told(timed, meaning::argument_types(q, of), meaning::constants(q, c)),
        meaning::own_function(c) is None,
        q.group is None || !is_aggregate(c.name@),
    ensures
        type_of(q, of) == times_type(timed, meaning::argument_types(q, of)),
        constant(q, of) is None,
        forall|f: Fate<Value>| #[trigger]
            times_say(
                q,
                timed,
                meaning::arguments(q, of),
                meaning::argument_types(q, of),
                meaning::constants(q, c),
            )(f) ==> meaning::value(q, of)(f),
{
    lemma_arguments(q, of, c);
    let consts = meaning::constants(q, c);
    if c.args@.len() > 0 {
        assert(meaning::constant_argument(q, c, 0) == consts[0]);
    }
    lemma_times(
        q,
        c.name@,
        c.args@,
        meaning::arguments(q, of),
        meaning::argument_types(q, of),
        consts,
        meaning::writtens(q, c),
        typed_by(c.args@),
    );
    lemma_builtin_type(q, of, c);
    lemma_builtin(q, of, c);
}

/// A call that is told comes to what KQL means by it.
pub(in crate::kql) proof fn lemma_a_call(
    k: Kql,
    row0: Row,
    after: Kql,
    row1: Row,
    of: Expr,
    c: Call,
    made: Seq<(Term, Type)>,
    r: (Term, Type),
)
    requires
        !looks_up(c),
        row0.stands is None || !is_aggregate(c.name@),
        of.says matches Says::Call(one) && one == c,
        all_values(c.args@),
        choice_named(c.name@, c.args@.len()) is None,
        word_named(c.name@, c.args@.len()) is None,
        !reads_one(c),
        walks_terms(k, row0, after, row1, values_of(c.args@), made),
        timed_by(c.name@, c.args@) is None,
        is_the_call(k.s.follows().says().rows, c.name@, made, r),
        meaning::own_function(c) is None,
        !asks_type(c),
    ensures
        walks_term(k, row0, after, row1, of, r),
{
    let parts = values_of(c.args@);
    assert forall|q: Asked, w: World, at: Scope|
        #![trigger asked(k, row0, q), asks(q, w, at)]
        asked(k, row0, q) && asks(q, w, at) && covered(q, of) implies goes_with(
        unbound(q),
        k,
        after,
    ) && row1 == row0 && (ready(q, w, k, after) ==> means_term(r, q, w, at, of)) by {
        lemma_call_covered(q, of, c);
        lemma_arguments(q, of, c);
        if ready(q, w, k, after) {
            let vs = meaning::arguments(q, of);
            let ts = meaning::argument_types(q, of);
            let cs = meaning::constants(q, c);
            assert forall|i: int| 0 <= i < made.len() implies worth_any(
                w,
                (#[trigger] made[i]).0,
                at,
                vs[i],
            ) && made[i].1 == ts[i] && constant_in(made[i].0) == cs[i] && (cs[i] is Some
                || no_constant(made[i].0.formal())) by {
                assert(means_term(made[i], q, w, at, parts[i]));
            }
            assert(types_in(made) =~= ts);
            assert(consts_in(made) =~= cs);
            assert(all_worth(w, at, made, vs));
            lemma_call_means(q, of, c);
            lemma_wider_worth_any(w, r.0, at, told(q, c.name@, vs, ts, cs), meaning::value(q, of));
        }
    }
}

/// The same of a call of a function of times.
pub(in crate::kql) proof fn lemma_a_timed_call(
    k: Kql,
    row0: Row,
    after: Kql,
    row1: Row,
    of: Expr,
    c: Call,
    timed: Timed,
    made: Seq<(Term, Type)>,
    r: (Term, Type),
)
    requires
        !looks_up(c),
        row0.stands is None || !is_aggregate(c.name@),
        of.says matches Says::Call(one) && one == c,
        all_values(c.args@),
        choice_named(c.name@, c.args@.len()) is None,
        walks_terms(k, row0, after, row1, values_of(c.args@), made),
        timed_by(c.name@, c.args@) == Some(timed),
        is_the_time(k.s.follows().says().rows, timed, made, r),
        meaning::own_function(c) is None,
        !asks_type(c),
    ensures
        walks_term(k, row0, after, row1, of, r),
{
    let parts = values_of(c.args@);
    assert forall|q: Asked, w: World, at: Scope|
        #![trigger asked(k, row0, q), asks(q, w, at)]
        asked(k, row0, q) && asks(q, w, at) && covered(q, of) implies goes_with(
        unbound(q),
        k,
        after,
    ) && row1 == row0 && (ready(q, w, k, after) ==> means_term(r, q, w, at, of)) by {
        lemma_call_covered(q, of, c);
        lemma_arguments(q, of, c);
        if ready(q, w, k, after) {
            let vs = meaning::arguments(q, of);
            let ts = meaning::argument_types(q, of);
            let cs = meaning::constants(q, c);
            assert forall|i: int| 0 <= i < made.len() implies worth_any(
                w,
                (#[trigger] made[i]).0,
                at,
                vs[i],
            ) && made[i].1 == ts[i] && constant_in(made[i].0) == cs[i] && (cs[i] is Some
                || no_constant(made[i].0.formal())) by {
                assert(means_term(made[i], q, w, at, parts[i]));
            }
            assert(types_in(made) =~= ts);
            assert(consts_in(made) =~= cs);
            assert(all_worth(w, at, made, vs));
            lemma_timed_means(q, of, c, timed);
            lemma_wider_worth_any(
                w,
                r.0,
                at,
                times_say(q, timed, vs, ts, cs),
                meaning::value(q, of),
            );
        }
    }
}

/// A call that reads one value as JSON comes to what KQL means by it.
pub(in crate::kql) proof fn lemma_a_json_call(
    k: Kql,
    row0: Row,
    after: Kql,
    row1: Row,
    of: Expr,
    c: Call,
    a: Expr,
    r: (Term, Type),
)
    requires
        row0.stands is None || !is_aggregate(c.name@),
        of.says matches Says::Call(one) && one == c,
        meaning::own_function(c) is None,
        reads_one(c),
        c.args@[0] == Argument::Of(a),
        walks_json(k, row0, after, row1, a, r),
    ensures
        walks(k, row0, after, row1, of, Expressed::Value(r.0, r.1)),
{
    assert forall|q: Asked| #[trigger]
        covered(q, of) && (q.group is None || !is_aggregate(c.name@)) implies covered(q, a)
        && is_read(q, a) && meaning::own_function(c) is None by {
        lemma_json_covered(q, of, c);
        assert(c.args@[0] is Of);
    }
    lemma_a_reading(k, row0, after, row1, of, c, a, r);
}

/// What it is for a call that reads one value as JSON to be covered.
proof fn lemma_json_covered(q: Asked, of: Expr, c: Call)
    requires
        covered(q, of),
        q.group is None || !is_aggregate(c.name@),
        of.says matches Says::Call(one) && one == c,
        meaning::own_function(c) is None,
        reads_one(c),
    ensures
        is_reading(q, c),
{
    let parts = values_of(c.args@);
    let types = meaning::argument_types(q, of);
    lemma_json_is_no_row(c.name@);
    lemma_told_name(q.rows, c.name@, types);
    lemma_timed_apart(c.name@, c.args@);
    lemma_worded_apart(c.name@, 1);
    if is_chosen(q, c.name@, parts) {
        lemma_chosen_apart(q, c.name@, parts);
    }
    lemma_is_worded(
        q,
        c.name@,
        values_said(q, parts),
        types_said(q, parts),
        constants_said(q, parts),
    );
}

/// Whether the list of an `array_slice` is one that the query settles, where the query itself
/// writes it: an element of a `dynamic(…)` is not, and a module may read it as a list of one.
pub(in crate::kql) open spec fn settles_its_list(q: Asked, c: Call) -> bool {
    c.name@ == "array_slice"@ ==> (meaning::written_argument(q, c, 0)
        ==> meaning::constant_argument(q, c, 0) is Some)
}

/// A call that is worded comes to what KQL means by it.
pub(in crate::kql) proof fn lemma_a_word(
    k: Kql,
    row0: Row,
    after: Kql,
    row1: Row,
    of: Expr,
    c: Call,
    word: Wording,
    r: Expressed,
)
    requires
        !looks_up(c),
        row0.stands is None || !is_aggregate(c.name@),
        of.says matches Says::Call(one) && one == c,
        meaning::own_function(c) is None,
        all_values(c.args@),
        word_named(c.name@, c.args@.len()) == Some(word),
        walks_word(k, row0, after, row1, word, values_of(c.args@), r),
    ensures
        walks(k, row0, after, row1, of, r),
{
    let parts = values_of(c.args@);
    assert forall|q: Asked, w: World, at: Scope|
        #![trigger asked(k, row0, q), asks(q, w, at)]
        asked(k, row0, q) && asks(q, w, at) && covered(q, of) implies goes_with(
        unbound(q),
        k,
        after,
    ) && row1 == row0 && (ready(q, w, k, after) ==> means(r, q, w, at, of)) by {
        lemma_word_covered(q, of, c, word);
        assert(goes_with(unbound(q), k, after));
        if ready(q, w, k, after) {
            let (vs, ts, cs) = (
                values_said(q, parts),
                types_said(q, parts),
                constants_said(q, parts),
            );
            let more = meaning::value(q, of);
            if let Expressed::Value(t, _) = r {
                lemma_wider_worth_any(w, t, at, word_value(q, word, vs, ts, cs), more);
            }
        }
    }
}

/// What it is for a call that is worded to be covered, and what KQL means by it.
proof fn lemma_word_covered(q: Asked, of: Expr, c: Call, word: Wording)
    requires
        covered(q, of),
        q.group is None || !is_aggregate(c.name@),
        of.says matches Says::Call(one) && one == c,
        meaning::own_function(c) is None,
        all_values(c.args@),
        word_named(c.name@, c.args@.len()) == Some(word),
    ensures
        forall|i: int| 0 <= i < c.args@.len() ==> covered(q, #[trigger] values_of(c.args@)[i]),
        fits_word(
            q,
            word,
            values_said(q, values_of(c.args@)),
            types_said(q, values_of(c.args@)),
            constants_said(q, values_of(c.args@)),
        ),
        type_of(q, of) == word_type(word),
        constant(q, of) is None,
        forall|f: Fate<Value>| #[trigger]
            word_value(
                q,
                word,
                values_said(q, values_of(c.args@)),
                types_said(q, values_of(c.args@)),
                constants_said(q, values_of(c.args@)),
            )(f) ==> meaning::value(q, of)(f),
{
    let parts = values_of(c.args@);
    let (vs, ts, cs) = (values_said(q, parts), types_said(q, parts), constants_said(q, parts));
    let consts = meaning::constants(q, c);
    lemma_worded_apart(c.name@, c.args@.len());
    lemma_told_name(q.rows, c.name@, meaning::argument_types(q, of));
    lemma_timed_apart(c.name@, c.args@);
    if is_chosen(q, c.name@, parts) {
        lemma_chosen_apart(q, c.name@, parts);
    }
    lemma_is_worded(q, c.name@, vs, ts, cs);
    lemma_arguments(q, of, c);
    assert(meaning::arguments(q, of) =~= vs);
    assert(meaning::argument_types(q, of) =~= ts);
    assert(consts =~= cs);
    assert forall|i: int| 0 <= i < c.args@.len() implies covered(q, #[trigger] parts[i]) by {
        assert(c.args@[i] is Of);
    }
    assert forall|i: int| 0 <= i < vs.len() implies (cs[i] matches Some(one) ==> #[trigger] vs[i]
        == just(one)) by {
        if cs[i] is Some {
            lemma_settled_value(q, parts[i]);
        }
    }
    assert(settles_its_list(q, c));
    lemma_slice_named(c.name@, c.args@.len());
    assert(meaning::writtens(q, c)[0] == meaning::written_argument(q, c, 0));
    assert(cs[0] == meaning::constant_argument(q, c, 0));
    lemma_word_means(q, c.name@, word, vs, ts, cs, meaning::writtens(q, c), typed_by(c.args@));
    lemma_builtin_type(q, of, c);
    lemma_builtin(q, of, c);
}

/// A call that asks of a value comes to what KQL means by it.
pub(in crate::kql) proof fn lemma_a_choice(
    k: Kql,
    row0: Row,
    after: Kql,
    row1: Row,
    of: Expr,
    c: Call,
    choice: Choice,
    r: Expressed,
)
    requires
        !looks_up(c),
        row0.stands is None || !is_aggregate(c.name@),
        of.says matches Says::Call(one) && one == c,
        all_values(c.args@),
        choice_named(c.name@, c.args@.len()) == Some(choice),
        walks_choice(k, row0, after, row1, choice, values_of(c.args@), r),
        meaning::own_function(c) is None,
    ensures
        walks(k, row0, after, row1, of, r),
{
    assert forall|q: Asked, w: World, at: Scope|
        #![trigger asked(k, row0, q), asks(q, w, at)]
        asked(k, row0, q) && asks(q, w, at) && covered(q, of) implies goes_with(
        unbound(q),
        k,
        after,
    ) && row1 == row0 && (ready(q, w, k, after) ==> means(r, q, w, at, of)) by {
        lemma_choice_covered(q, of, c, choice);
        assert(goes_with(unbound(q), k, after));
        if ready(q, w, k, after) {
            lemma_choice_made(q, w, at, of, c, choice, r);
        }
    }
}

/// What comes to what is chosen is what the call means.
proof fn lemma_choice_made(
    q: Asked,
    w: World,
    at: Scope,
    of: Expr,
    c: Call,
    choice: Choice,
    r: Expressed,
)
    requires
        of.says matches Says::Call(one) && one == c,
        all_values(c.args@),
        choice_named(c.name@, c.args@.len()) == Some(choice),
        meaning::own_function(c) is None,
        q.group is None || !is_aggregate(c.name@),
        made_choice(r, q, w, at, choice, values_of(c.args@)),
    ensures
        means(r, q, w, at, of),
{
    let parts = values_of(c.args@);
    assert(!is_test(of));
    match r {
        Expressed::Test(p) => {
            lemma_choice_means(q, of, c, choice);
            lemma_wider_may_be(
                w,
                p,
                at,
                choice_may(q, choice, parts),
                truths(meaning::value(q, of)),
            );
        },
        Expressed::Value(t, _) => {
            lemma_value_chosen(q, of, c, choice);
            lemma_wider_worth_any(w, t, at, choice_value(q, choice, parts), meaning::value(q, of));
        },
    }
}

/// What KQL means by a call that chooses a value.
pub(in crate::kql) proof fn lemma_value_chosen(q: Asked, of: Expr, c: Call, choice: Choice)
    requires
        !looks_up(c),
        of.says matches Says::Call(one) && one == c,
        all_values(c.args@),
        choice_named(c.name@, c.args@.len()) == Some(choice),
        !is_asking(choice),
        meaning::own_function(c) is None,
        q.group is None || !is_aggregate(c.name@),
    ensures
        type_of(q, of) == choice_type(q, choice, values_of(c.args@)),
        constant(q, of) is None,
        forall|f: Fate<Value>| #[trigger]
            choice_value(q, choice, values_of(c.args@))(f) ==> meaning::value(q, of)(f),
{
    let parts = values_of(c.args@);
    lemma_arguments(q, of, c);
    let consts = meaning::constants(q, c);
    assert(meaning::arguments(q, of) =~= values_said(q, parts));
    assert(meaning::argument_types(q, of) =~= types_said(q, parts));
    lemma_chooses(q, c.name@, choice, parts, consts, meaning::writtens(q, c), typed_by(c.args@));
    lemma_builtin_type(q, of, c);
    lemma_builtin(q, of, c);
}

/// What it is for a call that asks of a value to be covered.
proof fn lemma_choice_covered(q: Asked, of: Expr, c: Call, choice: Choice)
    requires
        covered(q, of),
        q.group is None || !is_aggregate(c.name@),
        of.says matches Says::Call(one) && one == c,
        choice_named(c.name@, c.args@.len()) == Some(choice),
        meaning::own_function(c) is None,
    ensures
        forall|i: int| 0 <= i < c.args@.len() ==> covered(q, #[trigger] values_of(c.args@)[i]),
        fits_choice(q, choice, values_of(c.args@)),
{
    let parts = values_of(c.args@);
    assert forall|i: int| 0 <= i < c.args@.len() implies covered(q, #[trigger] parts[i]) by {
        assert(c.args@[i] is Of);
    }
    lemma_chosen_untimed(c.name@, c.args@);
    lemma_worded_apart(c.name@, c.args@.len());
    lemma_is_worded(
        q,
        c.name@,
        values_said(q, parts),
        types_said(q, parts),
        constants_said(q, parts),
    );
    let types = meaning::argument_types(q, of);
    lemma_a_choice_fits(q, c.name@, parts, choice, types, meaning::constants(q, c));
}

/// What KQL means by such a call.
pub(in crate::kql) proof fn lemma_choice_means(q: Asked, of: Expr, c: Call, choice: Choice)
    requires
        of.says matches Says::Call(one) && one == c,
        all_values(c.args@),
        choice_named(c.name@, c.args@.len()) == Some(choice),
        is_asking(choice),
        meaning::own_function(c) is None,
        q.group is None || !is_aggregate(c.name@),
    ensures
        type_of(q, of) == Type::Bool,
        constant(q, of) is None,
        forall|t: Fate<Truth>| #[trigger]
            choice_may(q, choice, values_of(c.args@))(t) ==> truths(meaning::value(q, of))(t),
{
    let parts = values_of(c.args@);
    lemma_arguments(q, of, c);
    let consts = meaning::constants(q, c);
    let stated = meaning::writtens(q, c);
    let typed = typed_by(c.args@);
    assert(meaning::arguments(q, of) =~= values_said(q, parts));
    assert(meaning::argument_types(q, of) =~= types_said(q, parts));
    lemma_asks(q, c.name@, choice, parts, consts, stated, typed);
    lemma_builtin_type(q, of, c);
    lemma_builtin(q, of, c);
    let may = choice_may(q, choice, parts);
    assert forall|t: Fate<Truth>| #[trigger] may(t) implies truths(meaning::value(q, of))(t) by {
        assert(told_value(may)(as_value(t)));
    }
}

/// `a.b` comes to what KQL means by it; `made` is the value as a `dynamic`, the name and the
/// member.
pub(in crate::kql) proof fn lemma_a_member(
    k: Kql,
    row0: Row,
    after: Kql,
    row1: Row,
    of: Expr,
    a: Expr,
    value: (Term, Type),
    made: (Term, Term, Term),
)
    requires
        of.says matches Says::Member(one, name) && *one == a && forall|x: means_as::Term|
         #[trigger]
            says_term(made.1.formal(), x) ==> x == means_as::Term::Const(Value::Str(name@)),
        walks_term(k, row0, after, row1, a, value),
        is_converted(after.s.follows().says().rows, value.0, value.1, Type::Dyn, made.0),
        is_member(made.0, made.1, made.2),
    ensures
        walks_term(k, row0, after, row1, of, (made.2, Type::Dyn)),
{
    assert forall|q: Asked, w: World, at: Scope|
        #![trigger asked(k, row0, q), asks(q, w, at)]
        asked(k, row0, q) && asks(q, w, at) && covered(q, of) implies goes_with(
        unbound(q),
        k,
        after,
    ) && row1 == row0 && (ready(q, w, k, after) ==> means_term(
        (made.2, Type::Dyn),
        q,
        w,
        at,
        of,
    )) by {
        if ready(q, w, k, after) {
            let name = match of.says {
                Says::Member(_, name) => name@,
                _ => arbitrary(),
            };
            let v = meaning::value(q, a);
            assert(means_term(value, q, w, at, a));
            assert(worth_any(w, value.0, at, v));
            assert(worth_any(w, made.0, at, v));
            lemma_text_worth(w, made.1, at, name);
            assert(worth_any(w, made.2, at, looked(v, name)));
            let more = meaning::value(q, of);
            assert(more == meaning::values::member(v, type_of(q, a), false, name));
            assert forall|out: Fate<Value>| #[trigger] looked(v, name)(out) implies more(out) by {
                lemma_looked_means(v, type_of(q, a), name, out);
            }
            lemma_wider_worth_any(w, made.2, at, looked(v, name), more);
        }
    }
}

/// `a[b]`, `b` a number or a name that the query writes.
pub(in crate::kql) proof fn lemma_an_element(
    k: Kql,
    row0: Row,
    after: Kql,
    row1: Row,
    of: Expr,
    value: (Term, Type),
    index: (Term, Type),
    object: Term,
    r: Term,
)
    requires
        of.says matches Says::Index(a, b) && walks_terms(
            k,
            row0,
            after,
            row1,
            seq![*a, *b],
            seq![value, index],
        ),
        is_converted(after.s.follows().says().rows, value.0, value.1, Type::Dyn, object),
        finds_element(object, index, r),
    ensures
        walks_term(k, row0, after, row1, of, (r, Type::Dyn)),
{
    let (a, b) = match of.says {
        Says::Index(a, b) => (*a, *b),
        _ => arbitrary(),
    };
    let (parts, made) = (seq![a, b], seq![value, index]);
    assert forall|q: Asked, w: World, at: Scope|
        #![trigger asked(k, row0, q), asks(q, w, at)]
        asked(k, row0, q) && asks(q, w, at) && covered(q, of) implies goes_with(
        unbound(q),
        k,
        after,
    ) && row1 == row0 && (ready(q, w, k, after) ==> means_term((r, Type::Dyn), q, w, at, of)) by {
        assert(parts[0] == a && parts[1] == b && made[0] == value && made[1] == index);
        if ready(q, w, k, after) {
            let v = meaning::value(q, a);
            assert(means_term(made[0], q, w, at, parts[0]));
            assert(means_term(made[1], q, w, at, parts[1]));
            assert(worth_any(w, value.0, at, v));
            assert(worth_any(w, object, at, v));
            lemma_settled_value(q, b);
            let key = constant(q, b)->0;
            let more = meaning::value(q, of);
            let written = meaning::written_here(q, a);
            assert(more == meaning::values::indexed(v, type_of(q, a), written, just(key)));
            if let Value::Int(n) = key {
                assert(worth_any(w, r, at, picked(v, n)));
                assert forall|out: Fate<Value>| #[trigger] picked(v, n)(out) implies more(out) by {
                    lemma_picked_means(v, type_of(q, a), n, out);
                }
                lemma_wider_worth_any(w, r, at, picked(v, n), more);
            }
            if let Value::Str(name) = key {
                assert(worth_any(w, index.0, at, just(Value::Str(name))));
                assert(worth_any(w, r, at, looked(v, name)));
                assert forall|out: Fate<Value>| #[trigger] looked(v, name)(out) implies more(
                    out,
                ) by {
                    lemma_named_means(v, type_of(q, a), name, out);
                }
                lemma_wider_worth_any(w, r, at, looked(v, name), more);
            }
        }
    }
}

/// What the meaning says of the first `n` signs of a chain is what they come to from the left.
proof fn lemma_chain_from_left(q: Asked, e: Expr, n: nat)
    requires
        e.says is Chain,
        n <= signs_of(e).len(),
    ensures
        meaning::chain_type(q, e, n) == type_after(signs_of(e), types_of(q, e), n),
        meaning::chain(q, e, n) == summed(
            q,
            signs_of(e),
            parts_of(e).map_values(|one: Expr| meaning::value(q, one)),
            types_of(q, e),
            parts_of(e).map_values(|one: Expr| constant(q, one)),
            n,
        ),
    decreases n,
{
    if let Says::Chain(first, rest) = e.says {
        if n > 0 {
            lemma_chain_from_left(q, e, (n - 1) as nat);
            assert(parts_of(e)[n as int] == rest@[n - 1].1);
            assert(signs_of(e)[n - 1] == rest@[n - 1].0);
        } else {
            assert(parts_of(e)[0] == *first);
        }
    }
}

/// Arithmetic comes to what the query means by it.
pub(in crate::kql) proof fn lemma_chain(
    k: Kql,
    row0: Row,
    after: Kql,
    row1: Row,
    of: Expr,
    made: Seq<(Term, Type)>,
    r: (Term, Type),
)
    requires
        of.says is Chain,
        walks_terms(k, row0, after, row1, parts_of(of), made),
        operates(signs_of(of), types_in(made)) && 0 < signs_of(of).len() <= super::DEEPEST ==> {
            &&& r.1 == type_after(signs_of(of), types_in(made), signs_of(of).len())
            &&& no_constant(r.0.formal())
            &&& forall|q: Asked, w: World, at: Scope, vs: Seq<Comes>|
                #![trigger asks(q, w, at), all_worth(w, at, made, vs)]
                q.rows == after.s.follows().says().rows && asks(q, w, at) && all_worth(
                    w,
                    at,
                    made,
                    vs,
                ) ==> worth_any(
                    w,
                    r.0,
                    at,
                    summed(
                        q,
                        signs_of(of),
                        vs,
                        types_in(made),
                        constants_in(made),
                        signs_of(of).len(),
                    ),
                )
        },
    ensures
        walks_term(k, row0, after, row1, of, r),
{
    hide(covered);
    let (parts, signs) = (parts_of(of), signs_of(of));
    assert forall|q: Asked, w: World, at: Scope|
        #![trigger asked(k, row0, q), asks(q, w, at)]
        asked(k, row0, q) && asks(q, w, at) && covered(q, of) implies goes_with(
        unbound(q),
        k,
        after,
    ) && row1 == row0 && (ready(q, w, k, after) ==> means_term(r, q, w, at, of)) by {
        lemma_parts_covered(q, of);
        if ready(q, w, k, after) {
            let vs = parts.map_values(|one: Expr| meaning::value(q, one));
            let cs = parts.map_values(|one: Expr| constant(q, one));
            assert forall|i: int| 0 <= i < made.len() implies worth_any(
                w,
                (#[trigger] made[i]).0,
                at,
                vs[i],
            ) && made[i].1 == types_of(q, of)[i] && constant_in(made[i].0) == cs[i] by {
                assert(means_term(made[i], q, w, at, parts[i]));
            }
            assert(types_in(made) =~= types_of(q, of));
            assert(constants_in(made) =~= cs);
            assert(all_worth(w, at, made, vs));
            lemma_chain_from_left(q, of, signs.len());
            lemma_wider_worth_any(
                w,
                r.0,
                at,
                meaning::chain(q, of, signs.len()),
                meaning::value(q, of),
            );
        }
    }
}

/// The values of a chain that is covered are.
proof fn lemma_parts_covered(q: Asked, of: Expr)
    requires
        covered(q, of),
        of.says is Chain,
    ensures
        forall|i: int| 0 <= i < parts_of(of).len() ==> covered(q, #[trigger] parts_of(of)[i]),
        0 < signs_of(of).len() <= super::DEEPEST,
        operates(signs_of(of), types_of(q, of)),
{
    if let Says::Chain(first, rest) = of.says {
        assert forall|i: int| 0 <= i < parts_of(of).len() implies covered(
            q,
            #[trigger] parts_of(of)[i],
        ) by {
            if i > 0 {
                assert(parts_of(of)[i] == rest@[i - 1].1);
            }
        }
    }
}

/// Of a sum in pairs nothing is claimed but that the walk goes on.
pub(in crate::kql) proof fn lemma_long_sum(
    k: Kql,
    row0: Row,
    after: Kql,
    row1: Row,
    of: Expr,
    made: Seq<(Term, Type)>,
    r: Expressed,
)
    requires
        of.says is Chain,
        walks_terms(k, row0, after, row1, parts_of(of), made),
        adds_in_pairs(signs_of(of), types_in(made)),
    ensures
        walks(k, row0, after, row1, of, r),
{
    assert forall|q: Asked, w: World, at: Scope|
        #![trigger asked(k, row0, q), asks(q, w, at)]
        asked(k, row0, q) && asks(q, w, at) && covered(q, of) implies goes_with(
        unbound(q),
        k,
        after,
    ) && row1 == row0 && (ready(q, w, k, after) ==> means(r, q, w, at, of)) by {
        lemma_parts_covered(q, of);
        if ready(q, w, k, after) {
            assert forall|i: int| 0 <= i < made.len() implies #[trigger] types_in(made)[i]
                == types_of(q, of)[i] by {
                assert(means_term(made[i], q, w, at, parts_of(of)[i]));
            }
            assert(types_in(made) =~= types_of(q, of));
        }
    }
}

/// What is covered is met: `N == 5`, `N` a column of type `long` whose value is no list, is.
proof fn lemma_a_number_is_covered(q: Asked, e: Expr, left: Expr, right: Expr)
    requires
        q.group is None,
        e.says matches Says::Compare(op, l, h) && op@ == "=="@ && *l == left && *h == right,
        left.says matches Says::Name(name) && found(q.columns, name.text@) == Some(Type::Long)
            && doubled(name.text@) == name.text@,
        right.says matches Says::Literal(of) && of.value == Some((Constant::Int(5), Type::Long)),
        no_list(meaning::value(q, left), false),
    ensures
        covered(q, e),
{
    assert(covered(q, left));
    assert(covered(q, right));
    let (a, b) = (meaning::value(q, left), meaning::value(q, right));
    assert(constant(q, left) is None);
    assert(b == just(Value::Int(5)));
    assert(no_list(b, false)) by {
        assert(one(Value::Int(5)) == Value::Int(5));
    }
    assert(brought_of(q, "=="@, a, Type::Long, b, Type::Long) == Some((a, b)));
    assert(compares(q, "=="@, left, right));
}

} // verus!
