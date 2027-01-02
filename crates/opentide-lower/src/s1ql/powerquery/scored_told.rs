//! What the groups of a `top` come to: a row for each, with its keys and its score, which is an
//! estimate where the query asks for one ([`scored`]).
//!
//! Only ghost code: a normal build has none of it.
use opentide_s1ql::hunt::{Gives, Top, Window};
use opentide_semantics::aggregate::{
    AggregateOf, aggregate, aggregated, exact, items_of, own_scope, rows_in, values_in_turn,
};
use opentide_semantics::canonical::{get, has_key};
use opentide_semantics::env::{Scope, Site, Stop, Table as Tuples, each_row};
use opentide_semantics::form::{self, readers};
use opentide_semantics::json as formal;
use opentide_semantics::kept_columns::{lemma_listed, lemma_over};
use opentide_semantics::meaning::{World, table as gives_table};
use opentide_semantics::module as means;
use opentide_semantics::reading::each_row_same;
use opentide_semantics::value::{
    Record, Text, Value, holds as has_name, lemma_one_is_settled, one, over, value_at,
};
use vstd::prelude::*;

use super::flows::{
    Hunting, Knows, carries, flow_of, found_at, hunted, is_ours, is_plain, made_at, makes,
    may_be_put, neat, nth_name, plain, starts,
};
use super::group_told::{
    aggs_named, aggs_say, all_set, always_gives, becomes, but_for, drafted, fit_together, gave,
    gave_at, group_holds, grouped_at, grouped_so, keys_read, node_gave, own_column, passed,
    passes_on, past_most, read_off, read_rows, rows_of, says_agg, says_written, sets_values,
    top_read,
};
use super::grouped_told::{
    is_with, lemma_beside_column, lemma_gave_group, lemma_gives_put, lemma_groups_are,
    lemma_members, lemma_one_worth, lemma_set_over, lemma_under, lemma_with_rows, reads_set,
    set_rows,
};
use super::meaning::groups::{
    allowed, gives, is_key, is_partial, is_score, members, nan, of_group, scored_at, shown_key,
    top_is_box, top_names,
};
use super::meaning::rows::{set_names, unusable};
use super::meaning::{Flow, Hunted, seen};
use super::order_told::values_set;
use super::rows_told::lemma_nth;
use super::top_told::{has_scores, scored, scored_row};
use crate::form::{Aggregate, Term, Value as _};
use crate::made::nodes::says_aggregate;
use crate::made::{put_in, says_plan, says_term};
use crate::told::groups::are_rows;
use crate::told::plans::{Names, ground};
use crate::told::worth;

verus! {

// ---- An estimate and the value it is of
/// An aggregate that estimates nothing.
pub open spec fn exactly_said(m: means::Aggregate) -> means::Aggregate {
    means::Aggregate { estimate: None, ..m }
}

/// Whether the first of some drafts says that its value is an estimate, and nothing else is new.
pub open spec fn estimates_first(of: Seq<Aggregate>, r: Seq<Aggregate>) -> bool {
    &&& of.len() > 0
    &&& r.len() == of.len()
    &&& put_in(of[0].formal(), "estimate"@, formal::Json::Object(Seq::empty()), r[0].formal())
    &&& forall|i: int| 1 <= i < of.len() ==> #[trigger] r[i] == of[i]
}

/// An aggregate that is an estimate is read as the same one that is none.
#[verifier::spinoff_prover]
proof fn lemma_read_exactly(j: formal::Json, r: formal::Json, m: means::Aggregate)
    requires
        put_in(j, "estimate"@, formal::Json::Object(Seq::empty()), r),
        get(j, "estimate"@) is None,
        says_aggregate(r, m),
    ensures
        says_aggregate(j, exactly_said(m)),
{
    reveal(says_aggregate);
    let deep = choose|deep: nat| #[trigger] form::aggregate(readers(deep), r) == Some(m);
    reveal(form::aggregate);
    letters!["name" "agg" "of" "where" "elements" "skip_missing" "empty" "over" "one" "p" "method"
        "order" "max" "offset" "estimate" "at" "via" "written"];
    assert("estimate"@.len() == 8 && "elements"@.len() == 8);
    assert("estimate"@[1] == 's' && "elements"@[1] == 'l');
    assert(get(j, "name"@) == get(r, "name"@));
    assert(get(j, "agg"@) == get(r, "agg"@));
    assert(get(j, "of"@) == get(r, "of"@));
    assert(get(j, "where"@) == get(r, "where"@));
    assert(get(j, "elements"@) == get(r, "elements"@));
    assert(get(j, "skip_missing"@) == get(r, "skip_missing"@));
    assert(get(j, "empty"@) == get(r, "empty"@));
    assert(get(j, "over"@) == get(r, "over"@));
    assert(get(j, "one"@) == get(r, "one"@));
    assert(get(j, "p"@) == get(r, "p"@));
    assert(get(j, "method"@) == get(r, "method"@));
    assert(get(j, "order"@) == get(r, "order"@));
    assert(get(j, "max"@) == get(r, "max"@));
    assert(get(j, "offset"@) == get(r, "offset"@));
    assert(get(j, "at"@) == get(r, "at"@));
    assert(get(j, "via"@) == get(r, "via"@));
    assert(get(j, "written"@) == get(r, "written"@));
    assert(form::agg(j) == form::agg(r)) by {
        reveal(form::agg);
    }
    let keys = seq![
        "name"@,
        "agg"@,
        "of"@,
        "where"@,
        "elements"@,
        "skip_missing"@,
        "empty"@,
        "over"@,
        "one"@,
        "p"@,
        "method"@,
        "order"@,
        "max"@,
        "offset"@,
        "estimate"@,
    ];
    assert(form::only(r, keys) ==> form::only(j, keys)) by {
        reveal(form::only);
    }
    assert(form::aggregate(readers(deep), j) == Some(exactly_said(m)));
}

/// The same of the drafts of an aggregate.
proof fn lemma_read_all_exactly(of: Seq<Aggregate>, r: Seq<Aggregate>, ms: Seq<means::Aggregate>)
    requires
        estimates_first(of, r),
        get(of[0].formal(), "estimate"@) is None,
        aggs_say(r, ms),
    ensures
        aggs_say(of, ms.update(0, exactly_said(ms[0]))),
        aggs_named(ms.update(0, exactly_said(ms[0]))) =~= aggs_named(ms),
{
    let all = ms.update(0, exactly_said(ms[0]));
    assert(says_aggregate(r[0].formal(), ms[0]));
    lemma_read_exactly(of[0].formal(), r[0].formal(), ms[0]);
    assert forall|i: int| 0 <= i < all.len() implies says_aggregate(
        (#[trigger] of[i]).formal(),
        all[i],
    ) by {
        if i > 0 {
            assert(r[i] == of[i]);
            assert(says_aggregate(r[i].formal(), ms[i]));
        }
    }
}

/// Two aggregates that read the same of a row read the same of the rows.
#[verifier::spinoff_prover]
proof fn lemma_same_items(a: AggregateOf, b: AggregateOf, rows: Tuples, some: Seq<int>, at: Scope)
    requires
        a.of == b.of,
        a.order == b.order,
        a.agg.each == b.agg.each,
    ensures
        items_of(a, rows, some, at) == items_of(b, rows, some, at),
{
    broadcast use each_row_same;

}

/// An aggregate comes to the value that it is an estimate of, or to an estimate of it.
#[verifier::spinoff_prover]
proof fn lemma_exact_or_not(
    w: World,
    m: means::Aggregate,
    rows: Tuples,
    some: Seq<int>,
    turn: Site,
    at: Scope,
)
    ensures
        match (
            aggregate(
                w.env,
                opentide_semantics::meaning::agg(w, exactly_said(m)),
                rows,
                some,
                turn,
                at,
            ),
            aggregate(w.env, opentide_semantics::meaning::agg(w, m), rows, some, turn, at),
        ) {
            (Ok(v), Ok(given)) => given == v || exists|site: Site| #[trigger]
                (w.env.estimates)(site, v) == given,
            (Err(a), Err(b)) => a == b,
            _ => false,
        },
{
    hide(exact);
    hide(values_in_turn);
    hide(rows_in);
    let a = opentide_semantics::meaning::agg(w, m);
    let b = opentide_semantics::meaning::agg(w, exactly_said(m));
    assert(b == AggregateOf { agg: exactly_said(m), ..a } && a.agg == m) by {
        reveal(opentide_semantics::meaning::agg);
    }
    lemma_exact_the_same(w, a, b, rows, some, turn, own_scope(m, at));
}

/// What an aggregate says of itself as an estimate is nothing that its value is made of.
#[verifier::spinoff_prover]
proof fn lemma_exact_the_same(
    w: World,
    a: AggregateOf,
    b: AggregateOf,
    rows: Tuples,
    some: Seq<int>,
    turn: Site,
    own: Scope,
)
    requires
        b == (AggregateOf { agg: exactly_said(a.agg), ..a }),
    ensures
        exact(w.env, a, rows, some, turn, own) == exact(w.env, b, rows, some, turn, own),
{
    hide(aggregated);
    hide(items_of);
    assert forall|of: Seq<int>| #[trigger]
        values_in_turn(w.env, a, rows, of, turn, own) == values_in_turn(
            w.env,
            b,
            rows,
            of,
            turn,
            own,
        ) by {
        assert forall|these: Seq<int>| #[trigger]
            items_of(a, rows, these, own) == items_of(b, rows, these, own) by {
            lemma_same_items(a, b, rows, these, own);
        }
    }
    assert forall|every: Seq<Value>, read: Seq<Value>| #[trigger]
        aggregated(w.env, a.agg, every, read) == aggregated(w.env, b.agg, every, read) by {
        lemma_same_value(w.env, a.agg, every, read);
    }
}

/// So its value of the values it reads.
proof fn lemma_same_value(
    e: opentide_semantics::env::Env,
    a: means::Aggregate,
    every: Seq<Value>,
    read: Seq<Value>,
)
    ensures
        aggregated(e, exactly_said(a), every, read) == aggregated(e, a, every, read),
{
}

/// What an estimate is of, the exact aggregate gives.
proof fn lemma_gave_exactly(
    w: World,
    m: means::Aggregate,
    rows: Tuples,
    some: Seq<int>,
    given: Value,
) -> (v: Value)
    requires
        gave(w, m, rows, some, given),
    ensures
        gave(w, exactly_said(m), rows, some, v),
        given == v || exists|site: Site| #[trigger] (w.env.estimates)(site, v) == given,
{
    let (turn, at) = choose|turn: Site, at: Scope| #[trigger]
        gave_at(w, m, rows, some, turn, at, given);
    lemma_exact_or_not(w, m, rows, some, turn, at);
    let v = aggregate(
        w.env,
        opentide_semantics::meaning::agg(w, exactly_said(m)),
        rows,
        some,
        turn,
        at,
    )->Ok_0;
    assert(gave_at(w, exactly_said(m), rows, some, turn, at, v));
    v
}

/// An estimate stops a run no more than the value.
proof fn lemma_always_gives(w: World, m: means::Aggregate, rows: Tuples)
    requires
        always_gives(w, exactly_said(m), rows),
    ensures
        always_gives(w, m, rows),
{
    assert forall|some: Seq<int>, turn: Site, at: Scope|
        are_rows(some, rows.len()) && plain(at) implies #[trigger] aggregate(
        w.env,
        opentide_semantics::meaning::agg(w, m),
        rows,
        some,
        turn,
        at,
    ) is Ok by {
        lemma_exact_or_not(w, m, rows, some, turn, at);
        assert(aggregate(
            w.env,
            opentide_semantics::meaning::agg(w, exactly_said(m)),
            rows,
            some,
            turn,
            at,
        ) is Ok);
    }
}

// ---- The names of a `top`
/// The names of a `top` that is no box are those that a query may give, each once.
pub proof fn lemma_top_names(top: Top)
    requires
        !top_is_box(top),
    ensures
        is_plain(top.score.column@),
        forall|b: int| 0 <= b < top.by@.len() ==> is_plain((#[trigger] top.by@[b]).name@),
        forall|b: int|
            0 <= b < top.by@.len() ==> (#[trigger] top.by@[b]).name@ != top.score.column@,
        forall|b: int, c: int|
            0 <= b < c < top.by@.len() ==> (#[trigger] top.by@[b]).name@ != (
            #[trigger] top.by@[c]).name@,
{
    let all = top_names(top);
    let n = top.by@.len() as int;
    assert(all[n] == top.score.column@);
    assert forall|b: int| 0 <= b < n implies #[trigger] all[b] == top.by@[b].name@ by {}
    assert forall|b: int| 0 <= b < n implies is_plain((#[trigger] top.by@[b]).name@)
        && top.by@[b].name@ != top.score.column@ by {
        assert(all[b] == top.by@[b].name@);
        assert(all[b] != all[n]);
    }
    assert forall|b: int, c: int| 0 <= b < c < n implies (#[trigger] top.by@[b]).name@ != (
    #[trigger] top.by@[c]).name@ by {
        assert(all[b] != all[c]);
    }
}

// ---- The drafts of the score
/// Whether these are the drafts that the node has of a score: as they are, or the first an estimate.
pub open spec fn for_node(top: Top, aggs: Seq<Aggregate>, used: Seq<Aggregate>) -> bool {
    if top.estimated {
        estimates_first(aggs, used)
    } else {
        used == aggs
    }
}

/// What the node's aggregates are read as, without their estimate.
pub open spec fn said_exactly(top: Top, ms: Seq<means::Aggregate>) -> Seq<means::Aggregate> {
    if top.estimated {
        ms.update(0, exactly_said(ms[0]))
    } else {
        ms
    }
}

/// What the drafts of the score come to, of the aggregates of the node.
proof fn lemma_drafts_of_score(
    names: Names,
    of: Hunting,
    terms: Seq<Term>,
    k: Knows,
    top: Top,
    values: Seq<(String, Term)>,
    aggs: Seq<Aggregate>,
    used: Seq<Aggregate>,
    made: Option<Term>,
    w: World,
    found: Seq<Value>,
    ms: Seq<means::Aggregate>,
)
    requires
        drafted(names, of, terms, k, top.score, 0, values, aggs, made),
        for_node(top, aggs, used),
        top_read(top),
        carries(w, names),
        found_at(w, terms, found),
        aggs_say(used, ms),
    ensures
        aggs_say(aggs, said_exactly(top, ms)),
        said_exactly(top, ms).len() == ms.len(),
        aggs_named(said_exactly(top, ms)) == aggs_named(ms),
        forall|i: int|
            0 <= i < ms.len() ==> own_column(0, top.score.column@, #[trigger] ms[i].name),
        aggs_named(ms).no_duplicates(),
        made is None ==> aggs_named(ms).contains(top.score.column@),
        says_agg(
            w,
            hunted(ground(w), of),
            k,
            top.score,
            found,
            values,
            said_exactly(top, ms),
            made,
        ),
        top.estimated ==> {
            let all = said_exactly(top, ms);
            &&& ms.len() > 0
            &&& ms[0].name == top.score.column@
            &&& passes_on(w, values, all, made, top.score.column@)
            &&& forall|rows: Tuples, some: Seq<int>, v: Value|
                all_set(w, values, rows) && are_rows(some, rows.len()) && #[trigger] gave(
                    w,
                    all[0],
                    rows,
                    some,
                    v,
                ) ==> !(one(v) is Str)
        },
{
    hide(says_agg);
    hide(passes_on);
    let all = said_exactly(top, ms);
    if top.estimated {
        lemma_read_all_exactly(aggs, used, ms);
    }
    assert(found_at(w, terms, found) && aggs_say(aggs, all));
    assert(aggs_named(all) =~= aggs_named(ms));
    assert forall|i: int| 0 <= i < ms.len() implies own_column(
        0,
        top.score.column@,
        #[trigger] ms[i].name,
    ) by {
        assert(own_column(0, top.score.column@, all[i].name));
        assert(aggs_named(all)[i] == aggs_named(ms)[i]);
    }
    if ms.len() > 0 {
        assert(aggs_named(ms)[0] == ms[0].name);
    }
}

/// The drafts of the score have what the node asks of them.
#[verifier::spinoff_prover]
pub proof fn lemma_score_fits(
    names: Names,
    of: Hunting,
    terms: Seq<Term>,
    k: Knows,
    top: Top,
    values: Seq<(String, Term)>,
    aggs: Seq<Aggregate>,
    used: Seq<Aggregate>,
    made: Option<Term>,
)
    requires
        drafted(names, of, terms, k, top.score, 0, values, aggs, made),
        for_node(top, aggs, used),
        top_read(top),
        !top_is_box(top),
    ensures
        sets_values(names, of, terms, values),
        fit_together(names, terms, top.by@, values, used),
{
    hide(says_written);
    lemma_top_names(top);
    let column = top.score.column@;
    assert(sets_values(names, of, terms, values)) by {
        reveal_strlit("$value");
        lemma_nth("$value"@, 0);
        assert(!"$value"@.contains('.'));
        assert(nth_name("$value"@, 0).take("$value"@.len() as int) =~= "$value"@);
    }
    assert forall|w: World, found: Seq<Value>, ms: Seq<means::Aggregate>|
        carries(w, names) && #[trigger] found_at(w, terms, found) && #[trigger] aggs_say(
            used,
            ms,
        ) implies {
        &&& (set_names(top.by@) + aggs_named(ms)).no_duplicates()
        &&& forall|rows: Tuples, i: int|
            0 <= i < ms.len() && all_set(w, values, rows) ==> #[trigger] always_gives(
                w,
                ms[i],
                rows,
            )
    } by {
        lemma_drafts_of_score(names, of, terms, k, top, values, aggs, used, made, w, found, ms);
        let all = said_exactly(top, ms);
        assert forall|rows: Tuples, i: int|
            0 <= i < ms.len() && all_set(w, values, rows) implies #[trigger] always_gives(
            w,
            ms[i],
            rows,
        ) by {
            assert(always_gives(w, all[i], rows));
            if top.estimated && i == 0 {
                lemma_always_gives(w, ms[0], rows);
            }
        }
        let (by, named) = (set_names(top.by@), aggs_named(ms));
        let both = by + named;
        assert forall|i: int, j: int| 0 <= i < j < both.len() implies both[i] != both[j] by {
            if j < by.len() {
                assert(top.by@[i].name@ != top.by@[j].name@);
            } else if i < by.len() {
                let name = both[j];
                assert(both[i] == top.by@[i].name@);
                assert(name == ms[j - by.len()].name);
                assert(own_column(0, column, name));
                if name != column {
                    lemma_beside_column(0, column, name);
                }
            } else {
                assert(named[i - by.len()] != named[j - by.len()]);
            }
        }
    }
}

// ---- One group
/// Whether a value is the score that the meaning allows for the exact value of an aggregate.
pub open spec fn close_to(s: Hunted, top: Top, exactly: Value, v: Value) -> bool {
    if top.estimated {
        is_score(s, exactly, v)
    } else {
        v == exactly
    }
}

/// What the term after the aggregates makes of the row of a group is the group's score.
#[verifier::spinoff_prover]
proof fn lemma_score(
    names: Names,
    of: Hunting,
    terms: Seq<Term>,
    k: Knows,
    top: Top,
    values: Seq<(String, Term)>,
    aggs: Seq<Aggregate>,
    used: Seq<Aggregate>,
    made: Option<Term>,
    w: World,
    found: Seq<Value>,
    ms: Seq<means::Aggregate>,
    mid: Tuples,
    sub: Seq<int>,
    row: Record,
    built: means::Term,
    there: Scope,
) -> (r: (Value, Value))
    requires
        drafted(names, of, terms, k, top.score, 0, values, aggs, made),
        for_node(top, aggs, used),
        top_read(top),
        carries(w, names),
        found_at(w, terms, found),
        aggs_say(used, ms),
        read_off(w, values, ms, mid, sub, row),
        made matches Some(term) ==> says_term(term.formal(), built),
        plain(there),
    ensures
        becomes(w, made, top.score.column@, row, r.0),
        close_to(hunted(ground(w), of), top, r.1, r.0),
        gives(
            hunted(ground(w), of),
            top.score.gives,
            found,
            flow_of(hunted(ground(w), of), k, mid),
            read_rows(
                hunted(ground(w), of),
                top.score.when@,
                found,
                flow_of(hunted(ground(w), of), k, mid),
                sub,
            ),
            r.1,
        ),
{
    hide(drafted);
    hide(gives);
    hide(read_rows);
    let s = hunted(ground(w), of);
    let column = top.score.column@;
    lemma_drafts_of_score(names, of, terms, k, top, values, aggs, used, made, w, found, ms);
    let all = said_exactly(top, ms);
    assert(allowed(flow_of(s, k, mid), top.score));
    if !top.estimated {
        let v = choose|v: Value| #[trigger]
            becomes(w, made, column, row, v) && (allowed(flow_of(s, k, mid), top.score) ==> gives(
                s,
                top.score.gives,
                found,
                flow_of(s, k, mid),
                read_rows(s, top.score.when@, found, flow_of(s, k, mid), sub),
                v,
            ));
        (v, v)
    } else {
        let given = value_at(row, column);
        assert(gave(w, ms[0], mid, sub, value_at(row, ms[0].name)));
        let said = lemma_gave_exactly(w, ms[0], mid, sub, given);
        let set = seq![(column, said)];
        let other = over(row, set);
        assert(has_name(set, column) && value_at(set, column) == said) by {
            reveal_with_fuel(opentide_semantics::value::place, 2);
            assert(set[0] == (column, said));
            lemma_listed(set, column);
        }
        assert forall|name: Text| name != column implies !#[trigger] has_name(set, name) by {
            lemma_listed(set, name);
        }
        assert forall|name: Text| #[trigger]
            value_at(other, name) == if name == column {
                said
            } else {
                value_at(row, name)
            } by {
            lemma_over(row, set, name);
        }
        assert forall|name: Text| has_name(row, name) implies #[trigger] has_name(other, name) by {
            lemma_over(row, set, name);
        }
        lemma_over(row, set, column);
        assert(read_off(w, values, all, mid, sub, other)) by {
            assert forall|i: int| 0 <= i < all.len() implies gave(
                w,
                #[trigger] all[i],
                mid,
                sub,
                value_at(other, all[i].name),
            ) && has_name(other, all[i].name) by {
                assert(gave(w, ms[i], mid, sub, value_at(row, ms[i].name)) && has_name(
                    row,
                    ms[i].name,
                ));
                if i > 0 {
                    assert(aggs_named(ms)[i] != aggs_named(ms)[0]);
                }
            }
        }
        let v = choose|v: Value| #[trigger]
            becomes(w, made, column, other, v) && (allowed(flow_of(s, k, mid), top.score) ==> gives(
                s,
                top.score.gives,
                found,
                flow_of(s, k, mid),
                read_rows(s, top.score.when@, found, flow_of(s, k, mid), sub),
                v,
            ));
        assert(but_for(other, row, column));
        let none = choose|none: bool| #[trigger]
            passed(w, made, column, other, none) && passed(w, made, column, row, none);
        let comes = |v: Value|
            if none {
                nan()
            } else if made is Some {
                one(v)
            } else {
                v
            };
        assert(becomes(w, made, column, other, comes(said)));
        assert(becomes(w, made, column, row, comes(given)));
        assert(v == comes(said)) by {
            if let Some(term) = made {
                let here = Scope { row: other, ..there };
                assert(worth(w, term, here, v) && worth(w, term, here, comes(said)));
                lemma_one_worth(w, term, built, here, v, comes(said));
            }
        }
        assert(gave(w, all[0], mid, sub, said));
        assert(!(one(said) is Str));
        lemma_near(s, said, given, v, comes(given), none, made is Some);
        (comes(given), v)
    }
}

/// An estimate of a value, as the term after it passes both on, is a score.
proof fn lemma_near(
    s: Hunted,
    said: Value,
    given: Value,
    v: Value,
    score: Value,
    none: bool,
    some: bool,
)
    requires
        given == said || exists|site: Site| #[trigger] (s.env.estimates)(site, said) == given,
        !(one(said) is Str),
        v == if none {
            nan()
        } else if some {
            one(said)
        } else {
            said
        },
        score == if none {
            nan()
        } else if some {
            one(given)
        } else {
            given
        },
    ensures
        is_score(s, v, score),
{
    if !none {
        lemma_one_is_settled(said);
        lemma_one_is_settled(given);
        assert(v != nan()) by {
            if v == nan() {
                assert(one(v) == nan());
            }
        }
        if given != said {
            let site = choose|site: Site| #[trigger] (s.env.estimates)(site, said) == given;
            assert(scored_at(s, site, said, v, score));
        }
    }
}

/// The row of a group, once it has its score.
#[verifier::spinoff_prover]
proof fn lemma_scored_row(
    names: Names,
    of: Hunting,
    terms: Seq<Term>,
    k0: Knows,
    k: Knows,
    top: Top,
    values: Seq<(String, Term)>,
    aggs: Seq<Aggregate>,
    used: Seq<Aggregate>,
    made: Option<Term>,
    w: World,
    found: Seq<Value>,
    ms: Seq<means::Aggregate>,
    mid: Tuples,
    rep: int,
    sub: Seq<int>,
    partial: bool,
    row: Record,
    full: Record,
    score: Value,
    exactly: Value,
)
    requires
        drafted(names, of, terms, k0, top.score, 0, values, aggs, made),
        for_node(top, aggs, used),
        top_read(top),
        !top_is_box(top),
        neat(k0),
        may_be_put(k0, k),
        carries(w, names),
        found_at(w, terms, found),
        aggs_say(used, ms),
        0 <= rep < mid.len(),
        rows_of(keys_read(hunted(ground(w), of), top.by@, found), mid, partial, rep, sub),
        group_holds(
            w,
            set_names(top.by@),
            keys_read(hunted(ground(w), of), top.by@, found)(mid[rep].row),
            ms,
            mid,
            sub,
            row,
        ),
        close_to(hunted(ground(w), of), top, exactly, score),
        gives(
            hunted(ground(w), of),
            top.score.gives,
            found,
            flow_of(hunted(ground(w), of), k0, mid),
            read_rows(
                hunted(ground(w), of),
                top.score.when@,
                found,
                flow_of(hunted(ground(w), of), k0, mid),
                sub,
            ),
            exactly,
        ),
        value_at(full, top.score.column@) == score,
        has_name(full, top.score.column@),
        forall|name: Text|
            name != top.score.column@ ==> #[trigger] value_at(full, name) == value_at(row, name),
    ensures
        scored_row(
            hunted(ground(w), of),
            top,
            found,
            flow_of(hunted(ground(w), of), k, mid),
            partial,
            rep,
            full,
        ),
{
    hide(drafted);
    hide(gives);
    hide(rows_of);
    let s = hunted(ground(w), of);
    let column = top.score.column@;
    let (before, wide) = (flow_of(s, k0, mid), flow_of(s, k, mid));
    let read = keys_read(s, top.by@, found);
    lemma_top_names(top);
    lemma_drafts_of_score(names, of, terms, k0, top, values, aggs, used, made, w, found, ms);
    assert forall|b: int| 0 <= b < top.by@.len() implies value_at(
        full,
        (#[trigger] top.by@[b]).name@,
    ) == shown_key(s, found, wide, rep, top.by@[b]) by {
        let name = top.by@[b].name@;
        assert(value_at(full, name) == value_at(row, name));
        assert(set_names(top.by@)[b] == name);
        assert(wide.rows[rep].cols == mid[rep].row);
        assert(value_at(row, set_names(top.by@)[b]) == opentide_semantics::keys::with_ints(
            one(read(mid[rep].row)[b]),
        ));
    }
    let some = read_rows(s, top.score.when@, found, before, sub);
    assert(allowed(before, top.score));
    lemma_members(w, s, top.by@, top.score.when@, found, k0, k, mid, partial, rep, sub);
    lemma_gives_put(s, top.score, found, k0, k, mid, some, exactly);
    assert(members(s, top.by@, top.score.when@, found, wide, partial, rep, some));
    assert(of_group(s, top.by@, top.score, found, wide, partial, rep, exactly));
    assert forall|name: Text|
        seen(name) && !is_key(top.by@, name) && name != column implies #[trigger] value_at(
        full,
        name,
    ) is Missing by {
        assert(value_at(full, name) == value_at(row, name));
        assert(!set_names(top.by@).contains(name)) by {
            if set_names(top.by@).contains(name) {
                let b = choose|b: int|
                    0 <= b < set_names(top.by@).len() && set_names(top.by@)[b] == name;
                assert(top.by@[b].name@ == name);
            }
        }
        assert(!aggs_named(ms).contains(name)) by {
            if aggs_named(ms).contains(name) {
                let i = choose|i: int| 0 <= i < ms.len() && aggs_named(ms)[i] == name;
                assert(own_column(0, column, ms[i].name));
                lemma_beside_column(0, column, name);
            }
        }
    }
}

// ---- All of them
/// Whether a row has a score, whatever it is.
pub open spec fn has_become(w: World, made: Option<Term>, column: Text) -> spec_fn(Record) -> bool {
    |row: Record| exists|v: Value| #[trigger] becomes(w, made, column, row, v)
}

/// What the column of the score is set to, where it is not the aggregate's own.
pub open spec fn become_of(
    w: World,
    made: Option<Term>,
    column: Text,
    set: Seq<(String, Term)>,
) -> spec_fn(Record) -> Seq<Value> {
    |row: Record|
        Seq::new(set.len(), |i: int| choose|v: Value| #[trigger] becomes(w, made, column, row, v))
}

/// Whether a `map` sets the column of the score, where it is not the aggregate's own.
pub open spec fn sets_score(made: Option<Term>, column: Text, set: Seq<(String, Term)>) -> bool {
    match made {
        Some(term) => set.len() == 1 && set[0].0@ == column && set[0].1 == term,
        None => set.len() == 0,
    }
}

/// The node and the map after it give a row for each group, with its score.
pub proof fn lemma_scored(
    mapped: formal::Json,
    node: formal::Json,
    from: formal::Json,
    names: Names,
    terms: Seq<Term>,
    of: Hunting,
    windows: Seq<Window>,
    top: Top,
    k0: Knows,
    k: Knows,
    values: Seq<(String, Term)>,
    aggs: Seq<Aggregate>,
    used: Seq<Aggregate>,
    made: Option<Term>,
    set: Seq<(String, Term)>,
    most: Option<nat>,
)
    requires
        makes(
            node,
            from,
            names,
            terms,
            grouped_so(of, windows, top.by@, k0, k, values, used, most),
        ),
        is_with(mapped, node, set),
        sets_score(made, top.score.column@, set),
        drafted(names, of, terms, k0, top.score, 0, values, aggs, made),
        for_node(top, aggs, used),
        top_read(top),
        !top_is_box(top),
        neat(k0),
        may_be_put(k0, k),
        most == if top.by@.len() > 0 && !of.nolimit {
            Some(100_000nat)
        } else {
            None::<nat>
        },
    ensures
        makes(mapped, from, names, terms, scored(of, windows, top, k0)),
{
    hide(drafted);
    hide(grouped_at);
    hide(has_scores);
    hide(for_node);
    hide(top_read);
    hide(top_is_box);
    reveal(makes);
    let so = grouped_so(of, windows, top.by@, k0, k, values, used, most);
    let does = scored(of, windows, top, k0);
    assert forall|w: World, p: means::Plan, at: Scope, found: Seq<Value>|
        carries(w, names) && plain(at) && says_plan(mapped, p) && found_at(
            w,
            terms,
            found,
        ) implies #[trigger] made_at(w, p, at, from, found, does) by {
        let (pg, atg) = lemma_under(mapped, node, set, p, at);
        assert(made_at(w, pg, atg, from, found, so));
        let (q, here) = choose|q: means::Plan, here: Scope| #[trigger]
            says_plan(from, q) && plain(here) && (#[trigger] gives_table(w, q, here) matches Ok(
                rows,
            ) ==> (gives_table(w, pg, atg) matches Ok(out) && so(w, found, rows, out)));
        if gives_table(w, q, here) is Ok {
            let rows = gives_table(w, q, here)->Ok_0;
            let nodes = gives_table(w, pg, atg)->Ok_0;
            assert(so(w, found, rows, nodes));
            let (mid, ms, reps, subs) = choose|
                mid: Tuples,
                ms: Seq<means::Aggregate>,
                reps: Seq<int>,
                subs: Seq<Seq<int>>,
            | #[trigger]
                grouped_at(
                    w,
                    of,
                    windows,
                    top.by@,
                    k0,
                    k,
                    values,
                    used,
                    most,
                    found,
                    rows,
                    nodes,
                    mid,
                    ms,
                    reps,
                    subs,
                );
            lemma_scored_at(
                mapped,
                node,
                names,
                terms,
                of,
                windows,
                top,
                k0,
                k,
                values,
                aggs,
                used,
                made,
                set,
                most,
                w,
                p,
                at,
                pg,
                atg,
                found,
                rows,
                nodes,
                mid,
                ms,
                reps,
                subs,
            );
        }
        assert(says_plan(from, q) && gives_table(w, q, here) == gives_table(w, q, here));
    }
}

/// The same at one place, for one table before the command.
#[verifier::spinoff_prover]
proof fn lemma_scored_at(
    mapped: formal::Json,
    node: formal::Json,
    names: Names,
    terms: Seq<Term>,
    of: Hunting,
    windows: Seq<Window>,
    top: Top,
    k0: Knows,
    k: Knows,
    values: Seq<(String, Term)>,
    aggs: Seq<Aggregate>,
    used: Seq<Aggregate>,
    made: Option<Term>,
    set: Seq<(String, Term)>,
    most: Option<nat>,
    w: World,
    p: means::Plan,
    at: Scope,
    pg: means::Plan,
    atg: Scope,
    found: Seq<Value>,
    rows: Tuples,
    nodes: Tuples,
    mid: Tuples,
    ms: Seq<means::Aggregate>,
    reps: Seq<int>,
    subs: Seq<Seq<int>>,
)
    requires
        is_with(mapped, node, set),
        says_plan(mapped, p),
        plain(at),
        plain(atg),
        reads_set(p, set),
        set.len() == 0 ==> pg == p && atg == at,
        set.len() > 0 ==> (p matches means::Plan::Map { input, set: built, keep, drop } && *input
            == pg && atg == at.part(0) && keep is None && drop.names.len() == 0 && drop.like.len()
            == 0 && built.len() == set.len() && forall|i: int|
            0 <= i < built.len() ==> (#[trigger] built[i]).0 == set[i].0@),
        gives_table(w, pg, atg) == Ok::<Tuples, Stop>(nodes),
        sets_score(made, top.score.column@, set),
        drafted(names, of, terms, k0, top.score, 0, values, aggs, made),
        for_node(top, aggs, used),
        top_read(top),
        !top_is_box(top),
        neat(k0),
        may_be_put(k0, k),
        most == if top.by@.len() > 0 && !of.nolimit {
            Some(100_000nat)
        } else {
            None::<nat>
        },
        carries(w, names),
        found_at(w, terms, found),
        grouped_at(
            w,
            of,
            windows,
            top.by@,
            k0,
            k,
            values,
            used,
            most,
            found,
            rows,
            nodes,
            mid,
            ms,
            reps,
            subs,
        ),
    ensures
        gives_table(w, p, at) matches Ok(out) && scored(of, windows, top, k0)(w, found, rows, out),
{
    hide(drafted);
    hide(for_node);
    hide(top_read);
    hide(top_is_box);
    hide(group_holds);
    hide(rows_of);
    hide(gives);
    hide(gave);
    hide(scored_row);
    hide(becomes);
    hide(close_to);
    let s = hunted(ground(w), of);
    let read = keys_read(s, top.by@, found);
    let column = top.score.column@;
    let wide = flow_of(s, k, mid);
    let good = has_become(w, made, column);
    let first = become_of(w, made, column, set);
    let built = if set.len() > 0 {
        p->Map_set[0].1
    } else {
        arbitrary()
    };
    let partial = past_most(read, mid, reps, most);
    let each = |j: int| scores_of(w, s, k0, top, found, mid, made, subs[j], nodes[j].row);
    assert forall|j: int| 0 <= j < nodes.len() implies #[trigger] scores_row(
        w,
        s,
        k0,
        top,
        found,
        mid,
        made,
        subs[j],
        nodes[j].row,
        each(j).0,
        each(j).1,
    ) by {
        lemma_gave_group(w, set_names(top.by@), read, ms, most, mid, reps, subs, nodes, j);
        assert(read_off(w, values, ms, mid, subs[j], nodes[j].row)) by {
            reveal(group_holds);
            reveal(rows_of);
        }
        let (score, exactly) = lemma_score(
            names,
            of,
            terms,
            k0,
            top,
            values,
            aggs,
            used,
            made,
            w,
            found,
            ms,
            mid,
            subs[j],
            nodes[j].row,
            built,
            at,
        );
        assert(scores_row(w, s, k0, top, found, mid, made, subs[j], nodes[j].row, score, exactly));
    }
    assert forall|j: int| 0 <= j < nodes.len() implies good(#[trigger] nodes[j].row) by {
        assert(scores_row(
            w,
            s,
            k0,
            top,
            found,
            mid,
            made,
            subs[j],
            nodes[j].row,
            each(j).0,
            each(j).1,
        ));
        assert(becomes(w, made, column, nodes[j].row, each(j).0));
    }
    assert forall|there: Scope, i: int|
        plain(there) && good(there.row) && 0 <= i < set.len() implies #[trigger] worth(
        w,
        set[i].1,
        there,
        first(there.row)[i],
    ) by {
        let v = choose|v: Value| #[trigger] becomes(w, made, column, there.row, v);
        assert(becomes(w, made, column, there.row, v));
        reveal(becomes);
        assert(first(there.row)[i] == v);
    }
    lemma_with_rows(w, mapped, node, set, p, at, pg, atg, first, good, nodes);
    let out = set_rows(nodes, set, first);
    lemma_groups_are(w, s, top.by@, found, k, set_names(top.by@), ms, most, mid, reps, subs, nodes);
    assert forall|j: int| 0 <= j < out.len() implies scored_row(
        s,
        top,
        found,
        wide,
        is_partial(s, top.by@, found, wide, reps),
        reps[j],
        (#[trigger] out[j]).row,
    ) by {
        let row = nodes[j].row;
        let full = over(row, values_set(set, first(row)));
        assert(out[j].row == full);
        let (score, exactly) = each(j);
        assert(scores_row(w, s, k0, top, found, mid, made, subs[j], row, score, exactly));
        lemma_gave_group(w, set_names(top.by@), read, ms, most, mid, reps, subs, nodes, j);
        assert(good(row));
        lemma_drafts_of_score(names, of, terms, k0, top, values, aggs, used, made, w, found, ms);
        lemma_set_score(
            w,
            set_names(top.by@),
            read(mid[reps[j]].row),
            made,
            column,
            set,
            built,
            ms,
            mid,
            subs[j],
            row,
            full,
            score,
            at,
        );
        lemma_scored_row(
            names,
            of,
            terms,
            k0,
            k,
            top,
            values,
            aggs,
            used,
            made,
            w,
            found,
            ms,
            mid,
            reps[j],
            subs[j],
            partial,
            row,
            full,
            score,
            exactly,
        );
    }
    assert(has_scores(s, windows, top, found, flow_of(s, k0, rows), wide, reps, out));
}

/// What [`lemma_score`] finds of a group.
pub open spec fn scores_row(
    w: World,
    s: Hunted,
    k: Knows,
    top: Top,
    found: Seq<Value>,
    mid: Tuples,
    made: Option<Term>,
    sub: Seq<int>,
    row: Record,
    score: Value,
    exactly: Value,
) -> bool {
    &&& becomes(w, made, top.score.column@, row, score)
    &&& close_to(s, top, exactly, score)
    &&& gives(
        s,
        top.score.gives,
        found,
        flow_of(s, k, mid),
        read_rows(s, top.score.when@, found, flow_of(s, k, mid), sub),
        exactly,
    )
}

/// The two values of it.
pub open spec fn scores_of(
    w: World,
    s: Hunted,
    k: Knows,
    top: Top,
    found: Seq<Value>,
    mid: Tuples,
    made: Option<Term>,
    sub: Seq<int>,
    row: Record,
) -> (Value, Value) {
    choose|score: Value, exactly: Value| #[trigger]
        scores_row(w, s, k, top, found, mid, made, sub, row, score, exactly)
}

/// The row of a group with the column of the score set.
#[verifier::spinoff_prover]
proof fn lemma_set_score(
    w: World,
    keys: Seq<Text>,
    values: Seq<Value>,
    made: Option<Term>,
    column: Text,
    set: Seq<(String, Term)>,
    built: means::Term,
    ms: Seq<means::Aggregate>,
    mid: Tuples,
    sub: Seq<int>,
    row: Record,
    full: Record,
    score: Value,
    there: Scope,
)
    requires
        sets_score(made, column, set),
        set.len() > 0 ==> says_term(set[0].1.formal(), built),
        full == over(row, values_set(set, become_of(w, made, column, set)(row))),
        becomes(w, made, column, row, score),
        made is None ==> aggs_named(ms).contains(column),
        group_holds(w, keys, values, ms, mid, sub, row),
        plain(there),
    ensures
        value_at(full, column) == score,
        has_name(full, column),
        forall|name: Text|
            name != column ==> #[trigger] value_at(full, name) == value_at(row, name),
{
    let given = become_of(w, made, column, set)(row);
    let added = values_set(set, given);
    lemma_set_over(row, set, given, column);
    lemma_over(row, added, column);
    assert forall|name: Text| name != column implies #[trigger] value_at(full, name) == value_at(
        row,
        name,
    ) by {
        lemma_set_over(row, set, given, name);
    }
    if let Some(term) = made {
        let v = choose|v: Value| #[trigger] becomes(w, made, column, row, v);
        assert(becomes(w, made, column, row, v));
        assert(given[0] == v);
        let here = Scope { row, ..there };
        assert(worth(w, term, here, v) && worth(w, term, here, score));
        lemma_one_worth(w, term, built, here, v, score);
        assert(set[0].0@ == column);
        assert(added[0].0 == column);
        opentide_semantics::demand::lemma_place(added, column);
        assert(has_name(added, column));
    } else {
        assert(added =~= Seq::empty());
        let i = choose|i: int| 0 <= i < ms.len() && aggs_named(ms)[i] == column;
        assert(has_name(row, ms[i].name));
    }
}

} // verus!
