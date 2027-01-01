//! What the proof of `Making::aggregate` needs, for the aggregates that are a number or a picked
//! value: what the draft that `over` makes is read as, what its column of values feeds it, and
//! what the meaning says of what it gives.
//!
//! Only ghost code: a normal build has none of it.
use opentide_s1ql::hunt::{self, Gives};
use opentide_s1ql::reading::Part;
use opentide_semantics::aggregate::{aggregated, percentile_at, summed, when_empty};
use opentide_semantics::canonical::{get, has_key};
use opentide_semantics::env::{Env, Scope, Site, Table as Tuples, is_order, taken};
use opentide_semantics::form;
use opentide_semantics::function::{extreme, present, sorted};
use opentide_semantics::json as formal;
use opentide_semantics::meaning::World;
use opentide_semantics::module as means;
use opentide_semantics::number::fraction;
use opentide_semantics::value::{
    Record, Text, Value, below, key, keys, lemma_one_is_settled, one, value_at,
};
use opentide_semantics::words::{Method, OfOne, Over};
use vstd::prelude::*;

use super::super::meaning::holds;
use super::agg_told::{lemma_gave, reads, rows_read, said_in, says_of, values_read};
use super::flows::{Hunting, Knows, carries, flow_of, found_at, hunted, nth_name, plain, row_of};
use super::group_told::{
    aggs_named, aggs_say, all_set, always_gives, becomes, but_for, drafted, gave, has_set, is_read,
    own_column, passed, passes_on, read_off, read_rows, says_agg, says_written,
};
use super::groups_told::{lemma_any, lemma_same_values, lemma_turn};
use super::meaning::Flow;
use super::meaning::groups::{
    allowed, any_of, computed_at, copied_at, gives, in_size, in_this_turn, meets, nan, numbers,
    or_nan, percentile_of, told_text,
};
use super::meaning::{Hunted, cell, on, second};
use super::rows_told::lemma_nth;
use crate::form::{Agg, Aggregate, Predicate, Term, Value as _};
use crate::made::nodes::{
    aggregate_json, aggregate_says, lemma_agg_percentile, lemma_agg_plain, lemma_aggregate_says,
    says_aggregate,
};
use crate::made::{each_says, lemma_absent, lemma_there, says, says_term};
use crate::told::groups::are_rows;
use crate::told::plans::{Names, ground};
use crate::told::repeated::lemma_sorted_bag;
use crate::told::rows::{lemma_key_chain, lemma_key_turn};
use crate::told::{gives as term_gives, lemma_all_tells, tells, true_when, worth};
use opentide_semantics::value::holds as has_name;

verus! {

// ---- What `over` makes
/// The names that `over` and what comes after it may put in an aggregate.
pub open spec fn not_put(k: Text) -> bool {
    &&& k != "where"@
    &&& k != "empty"@
    &&& k != "one"@
    &&& k != "at"@
    &&& k != "via"@
    &&& k != "written"@
}

/// Whether the conditions of an aggregate are these: none, the one, or all of them.
pub open spec fn where_is(j: formal::Json, conditions: Seq<Predicate>) -> bool {
    if conditions.len() == 0 {
        get(j, "where"@) is None
    } else if conditions.len() == 1 {
        get(j, "where"@) == Some(conditions[0].formal())
    } else {
        get(j, "where"@) matches Some(v) && forall|p: means::Predicate| #[trigger]
            says(v, p) ==> (p matches means::Predicate::All(ps) && each_says(conditions, ps))
    }
}

/// Whether a draft is the aggregate `of` under a name, of the rows that meet the conditions; a sum
/// of nothing is 0.
pub open spec fn is_draft(
    j: formal::Json,
    name: Text,
    of: Agg,
    conditions: Seq<Predicate>,
) -> bool {
    &&& j is Object
    &&& forall|k: Text| not_put(k) ==> #[trigger] get(j, k) == get(aggregate_json(name, of), k)
    &&& get(j, "empty"@) == if of is Sum {
        Some(formal::Json::Int(0))
    } else {
        None::<formal::Json>
    }
    &&& where_is(j, conditions)
}

/// A draft says nothing of an estimate.
pub proof fn lemma_draft_exact(j: formal::Json, name: Text, of: Agg, conditions: Seq<Predicate>)
    requires
        is_draft(j, name, of, conditions),
        of is Rows || of is Sum || of is Avg || of is Min || of is Max || of is Stdev
            || of is Percentile || of is Any,
    ensures
        get(j, "estimate"@) is None,
{
    lemma_not_put();
    lemma_members(name, of);
    assert(get(j, "estimate"@) == get(aggregate_json(name, of), "estimate"@));
}

/// Where a draft is written says nothing of what it is, nor does what one value gives.
pub proof fn lemma_draft_kept(
    r: formal::Json,
    j: formal::Json,
    name: Text,
    of: Agg,
    conditions: Seq<Predicate>,
)
    requires
        is_draft(j, name, of, conditions),
        r is Object,
        forall|k: Text|
            k != "at"@ && k != "via"@ && k != "written"@ && k != "one"@ ==> #[trigger] get(r, k)
                == get(j, k),
    ensures
        is_draft(r, name, of, conditions),
{
    reveal_strlit("at");
    reveal_strlit("via");
    reveal_strlit("one");
    reveal_strlit("written");
    reveal_strlit("where");
    reveal_strlit("empty");
    assert("one"@.len() == 3 && "via"@.len() == 3 && "one"@[0] == 'o' && "via"@[0] == 'v');
    assert("empty"@.len() == 5 && "where"@.len() == 5 && "where"@[0] == 'w' && "empty"@[0] == 'e');
    assert("at"@.len() == 2 && "written"@.len() == 7);
    assert(get(r, "empty"@) == get(j, "empty"@));
    assert(get(r, "where"@) == get(j, "where"@));
}

/// Whether the number of rows that a column holds is above 0.
pub open spec fn counted_above(v: Value) -> bool {
    v->Int_0 > 0
}

// ---- What `numeric` makes
/// What the column of an aggregate of numbers is shown as.
pub open spec fn shown(v: Value, none_is_nan: bool) -> Value {
    if none_is_nan {
        or_nan(v)
    } else {
        v
    }
}

/// Whether a condition holds of a row where the value of a term is a text.
pub open spec fn tells_text(p: Predicate, of: Term) -> bool {
    forall|w: World, here: Scope, v: Value|
        #![trigger worth(w, of, here, v)]
        worth(w, of, here, v) ==> true_when(w, p, here, v is Str)
}

/// The same, or `NaN` where the count of the texts is above 0.
pub open spec fn shown_or_text(count: Value, v: Value, none_is_nan: bool) -> Value {
    if counted_above(count) {
        nan()
    } else {
        shown(v, none_is_nan)
    }
}

// ---- What a draft is read as
/// What the object of an aggregate has under each name.
pub proof fn lemma_members(name: Text, of: Agg)
    ensures
        aggregate_json(name, of) is Object,
        get(aggregate_json(name, of), "where"@) is None,
        get(aggregate_json(name, of), "empty"@) is None,
        get(aggregate_json(name, of), "name"@) == Some(formal::Json::Str(name)),
        get(aggregate_json(name, of), "agg"@) == Some(formal::Json::Str(of.says().0)),
        get(aggregate_json(name, of), "of"@) == match of.reads() {
            Some(t) => Some(t.formal()),
            None => None,
        },
        (of matches Agg::Stdev(_, over, one) ==> get(aggregate_json(name, of), "over"@) == Some(
            over.formal(),
        ) && get(aggregate_json(name, of), "one"@) == Some(one.formal())),
        (of matches Agg::Percentile(_, p, method) ==> get(aggregate_json(name, of), "p"@) == Some(
            opentide_mir::json(p),
        ) && get(aggregate_json(name, of), "method"@) == Some(method.formal())),
        of is Rows || of is Sum || of is Avg || of is Min || of is Max || of is Stdev
            || of is Percentile || of is Any ==> {
            &&& get(aggregate_json(name, of), "order"@) is None
            &&& get(aggregate_json(name, of), "max"@) is None
            &&& get(aggregate_json(name, of), "estimate"@) is None
            &&& get(aggregate_json(name, of), "elements"@) is None
            &&& get(aggregate_json(name, of), "skip_missing"@) is None
        },
{
    reveal_strlit("name");
    reveal_strlit("agg");
    reveal_strlit("of");
    reveal_strlit("over");
    reveal_strlit("one");
    reveal_strlit("p");
    reveal_strlit("method");
    reveal_strlit("order");
    reveal_strlit("max");
    reveal_strlit("estimate");
    reveal_strlit("elements");
    reveal_strlit("skip_missing");
    reveal_strlit("offset");
    assert("name"@.len() == 4 && "agg"@.len() == 3 && "of"@.len() == 2 && "over"@.len() == 4);
    assert("one"@.len() == 3 && "p"@.len() == 1 && "method"@.len() == 6 && "order"@.len() == 5);
    assert("max"@.len() == 3 && "estimate"@.len() == 8 && "elements"@.len() == 8);
    assert("skip_missing"@.len() == 12 && "offset"@.len() == 6);
    assert("agg"@[0] == 'a' && "one"@[0] == 'o' && "max"@[0] == 'm' && "via"@ == "via"@);
    assert("name"@[0] == 'n' && "over"@[0] == 'o');
    assert("estimate"@[1] == 's' && "elements"@[1] == 'l');
    let all = aggregate_json(name, of)->Object_0;
    lemma_absent(all);
    lemma_there(all, 0);
    lemma_there(all, 1);
    if all.len() > 2 {
        lemma_there(all, 2);
    }
    if all.len() > 3 {
        lemma_there(all, 3);
    }
    if all.len() > 4 {
        lemma_there(all, 4);
    }
}

/// A draft of `over` is read as an aggregate of its name, of what it reads, over the rows that meet
/// its conditions.
#[verifier::spinoff_prover]
pub proof fn lemma_draft_reads(
    j: formal::Json,
    name: Text,
    of: Agg,
    conditions: Seq<Predicate>,
    m: means::Aggregate,
)
    requires
        is_draft(j, name, of, conditions),
        says_aggregate(j, m),
        of is Rows || of is Sum || of is Avg || of is Min || of is Max || of is Stdev
            || of is Percentile || of is Any,
    ensures
        m.name == name,
        !m.each,
        m.order is None,
        m.estimate is None,
        m.max is None,
        form::agg(j) == Some(m.agg),
        get(j, "agg"@) == Some(formal::Json::Str(of.says().0)),
        match of.reads() {
            Some(t) => m.of matches Some(x) && says_term(t.formal(), x),
            None => m.of is None,
        },
        m.empty == Some(
            if of is Sum {
                Value::Int(0)
            } else {
                Value::Missing
            },
        ),
        match get(j, "where"@) {
            Some(v) => m.condition matches Some(c) && says(v, c),
            None => m.condition is None,
        },
{
    lemma_aggregate_says(j, m);
    lemma_members(name, of);
    lemma_not_put();
    assert(get(j, "name"@) == get(aggregate_json(name, of), "name"@));
    assert(get(j, "agg"@) == get(aggregate_json(name, of), "agg"@));
    assert(get(j, "of"@) == get(aggregate_json(name, of), "of"@));
    assert(get(j, "order"@) == get(aggregate_json(name, of), "order"@));
    assert(get(j, "max"@) == get(aggregate_json(name, of), "max"@));
    assert(get(j, "estimate"@) == get(aggregate_json(name, of), "estimate"@));
    assert(get(j, "elements"@) == get(aggregate_json(name, of), "elements"@));
    assert(get(j, "skip_missing"@) == get(aggregate_json(name, of), "skip_missing"@));
    reveal_strlit("missing");
    assert(!has_key(j, "elements"@));
    assert(!(m.agg is List) && !(m.agg is Distincts)) by {
        reveal_strlit("count");
        reveal_strlit("sum");
        reveal_strlit("avg");
        reveal_strlit("min");
        reveal_strlit("max");
        reveal_strlit("stdev");
        reveal_strlit("percentile");
        reveal_strlit("any");
        reveal_strlit("list");
        reveal_strlit("set");
        assert("set"@[1] == 'e' && "sum"@[1] == 'u' && "avg"@[0] == 'a' && "set"@[0] == 's');
        assert("min"@[0] == 'm' && "max"@[0] == 'm' && "any"@[0] == 'a');
        reveal(form::agg);
    }
    if of is Sum {
        assert(opentide_semantics::json::value_of(formal::Json::Int(0)) == Value::Int(0));
        assert(formal::Json::Int(0) != formal::Json::Str("missing"@));
    }
}

pub proof fn lemma_not_put()
    ensures
        not_put("name"@),
        not_put("agg"@),
        not_put("of"@),
        not_put("over"@),
        not_put("p"@),
        not_put("method"@),
        not_put("order"@),
        not_put("max"@),
        not_put("estimate"@),
        not_put("elements"@),
        not_put("skip_missing"@),
{
    reveal_strlit("where");
    reveal_strlit("empty");
    reveal_strlit("one");
    reveal_strlit("at");
    reveal_strlit("via");
    reveal_strlit("written");
    reveal_strlit("name");
    reveal_strlit("agg");
    reveal_strlit("of");
    reveal_strlit("over");
    reveal_strlit("p");
    reveal_strlit("method");
    reveal_strlit("order");
    reveal_strlit("max");
    reveal_strlit("estimate");
    reveal_strlit("elements");
    reveal_strlit("skip_missing");
    assert("where"@.len() == 5 && "where"@[0] == 'w');
    assert("empty"@.len() == 5 && "empty"@[0] == 'e' && "empty"@[1] == 'm');
    assert("one"@.len() == 3 && "one"@[0] == 'o');
    assert("at"@.len() == 2 && "at"@[0] == 'a');
    assert("via"@.len() == 3 && "via"@[0] == 'v');
    assert("written"@.len() == 7);
    assert("name"@.len() == 4);
    assert("agg"@.len() == 3 && "agg"@[0] == 'a');
    assert("of"@.len() == 2 && "of"@[0] == 'o');
    assert("over"@.len() == 4);
    assert("p"@.len() == 1);
    assert("method"@.len() == 6);
    assert("order"@.len() == 5 && "order"@[0] == 'o');
    assert("max"@.len() == 3 && "max"@[0] == 'm');
    assert("estimate"@.len() == 8 && "elements"@.len() == 8);
    assert("skip_missing"@.len() == 12);
}

// ---- The conditions
/// Whether each condition is true of the rows that it says, among those that are `good`.
pub open spec fn conds_hold(
    w: World,
    conditions: Seq<Predicate>,
    hold: spec_fn(int, Record) -> bool,
    good: spec_fn(Record) -> bool,
) -> bool {
    forall|i: int, here: Scope|
        0 <= i < conditions.len() && plain(here) && good(here.row) ==> #[trigger] true_when(
            w,
            conditions[i],
            here,
            hold(i, here.row),
        )
}

/// The condition that a draft is read with is true of the rows of which each of its conditions is.
pub proof fn lemma_where(
    w: World,
    j: formal::Json,
    conditions: Seq<Predicate>,
    m: means::Aggregate,
    hold: spec_fn(int, Record) -> bool,
    good: spec_fn(Record) -> bool,
    only: spec_fn(Record) -> bool,
)
    requires
        where_is(j, conditions),
        match get(j, "where"@) {
            Some(v) => m.condition matches Some(c) && says(v, c),
            None => m.condition is None,
        },
        conds_hold(w, conditions, hold, good),
        forall|row: Record| #[trigger]
            only(row) <==> forall|i: int| 0 <= i < conditions.len() ==> #[trigger] hold(i, row),
    ensures
        match m.condition {
            Some(c) => forall|here: Scope|
                plain(here) && good(here.row) ==> #[trigger] tells(w, c, here, only(here.row)),
            None => forall|row: Record| good(row) ==> #[trigger] only(row),
        },
{
    match m.condition {
        Some(c) => {
            assert forall|here: Scope| plain(here) && good(here.row) implies #[trigger] tells(
                w,
                c,
                here,
                only(here.row),
            ) by {
                let row = here.row;
                if conditions.len() == 1 {
                    assert(true_when(w, conditions[0], here, hold(0, row)));
                    assert(says(conditions[0].formal(), c));
                    assert(only(row) == hold(0, row));
                } else {
                    let v = get(j, "where"@)->Some_0;
                    assert(says(v, c));
                    let ps = c->All_0;
                    let holds = Seq::new(conditions.len(), |i: int| hold(i, row));
                    assert forall|i: int| 0 <= i < ps.len() implies tells(
                        w,
                        #[trigger] ps[i],
                        here,
                        holds[i],
                    ) by {
                        assert(says(conditions[i].formal(), ps[i]));
                        assert(true_when(w, conditions[i], here, hold(i, row)));
                    }
                    lemma_all_tells(w, ps, here, holds);
                    assert(only(row) == forall|i: int| 0 <= i < holds.len() ==> holds[i]) by {
                        if only(row) {
                            assert forall|i: int| 0 <= i < holds.len() implies holds[i] by {
                                assert(hold(i, row));
                            }
                        }
                        if forall|i: int| 0 <= i < holds.len() ==> holds[i] {
                            assert forall|i: int| 0 <= i < conditions.len() implies #[trigger] hold(
                                i,
                                row,
                            ) by {
                                assert(holds[i]);
                            }
                        }
                    }
                }
            }
        },
        None => {
            assert forall|row: Record| good(row) implies #[trigger] only(row) by {
                assert(conditions.len() == 0);
            }
        },
    }
}

// ---- What the aggregate reads
/// What an expression gives of a row, as an aggregate reads it.
pub open spec fn value_of_part(s: Hunted, x: Part, found: Seq<Value>, computed: bool) -> spec_fn(
    Record,
) -> Value {
    |row: Record|
        if computed {
            super::super::meaning::value(on(s, row, found), x)
        } else {
            super::super::meaning::kept(on(s, row, found), x)
        }
}

/// Whether a term is worth `f` of each row that has the columns set, and `f` is what `g` is once a
/// list of one is that value.
pub open spec fn feeds(
    w: World,
    set: Seq<(String, Term)>,
    t: Term,
    f: spec_fn(Record) -> Value,
    g: spec_fn(Record) -> Value,
) -> bool {
    &&& forall|here: Scope|
        plain(here) && has_set(w, set, here.row) ==> #[trigger] worth(w, t, here, f(here.row))
    &&& forall|row: Record| #[trigger] has_set(w, set, row) ==> one(f(row)) == one(g(row))
}

/// The same in every run.
pub open spec fn fed(
    names: Names,
    of: Hunting,
    terms: Seq<Term>,
    set: Seq<(String, Term)>,
    t: Term,
    x: Part,
    computed: bool,
) -> bool {
    forall|w: World, found: Seq<Value>|
        carries(w, names) && #[trigger] found_at(w, terms, found) ==> exists|
            f: spec_fn(Record) -> Value,
        | #[trigger]
            feeds(w, set, t, f, value_of_part(hunted(ground(w), of), x, found, computed))
}

/// A column that holds the value gives it, once a list of one is that value.
pub proof fn lemma_fed_row(w: World, value: Term, row: Record, n: nat, g: Value)
    requires
        is_read(value),
        worth(
            w,
            value,
            Scope {
                row,
                of: Map::empty(),
                params: Map::empty(),
                elements: Map::empty(),
                site: arbitrary(),
            },
            g,
        ),
        worth(
            w,
            value,
            Scope {
                row,
                of: Map::empty(),
                params: Map::empty(),
                elements: Map::empty(),
                site: arbitrary(),
            },
            value_at(row, nth_name("$value"@, n)),
        ),
    ensures
        one(one(cell(row, nth_name("$value"@, n)))) == one(g),
{
    let column = nth_name("$value"@, n);
    let y = choose|y: means::Term| #[trigger] says_term(value.formal(), y);
    let here = Scope {
        row,
        of: Map::empty(),
        params: Map::empty(),
        elements: Map::empty(),
        site: arbitrary(),
    };
    lemma_one_value(w, y, here, value_at(row, column), g);
    reveal_strlit("$value");
    assert(!"$value"@.contains('.'));
    lemma_nth("$value"@, n);
    lemma_cell_one(row, column);
    lemma_one_is_settled(cell(row, column));
}

/// A value that a column holds gives it to what reads the column, once a list of one is that value.
pub proof fn lemma_fed_set(
    w: World,
    set: Seq<(String, Term)>,
    value: Term,
    t: Term,
    g: spec_fn(Record) -> Value,
    n: nat,
)
    requires
        forall|here: Scope| plain(here) ==> #[trigger] worth(w, value, here, g(here.row)),
        set.len() == 1,
        set[0].1 == value,
        set[0].0@ == nth_name("$value"@, n),
        super::order_told::reads_column(t, nth_name("$value"@, n)),
    ensures
        feeds(w, set, t, |row: Record| one(cell(row, nth_name("$value"@, n))), g),
{
    let column = nth_name("$value"@, n);
    let f = |row: Record| one(cell(row, column));
    assert forall|here: Scope| plain(here) && has_set(w, set, here.row) implies #[trigger] worth(
        w,
        t,
        here,
        f(here.row),
    ) by {}
    assert forall|row: Record| #[trigger] has_set(w, set, row) implies one(f(row)) == one(
        g(row),
    ) by {
        let here = Scope {
            row,
            of: Map::empty(),
            params: Map::empty(),
            elements: Map::empty(),
            site: arbitrary(),
        };
        assert(plain(here));
        assert(is_read(set[0].1));
        assert(worth(w, set[0].1, here, value_at(row, set[0].0@)));
        assert(worth(w, value, here, g(row)));
        lemma_fed_row(w, value, row, n, g(row));
    }
}

/// A value that is no condition, read from the table's columns, feeds an aggregate: as it is, or
/// from the column that it is set in before the node.
pub proof fn lemma_fed(
    names: Names,
    of: Hunting,
    terms: Seq<Term>,
    set: Seq<(String, Term)>,
    value: Term,
    t: Term,
    x: Part,
    computed: bool,
    n: nat,
)
    requires
        forall|w: World, here: Scope, found: Seq<Value>|
            carries(w, names) && plain(here) && #[trigger] found_at(w, terms, found)
                ==> #[trigger] worth(
                w,
                value,
                here,
                value_of_part(hunted(ground(w), of), x, found, computed)(here.row),
            ),
        (t == value && set.len() == 0) || {
            &&& set.len() == 1
            &&& set[0].1 == value
            &&& set[0].0@ == nth_name("$value"@, n)
            &&& super::order_told::reads_column(t, nth_name("$value"@, n))
        },
    ensures
        fed(names, of, terms, set, t, x, computed),
{
    assert forall|w: World, found: Seq<Value>|
        carries(w, names) && #[trigger] found_at(w, terms, found) implies exists|
        f: spec_fn(Record) -> Value,
    | #[trigger]
        feeds(w, set, t, f, value_of_part(hunted(ground(w), of), x, found, computed)) by {
        let g = value_of_part(hunted(ground(w), of), x, found, computed);
        assert forall|here: Scope| plain(here) implies #[trigger] worth(
            w,
            value,
            here,
            g(here.row),
        ) by {}
        if t == value && set.len() == 0 {
            assert(feeds(w, set, t, g, g));
        } else {
            lemma_fed_set(w, set, value, t, g, n);
        }
    }
}

/// A term has one value in a place.
pub proof fn lemma_one_value(w: World, x: means::Term, at: Scope, a: Value, b: Value)
    requires
        term_gives(w, x, at, a),
        term_gives(w, x, at, b),
    ensures
        a == b,
{
    reveal(term_gives);
    assert(crate::told::alike(at, at));
}

// ---- A column that is read back
/// A name with no dot reads no part of another column.
proof fn lemma_no_dot(row: Record, name: Text, most: nat)
    requires
        !name.contains('.'),
    ensures
        below(Value::Map(row), name, most) is Missing,
    decreases most,
{
    reveal_with_fuel(below, 2);
    if !(most <= 1 || most > name.len()) {
        let at = most - 1;
        assert(name[at] != '.') by {
            assert(name.contains(name[at]));
        }
        lemma_no_dot(row, name, at as nat);
    }
}

/// A read of a column gives what it holds: of one that a row does not hold, a name with a dot may
/// read a part of another.
pub proof fn lemma_cell_one(row: Record, name: Text)
    requires
        !name.contains('.') || has_name(row, name) || !(value_at(row, name) is Missing),
    ensures
        one(cell(row, name)) == one(value_at(row, name)),
{
    reveal(opentide_semantics::value::column);
    if !has_name(row, name) {
        lemma_no_dot(row, name, name.len());
    }
}

// ---- The values that the aggregate reads
/// The rows that the module reads of a group are the meaning's, with the same values.
pub proof fn lemma_same_read(
    s: Hunted,
    k: Knows,
    when: Seq<Part>,
    found: Seq<Value>,
    rows: Tuples,
    members: Seq<int>,
    only: spec_fn(Record) -> bool,
)
    requires
        forall|j: int| 0 <= j < members.len() ==> 0 <= #[trigger] members[j] < rows.len(),
        forall|row: Record| #[trigger] only(row) == meets(s, when, found, row),
    ensures
        rows_read(rows, members, only) == read_rows(s, when, found, flow_of(s, k, rows), members),
        forall|j: int|
            0 <= j < rows_read(rows, members, only).len() ==> {
                let i = #[trigger] rows_read(rows, members, only)[j];
                0 <= i < rows.len() && flow_of(s, k, rows).rows[i].cols == rows[i].row
            },
{
    let f = flow_of(s, k, rows);
    let a = |i: int| only(rows[i].row);
    let b = |i: int| meets(s, when, found, f.rows[i].cols);
    assert forall|j: int| 0 <= j < members.len() implies a(#[trigger] members[j]) == b(
        members[j],
    ) by {
        let i = members[j];
        assert(f.rows[i] == row_of(s, k, rows[i].row));
        assert(only(rows[i].row) == meets(s, when, found, rows[i].row));
    }
    lemma_filter_same(members, a, b);
    let read = rows_read(rows, members, only);
    assert forall|j: int| 0 <= j < read.len() implies {
        let i = #[trigger] read[j];
        0 <= i < rows.len() && f.rows[i].cols == rows[i].row
    } by {
        let i = read[j];
        assert(read.contains(i));
        members.lemma_filter_contains_rev(a, i);
        let q = choose|q: int| 0 <= q < members.len() && members[q] == i;
        assert(0 <= members[q] < rows.len());
        assert(f.rows[i] == row_of(s, k, rows[i].row));
    }
}

proof fn lemma_filter_same(of: Seq<int>, a: spec_fn(int) -> bool, b: spec_fn(int) -> bool)
    requires
        forall|j: int| 0 <= j < of.len() ==> a(#[trigger] of[j]) == b(of[j]),
    ensures
        of.filter(a) == of.filter(b),
    decreases of.len(),
{
    reveal(Seq::filter);
    if of.len() > 0 {
        let rest = of.drop_last();
        assert forall|j: int| 0 <= j < rest.len() implies a(#[trigger] rest[j]) == b(rest[j]) by {
            assert(rest[j] == of[j]);
        }
        lemma_filter_same(rest, a, b);
        assert(a(of[of.len() - 1]) == b(of[of.len() - 1]));
    }
}

/// The values read are those that the meaning reads.
pub proof fn lemma_values(
    s: Hunted,
    k: Knows,
    x: Part,
    found: Seq<Value>,
    computed: bool,
    rows: Tuples,
    read: Seq<int>,
    f: spec_fn(Record) -> Value,
)
    requires
        forall|j: int|
            0 <= j < read.len() ==> {
                let i = #[trigger] read[j];
                &&& 0 <= i < rows.len()
                &&& flow_of(s, k, rows).rows[i].cols == rows[i].row
                &&& one(f(rows[i].row)) == one(value_of_part(s, x, found, computed)(rows[i].row))
            },
    ensures
        values_read(rows, read, f) == if computed {
            computed_at(s, found, flow_of(s, k, rows), read, x)
        } else {
            copied_at(s, found, flow_of(s, k, rows), read, x)
        },
{
    let wide = flow_of(s, k, rows);
    let a = values_read(rows, read, f);
    let b = if computed {
        computed_at(s, found, wide, read, x)
    } else {
        copied_at(s, found, wide, read, x)
    };
    assert forall|j: int| 0 <= j < a.len() implies a[j] == #[trigger] b[j] by {
        let i = read[j];
        assert(wide.rows[i].cols == rows[i].row);
    }
    assert(a =~= b);
}

// ---- What the meaning says of what the node gives
/// `pct`, where no value is a text.
pub proof fn lemma_percentile(
    e: Env,
    s: Hunted,
    a: means::Aggregate,
    x: Part,
    read: Seq<Value>,
    turn: Seq<int>,
    digits: Text,
)
    requires
        is_order(turn, read.len()),
        !told_text(x, read),
        when_empty(a) is Missing,
        a.agg matches means::Agg::Percentile(p, method) && Some(p)
            == super::super::meaning::written_number(digits) && (taken(e, method) == if second(
            s,
            "percentile-method"@,
        ) {
            Method::Linear
        } else {
            Method::Nearest
        }),
    ensures
        ({
            let every = in_this_turn(read, turn);
            percentile_of(s, x, read, digits, or_nan(aggregated(e, a, every, present(every))))
        }),
{
    let every = in_this_turn(read, turn);
    super::groups_told::lemma_turn(read, turn);
    super::groups_told::lemma_numbers(every, read);
    let sums = summed(present(every));
    super::groups_told::lemma_same_values(sums, numbers(read));
    if sums.len() > 0 {
        let by = |x: Value, y: Value| keys(key(x), key(y));
        assert forall|u: Value, v: Value| #[trigger]
            by(v, u) == opentide_semantics::value::turned(by(u, v)) by {
            lemma_key_turn(key(u), key(v));
        }
        assert forall|u: Value, v: Value, z: Value|
            !(#[trigger] by(u, v) is After) && !(#[trigger] by(v, z) is After) implies !(by(
            u,
            z,
        ) is After) by {
            lemma_key_chain(key(u), key(v), key(z));
        }
        lemma_sorted_bag(sums, by);
        let there = sorted(sums, by);
        assert(in_size(numbers(read), there));
    }
}

/// `one` of what a node gives of values that are no lists of one is what it gives.
pub proof fn lemma_settled_gives(e: Env, a: means::Aggregate, every: Seq<Value>)
    requires
        forall|i: int| 0 <= i < every.len() ==> one(#[trigger] every[i]) == every[i],
        when_empty(a) is Missing || when_empty(a) == Value::Int(0),
        a.agg is Sum || a.agg is Avg || a.agg is Min || a.agg is Max || a.agg is Stdev
            || a.agg is Percentile || a.agg is Any,
    ensures
        one(aggregated(e, a, every, present(every))) == aggregated(e, a, every, present(every)),
{
    let read = present(every);
    assert forall|i: int| 0 <= i < read.len() implies one(#[trigger] read[i]) == read[i] by {
        every.lemma_filter_pred(|v: Value| !(v is Missing), i);
        assert(read.contains(read[i]));
        every.lemma_filter_contains_rev(|v: Value| !(v is Missing), read[i]);
        let j = choose|j: int| 0 <= j < every.len() && every[j] == read[i];
        assert(one(every[j]) == every[j]);
    }
    let sums = summed(read);
    assert forall|i: int| 0 <= i < sums.len() implies !((#[trigger] sums[i]) is List) by {
        lemma_summed_plain(read, i);
    }
    match a.agg {
        means::Agg::Min | means::Agg::Max => {
            if read.len() > 0 {
                lemma_extreme_in(read, a.agg is Max);
            }
        },
        means::Agg::Percentile(p, method) => {
            if sums.len() > 0 {
                lemma_percentile_plain(sums, fraction(p), taken(e, method));
            }
        },
        means::Agg::Stdev(over, of_one) => {
            if sums.len() > 0 {
                lemma_deviation_plain(sums, taken(e, over), taken(e, of_one));
            }
        },
        _ => {},
    }
}

proof fn lemma_summed_plain(read: Seq<Value>, i: int)
    requires
        0 <= i < summed(read).len(),
    ensures
        !(summed(read)[i] is List),
{
    let made = |v: Value|
        match opentide_semantics::number::operand(v) {
            Some(v) => v,
            None => Value::Missing,
        };
    let all = read.map_values(made);
    let there = |v: Value| !(v is Missing);
    let v = summed(read)[i];
    assert(all.filter(there).contains(v));
    all.lemma_filter_contains_rev(there, v);
    let j = choose|j: int| 0 <= j < all.len() && all[j] == v;
    assert(all[j] == made(read[j]));
}

proof fn lemma_extreme_in(of: Seq<Value>, greatest: bool)
    requires
        of.len() > 0,
        forall|i: int| 0 <= i < of.len() ==> one(#[trigger] of[i]) == of[i],
    ensures
        one(extreme(of, greatest)) == extreme(of, greatest),
    decreases of.len(),
{
    reveal_with_fuel(extreme, 2);
    if of.len() > 1 {
        let rest = of.drop_last();
        assert forall|i: int| 0 <= i < rest.len() implies one(#[trigger] rest[i]) == rest[i] by {
            assert(rest[i] == of[i]);
        }
        lemma_extreme_in(rest, greatest);
        assert(one(of[of.len() - 1]) == of[of.len() - 1]);
    }
}

proof fn lemma_percentile_plain(items: Seq<Value>, p: (int, int), method: Method)
    requires
        items.len() > 0,
        forall|i: int| 0 <= i < items.len() ==> !((#[trigger] items[i]) is List),
    ensures
        ({
            let by = |x: Value, y: Value| keys(key(x), key(y));
            !(percentile_at(sorted(items, by), p, method) is List)
        }),
{
    let by = |x: Value, y: Value| keys(key(x), key(y));
    assert forall|u: Value, v: Value| #[trigger]
        by(v, u) == opentide_semantics::value::turned(by(u, v)) by {
        lemma_key_turn(key(u), key(v));
    }
    assert forall|u: Value, v: Value, z: Value|
        !(#[trigger] by(u, v) is After) && !(#[trigger] by(v, z) is After) implies !(by(
        u,
        z,
    ) is After) by {
        lemma_key_chain(key(u), key(v), key(z));
    }
    lemma_sorted_bag(items, by);
    let there = sorted(items, by);
    super::groups_told::lemma_same_values(there, items);
    assert forall|i: int| 0 <= i < there.len() implies !((#[trigger] there[i]) is List) by {
        assert(there.contains(there[i]));
        let j = choose|j: int| 0 <= j < items.len() && items[j] == there[i];
        assert(!(items[j] is List));
    }
}

proof fn lemma_deviation_plain(items: Seq<Value>, over: Over, of_one: OfOne)
    ensures
        !(opentide_semantics::aggregate::deviation(items, over, of_one) is List),
{
}

// ---- The draft that stands for an aggregate of the query
/// Whether these are the conditions of an aggregate, in every run.
pub open spec fn conditioned(
    names: Names,
    of: Hunting,
    terms: Seq<Term>,
    conditions: Seq<Predicate>,
    when: Seq<Part>,
) -> bool {
    &&& conditions.len() == when.len()
    &&& forall|w: World, found: Seq<Value>, i: int, here: Scope|
        carries(w, names) && found_at(w, terms, found) && 0 <= i < conditions.len() && plain(here)
            ==> #[trigger] true_when_of(w, conditions[i], here, found, of, when[i])
}

/// Whether a condition is true of a row that its expression is true of.
pub open spec fn true_when_of(
    w: World,
    condition: Predicate,
    here: Scope,
    found: Seq<Value>,
    of: Hunting,
    x: Part,
) -> bool {
    true_when(w, condition, here, holds(on(hunted(ground(w), of), here.row, found), x, false))
}

/// The values that an aggregate of the query reads.
pub open spec fn read_values(
    s: Hunted,
    found: Seq<Value>,
    wide: Flow,
    read: Seq<int>,
    x: Part,
    computed: bool,
) -> Seq<Value> {
    if computed {
        computed_at(s, found, wide, read, x)
    } else {
        copied_at(s, found, wide, read, x)
    }
}

/// What a draft gives of rows: how many there are, or what it makes of the values in some order.
pub open spec fn given(
    e: Env,
    m: means::Aggregate,
    values: Seq<Value>,
    many: nat,
    v: Value,
) -> bool {
    if m.of is None {
        v == Value::Int(many as int)
    } else {
        exists|turn: Seq<int>| #[trigger] given_in(e, m, values, turn, v)
    }
}

/// What it makes of them in one order.
pub open spec fn given_in(
    e: Env,
    m: means::Aggregate,
    values: Seq<Value>,
    turn: Seq<int>,
    v: Value,
) -> bool {
    is_order(turn, values.len()) && v == aggregated(
        e,
        m,
        in_this_turn(values, turn),
        present(in_this_turn(values, turn)),
    )
}

/// Whether what the module's aggregate gives of rows of a table is given of those that the query's
/// reads, and what that is.
pub open spec fn gives_read(
    w: World,
    s: Hunted,
    k: Knows,
    found: Seq<Value>,
    when: Seq<Part>,
    x: Part,
    computed: bool,
    rows: Tuples,
    members: Seq<int>,
    m: means::Aggregate,
    v: Value,
) -> bool {
    let wide = flow_of(s, k, rows);
    let read = read_rows(s, when, found, wide, members);
    given(w.env, m, read_values(s, found, wide, read, x, computed), read.len(), v)
}

/// A draft that `over` makes reads of a group what the query's aggregate does.
pub proof fn lemma_read_by(
    w: World,
    names: Names,
    of: Hunting,
    terms: Seq<Term>,
    k: Knows,
    found: Seq<Value>,
    when: Seq<Part>,
    conditions: Seq<Predicate>,
    j: formal::Json,
    name: Text,
    draft: Agg,
    m: means::Aggregate,
    set: Seq<(String, Term)>,
    x: Part,
    computed: bool,
    rows: Tuples,
)
    requires
        carries(w, names),
        found_at(w, terms, found),
        is_draft(j, name, draft, conditions),
        says_aggregate(j, m),
        draft is Rows || draft is Sum || draft is Avg || draft is Min || draft is Max
            || draft is Stdev || draft is Percentile || draft is Any,
        conditioned(names, of, terms, conditions, when),
        all_set(w, set, rows),
        match draft.reads() {
            Some(t) => fed(names, of, terms, set, t, x, computed),
            None => draft is Rows,
        },
    ensures
        m.name == name,
        m.estimate is None,
        form::agg(j) == Some(m.agg),
        m.of is None <==> draft.reads() is None,
        m.empty == Some(
            if draft is Sum {
                Value::Int(0)
            } else {
                Value::Missing
            },
        ),
        always_gives(w, m, rows),
        forall|members: Seq<int>, v: Value|
            are_rows(members, rows.len()) && #[trigger] gave(w, m, rows, members, v) ==> gives_read(
                w,
                hunted(ground(w), of),
                k,
                found,
                when,
                x,
                computed,
                rows,
                members,
                m,
                v,
            ),
{
    let s = hunted(ground(w), of);
    lemma_draft_reads(j, name, draft, conditions, m);
    let good = |row: Record| has_set(w, set, row);
    let only = |row: Record| meets(s, when, found, row);
    let hold = |i: int, row: Record| holds(on(s, row, found), when[i], false);
    let target = value_of_part(s, x, found, computed);
    let f = match draft.reads() {
        Some(t) => choose|f: spec_fn(Record) -> Value| #[trigger] feeds(w, set, t, f, target),
        None => target,
    };
    if draft.reads() is Some {
        let t = draft.reads()->0;
        assert(feeds(w, set, t, f, target));
        let y = m.of->0;
        assert forall|here: Scope| plain(here) && good(here.row) implies #[trigger] term_gives(
            w,
            y,
            here,
            f(here.row),
        ) by {
            assert(worth(w, t, here, f(here.row)));
        }
    } else {
        assert(get(j, "agg"@) == Some(formal::Json::Str("count"@)));
        lemma_agg_plain(j, m.agg, "count"@);
    }
    assert(conds_hold(w, conditions, hold, good)) by {
        assert forall|i: int, here: Scope|
            0 <= i < conditions.len() && plain(here) && good(here.row) implies #[trigger] true_when(
            w,
            conditions[i],
            here,
            hold(i, here.row),
        ) by {
            assert(true_when_of(w, conditions[i], here, found, of, when[i]));
        }
    }
    assert forall|row: Record| #[trigger]
        only(row) <==> forall|i: int| 0 <= i < conditions.len() ==> #[trigger] hold(i, row) by {
        assert forall|i: int| only(row) && 0 <= i < conditions.len() implies #[trigger] hold(
            i,
            row,
        ) by {
            assert(holds(on(s, row, found), when[i], false));
        }
        if forall|i: int| 0 <= i < conditions.len() ==> #[trigger] hold(i, row) {
            assert forall|c: int| 0 <= c < when.len() implies holds(
                on(s, row, found),
                #[trigger] when[c],
                false,
            ) by {
                assert(hold(c, row));
            }
        }
    }
    lemma_where(w, j, conditions, m, hold, good, only);
    assert(reads(w, m, f, only, good));
    assert forall|i: int| 0 <= i < rows.len() implies good(#[trigger] rows[i].row) by {
        assert(has_set(w, set, rows[i].row));
    }
    lemma_gave(w, m, rows, f, only, good);
    assert forall|members: Seq<int>, v: Value|
        are_rows(members, rows.len()) && #[trigger] gave(w, m, rows, members, v) implies gives_read(
        w,
        s,
        k,
        found,
        when,
        x,
        computed,
        rows,
        members,
        m,
        v,
    ) by {
        let wide = flow_of(s, k, rows);
        let read = rows_read(rows, members, only);
        lemma_same_read(s, k, when, found, rows, members, only);
        let mine = values_read(rows, read, f);
        assert(says_of(w.env, m, mine, v));
        let (turn, exact) = choose|turn: Seq<int>, exact: Value| #[trigger]
            said_in(w.env, m, mine, turn, exact) && (v == exact || (m.estimate is Some && exists|
                site: Site,
            | #[trigger]
                (w.env.estimates)(site, exact) == v));
        assert(said_in(w.env, m, mine, turn, v));
        if m.of is Some {
            let t = draft.reads()->0;
            assert(feeds(w, set, t, f, target));
            assert forall|q: int| 0 <= q < read.len() implies {
                let i = #[trigger] read[q];
                &&& 0 <= i < rows.len()
                &&& wide.rows[i].cols == rows[i].row
                &&& one(f(rows[i].row)) == one(target(rows[i].row))
            } by {
                let i = read[q];
                assert(has_set(w, set, rows[i].row));
            }
            lemma_values(s, k, x, found, computed, rows, read, f);
            assert(given_in(w.env, m, mine, turn, v));
        }
    }
}

/// The same of one aggregate that `over` makes, in every run.
pub open spec fn one_says(
    w: World,
    s: Hunted,
    k: Knows,
    of: hunt::Agg,
    found: Seq<Value>,
    set: Seq<(String, Term)>,
    m: means::Aggregate,
    term: Option<Term>,
    name: Text,
) -> bool {
    &&& m.name == name
    &&& forall|rows: Tuples| all_set(w, set, rows) ==> #[trigger] always_gives(w, m, rows)
    &&& forall|rows: Tuples, members: Seq<int>, row: Record|
        all_set(w, set, rows) && are_rows(members, rows.len()) && #[trigger] gave(
            w,
            m,
            rows,
            members,
            value_at(row, name),
        ) && has_name(row, name) ==> comes_to(w, s, k, of, found, rows, members, row, term)
    &&& of.gives is Count || of.gives is Sum ==> {
        &&& m.estimate is None
        &&& passes_on(w, set, seq![m], term, of.column@)
        &&& forall|rows: Tuples, members: Seq<int>, v: Value|
            all_set(w, set, rows) && are_rows(members, rows.len()) && #[trigger] gave(
                w,
                m,
                rows,
                members,
                v,
            ) ==> !(one(v) is Str) && (of.gives is Count ==> !(v is Missing))
    }
}

/// Whether the column becomes what the meaning allows of the rows.
pub open spec fn comes_to(
    w: World,
    s: Hunted,
    k: Knows,
    of: hunt::Agg,
    found: Seq<Value>,
    rows: Tuples,
    members: Seq<int>,
    row: Record,
    term: Option<Term>,
) -> bool {
    exists|v: Value| #[trigger]
        becomes(w, term, of.column@, row, v) && gives(
            s,
            of.gives,
            found,
            flow_of(s, k, rows),
            read_rows(s, of.when@, found, flow_of(s, k, rows), members),
            v,
        )
}

/// One aggregate that stands for the query's says it.
pub proof fn lemma_drafted_one(
    names: Names,
    of: Hunting,
    terms: Seq<Term>,
    k: Knows,
    agg: hunt::Agg,
    n: nat,
    set: Seq<(String, Term)>,
    aggs: Seq<Aggregate>,
    term: Option<Term>,
    name: Text,
)
    requires
        super::group_told::is_allowed(k, agg),
        set.len() <= 1,
        set.len() == 1 ==> set[0].0@ == nth_name("$value"@, n) && says_written(
            names,
            of,
            terms,
            set[0].1,
        ),
        aggs.len() == 1,
        own_column(n, agg.column@, name),
        term is None ==> name == agg.column@,
        agg.gives is Count || agg.gives is Sum ==> name == agg.column@ && get(
            aggs[0].formal(),
            "estimate"@,
        ) is None,
        forall|w: World, found: Seq<Value>, m: means::Aggregate|
            carries(w, names) && found_at(w, terms, found) && says_aggregate(aggs[0].formal(), m)
                ==> #[trigger] one_says(
                w,
                hunted(ground(w), of),
                k,
                agg,
                found,
                set,
                m,
                term,
                name,
            ),
    ensures
        drafted(names, of, terms, k, agg, n, set, aggs, term),
{
    assert forall|w: World, found: Seq<Value>, ms: Seq<means::Aggregate>|
        #![trigger found_at(w, terms, found), aggs_say(aggs, ms)]
        carries(w, names) && found_at(w, terms, found) && aggs_say(aggs, ms) implies {
        &&& forall|i: int| 0 <= i < ms.len() ==> own_column(n, agg.column@, #[trigger] ms[i].name)
        &&& aggs_named(ms).no_duplicates()
        &&& term is None ==> aggs_named(ms).contains(agg.column@)
        &&& says_agg(w, hunted(ground(w), of), k, agg, found, set, ms, term)
        &&& agg.gives is Count || agg.gives is Sum ==> {
            &&& ms[0].name == agg.column@
            &&& ms[0].estimate is None
            &&& passes_on(w, set, ms, term, agg.column@)
            &&& forall|rows: Tuples, members: Seq<int>, v: Value|
                all_set(w, set, rows) && are_rows(members, rows.len()) && #[trigger] gave(
                    w,
                    ms[0],
                    rows,
                    members,
                    v,
                ) ==> !(one(v) is Str) && (agg.gives is Count ==> !(v is Missing))
        }
    } by {
        let s = hunted(ground(w), of);
        assert(ms.len() == 1 && says_aggregate(aggs[0].formal(), ms[0]));
        let m = ms[0];
        assert(one_says(w, s, k, agg, found, set, m, term, name));
        assert(ms =~= seq![m]);
        let named = aggs_named(ms);
        assert(named.len() == 1 && named[0] == m.name);
        assert(named.contains(name));
        assert forall|rows: Tuples, i: int|
            0 <= i < ms.len() && all_set(w, set, rows) implies #[trigger] always_gives(
            w,
            ms[i],
            rows,
        ) by {
            assert(always_gives(w, m, rows));
        }
        assert forall|rows: Tuples, members: Seq<int>, row: Record| #[trigger]
            read_off(w, set, ms, rows, members, row) implies exists|v: Value| #[trigger]
            becomes(w, term, agg.column@, row, v) && (allowed(flow_of(s, k, rows), agg) ==> gives(
                s,
                agg.gives,
                found,
                flow_of(s, k, rows),
                read_rows(s, agg.when@, found, flow_of(s, k, rows), members),
                v,
            )) by {
            assert(gave(w, ms[0], rows, members, value_at(row, ms[0].name)));
            assert(comes_to(w, s, k, agg, found, rows, members, row, term));
            assert(allowed(flow_of(s, k, rows), agg));
        }
    }
}

// ---- Each aggregate
/// `count`.
pub proof fn lemma_one_count(
    w: World,
    names: Names,
    of: Hunting,
    terms: Seq<Term>,
    k: Knows,
    found: Seq<Value>,
    agg: hunt::Agg,
    conditions: Seq<Predicate>,
    j: formal::Json,
    m: means::Aggregate,
)
    requires
        carries(w, names),
        found_at(w, terms, found),
        agg.gives is Count,
        is_draft(j, agg.column@, Agg::Rows, conditions),
        says_aggregate(j, m),
        conditioned(names, of, terms, conditions, agg.when@),
    ensures
        one_says(w, hunted(ground(w), of), k, agg, found, Seq::empty(), m, None, agg.column@),
{
    let s = hunted(ground(w), of);
    let set = Seq::<(String, Term)>::empty();
    let name = agg.column@;
    assert forall|rows: Tuples| #[trigger] all_set(w, set, rows) implies always_gives(w, m, rows)
        && (forall|members: Seq<int>, v: Value|
        are_rows(members, rows.len()) && #[trigger] gave(w, m, rows, members, v) ==> v
            == Value::Int(
            read_rows(s, agg.when@, found, flow_of(s, k, rows), members).len() as int,
        )) by {
        lemma_read_by(
            w,
            names,
            of,
            terms,
            k,
            found,
            agg.when@,
            conditions,
            j,
            name,
            Agg::Rows,
            m,
            set,
            arbitrary(),
            false,
            rows,
        );
    }
    assert(all_set(w, set, Seq::empty()));
    lemma_read_by(
        w,
        names,
        of,
        terms,
        k,
        found,
        agg.when@,
        conditions,
        j,
        name,
        Agg::Rows,
        m,
        set,
        arbitrary(),
        false,
        Seq::empty(),
    );
    assert forall|rows: Tuples, members: Seq<int>, row: Record|
        all_set(w, set, rows) && are_rows(members, rows.len()) && #[trigger] gave(
            w,
            m,
            rows,
            members,
            value_at(row, name),
        ) && has_name(row, name) implies comes_to(
        w,
        s,
        k,
        agg,
        found,
        rows,
        members,
        row,
        None,
    ) by {
        assert(becomes(w, None, name, row, value_at(row, name)));
    }
    lemma_passes_on(w, set, seq![m], name);
    assert forall|rows: Tuples, members: Seq<int>, v: Value|
        all_set(w, set, rows) && are_rows(members, rows.len()) && #[trigger] gave(
            w,
            m,
            rows,
            members,
            v,
        ) implies !(one(v) is Str) && !(v is Missing) by {}
}

/// A column that nothing is done to is passed on.
pub proof fn lemma_passes_on(
    w: World,
    set: Seq<(String, Term)>,
    ms: Seq<means::Aggregate>,
    column: Text,
)
    ensures
        passes_on(w, set, ms, None, column),
{
    assert forall|rows: Tuples, members: Seq<int>, a: Record, b: Record|
        #![trigger read_off(w, set, ms, rows, members, a), but_for(a, b, column)]
        read_off(w, set, ms, rows, members, a) && but_for(a, b, column) implies exists|none: bool|
     #[trigger]
        passed(w, None, column, a, none) && passed(w, None, column, b, none) by {
        assert(passed(w, None, column, a, false) && passed(w, None, column, b, false));
    }
}

/// Any of some values that are no lists of one is what the query may have, and no list of one.
proof fn lemma_any_settled(
    e: Env,
    m: means::Aggregate,
    values: Seq<Value>,
    turn: Seq<int>,
    v: Value,
)
    requires
        given_in(e, m, values, turn, v),
        m.agg is Any,
        m.empty == Some(Value::Missing),
        forall|i: int| 0 <= i < values.len() ==> one(#[trigger] values[i]) == values[i],
    ensures
        any_of(values, v),
        one(v) == v,
{
    lemma_any(e, m, values, turn);
    lemma_turned_settled(values, turn);
    lemma_settled_gives(e, m, in_this_turn(values, turn));
}

/// The values that are copied are no lists of one.
proof fn lemma_copied_settled(s: Hunted, found: Seq<Value>, wide: Flow, rows: Seq<int>, x: Part)
    ensures
        forall|i: int|
            0 <= i < copied_at(s, found, wide, rows, x).len() ==> one(
                #[trigger] copied_at(s, found, wide, rows, x)[i],
            ) == copied_at(s, found, wide, rows, x)[i],
{
    assert forall|i: int| 0 <= i < copied_at(s, found, wide, rows, x).len() implies one(
        #[trigger] copied_at(s, found, wide, rows, x)[i],
    ) == copied_at(s, found, wide, rows, x)[i] by {
        lemma_one_is_settled(super::super::meaning::kept(on(s, wide.rows[rows[i]].cols, found), x));
    }
}

/// What `any` gives on the row of a group is what the query asks for.
#[verifier::spinoff_prover]
proof fn lemma_any_row(
    w: World,
    names: Names,
    of: Hunting,
    terms: Seq<Term>,
    k: Knows,
    found: Seq<Value>,
    agg: hunt::Agg,
    y: Part,
    conditions: Seq<Predicate>,
    j: formal::Json,
    m: means::Aggregate,
    set: Seq<(String, Term)>,
    t: Term,
    term: Option<Term>,
    name: Text,
    rows: Tuples,
    members: Seq<int>,
    row: Record,
)
    requires
        carries(w, names),
        found_at(w, terms, found),
        agg.gives == Gives::Any(y),
        is_draft(j, name, Agg::Any(t), conditions),
        says_aggregate(j, m),
        conditioned(names, of, terms, conditions, agg.when@),
        fed(names, of, terms, set, t, y, false),
        match term {
            Some(term) => super::order_told::reads_column(term, name),
            None => name == agg.column@,
        },
        all_set(w, set, rows),
        are_rows(members, rows.len()),
        gave(w, m, rows, members, value_at(row, name)),
        has_name(row, name),
    ensures
        comes_to(w, hunted(ground(w), of), k, agg, found, rows, members, row, term),
{
    hide(conditioned);
    hide(fed);
    hide(is_draft);
    hide(given_in);
    hide(read_rows);
    hide(copied_at);
    hide(any_of);
    hide(becomes);
    let s = hunted(ground(w), of);
    let draft = Agg::Any(t);
    assert(draft.reads() == Some(t));
    let v = value_at(row, name);
    lemma_read_by(
        w,
        names,
        of,
        terms,
        k,
        found,
        agg.when@,
        conditions,
        j,
        name,
        draft,
        m,
        set,
        y,
        false,
        rows,
    );
    let wide = flow_of(s, k, rows);
    let read = read_rows(s, agg.when@, found, wide, members);
    let values = copied_at(s, found, wide, read, y);
    assert(gives_read(w, s, k, found, agg.when@, y, false, rows, members, m, v));
    let turn = choose|turn: Seq<int>| #[trigger] given_in(w.env, m, values, turn, v);
    assert(get(j, "agg"@) == get(aggregate_json(name, draft), "agg"@)) by {
        reveal(is_draft);
        reveal_strlit("agg");
        lemma_not_put();
    }
    lemma_members(name, draft);
    lemma_agg_plain(j, m.agg, "any"@);
    lemma_copied_settled(s, found, wide, read, y);
    lemma_any_settled(w.env, m, values, turn, v);
    lemma_read_back(w, term, agg.column@, name, row, v, false);
    assert(becomes(w, term, agg.column@, row, v));
}

/// `any`.
#[verifier::spinoff_prover]
pub proof fn lemma_one_any(
    w: World,
    names: Names,
    of: Hunting,
    terms: Seq<Term>,
    k: Knows,
    found: Seq<Value>,
    agg: hunt::Agg,
    y: Part,
    conditions: Seq<Predicate>,
    j: formal::Json,
    m: means::Aggregate,
    set: Seq<(String, Term)>,
    t: Term,
    term: Option<Term>,
    name: Text,
)
    requires
        carries(w, names),
        found_at(w, terms, found),
        agg.gives == Gives::Any(y),
        is_draft(j, name, Agg::Any(t), conditions),
        says_aggregate(j, m),
        conditioned(names, of, terms, conditions, agg.when@),
        fed(names, of, terms, set, t, y, false),
        match term {
            Some(term) => super::order_told::reads_column(term, name),
            None => name == agg.column@,
        },
    ensures
        one_says(w, hunted(ground(w), of), k, agg, found, set, m, term, name),
{
    hide(conditioned);
    hide(fed);
    hide(is_draft);
    hide(comes_to);
    let s = hunted(ground(w), of);
    let draft = Agg::Any(t);
    assert(draft.reads() == Some(t));
    assert(all_set(w, set, Seq::empty()));
    lemma_read_by(
        w,
        names,
        of,
        terms,
        k,
        found,
        agg.when@,
        conditions,
        j,
        name,
        draft,
        m,
        set,
        y,
        false,
        Seq::empty(),
    );
    assert forall|rows: Tuples| #[trigger] all_set(w, set, rows) implies always_gives(
        w,
        m,
        rows,
    ) by {
        lemma_read_by(
            w,
            names,
            of,
            terms,
            k,
            found,
            agg.when@,
            conditions,
            j,
            name,
            draft,
            m,
            set,
            y,
            false,
            rows,
        );
    }
    assert forall|rows: Tuples, members: Seq<int>, row: Record|
        all_set(w, set, rows) && are_rows(members, rows.len()) && #[trigger] gave(
            w,
            m,
            rows,
            members,
            value_at(row, name),
        ) && has_name(row, name) implies comes_to(
        w,
        s,
        k,
        agg,
        found,
        rows,
        members,
        row,
        term,
    ) by {
        lemma_any_row(
            w,
            names,
            of,
            terms,
            k,
            found,
            agg,
            y,
            conditions,
            j,
            m,
            set,
            t,
            term,
            name,
            rows,
            members,
            row,
        );
    }
}

/// Values that are no lists of one stay so in another order.
pub proof fn lemma_turned_settled(values: Seq<Value>, turn: Seq<int>)
    requires
        is_order(turn, values.len()),
        forall|i: int| 0 <= i < values.len() ==> one(#[trigger] values[i]) == values[i],
    ensures
        forall|i: int|
            0 <= i < in_this_turn(values, turn).len() ==> one(
                #[trigger] in_this_turn(values, turn)[i],
            ) == in_this_turn(values, turn)[i],
{
    lemma_turn(values, turn);
    let all = in_this_turn(values, turn);
    assert forall|i: int| 0 <= i < all.len() implies one(#[trigger] all[i]) == all[i] by {
        lemma_same_values(all, values);
        assert(all.contains(all[i]));
        let q = choose|q: int| 0 <= q < values.len() && values[q] == all[i];
        assert(one(values[q]) == values[q]);
    }
}

/// The column, as the term after the node reads it: what the node gave, or `NaN` where that is
/// nothing.
pub proof fn lemma_read_back(
    w: World,
    term: Option<Term>,
    column: Text,
    name: Text,
    row: Record,
    v: Value,
    none_is_nan: bool,
)
    requires
        v == value_at(row, name),
        has_name(row, name),
        one(v) == v,
        match term {
            Some(term) => forall|here: Scope| #[trigger]
                worth(w, term, here, shown(one(cell(here.row, name)), none_is_nan)),
            None => name == column && !none_is_nan,
        },
    ensures
        becomes(w, term, column, row, shown(v, none_is_nan)),
{
    if term is Some {
        lemma_cell_one(row, name);
        assert forall|here: Scope| plain(here) && here.row == row implies #[trigger] worth(
            w,
            term->0,
            here,
            shown(v, none_is_nan),
        ) by {
            assert(worth(w, term->0, here, shown(one(cell(here.row, name)), none_is_nan)));
        }
    }
}

} // verus!
