//! What the aggregates of numbers come to (`sum`, `avg`, `min`, `max`, `pct` and `stddev`): the
//! number, and beside it the count of the texts that make it `NaN`, as `Making::aggregate` and
//! `Making::numeric` draft them, are what [`drafted`] says.
//!
//! Only ghost code: a normal build has none of it.
use opentide_mir::json;
use opentide_s1ql::hunt::{self, Gives};
use opentide_s1ql::reading::{Part, Says};
use opentide_semantics::aggregate::when_empty;
use opentide_semantics::canonical::get;
use opentide_semantics::env::{Env, Scope, Table as Tuples, is_order, taken};
use opentide_semantics::form;
use opentide_semantics::json as formal;
use opentide_semantics::meaning::World;
use opentide_semantics::module as means;
use opentide_semantics::value::{
    Record, Text, Value, holds as has_name, lemma_one_is_settled, one, value_at,
};
use opentide_semantics::words::{Method, OfOne, Over};
use vstd::prelude::*;

use super::super::meaning::{holds, written_number};
use super::Making;
use super::agg_numbers_told::{
    conditioned, counted_above, fed, feeds, given_in, gives_read, is_draft, lemma_cell_one,
    lemma_draft_reads, lemma_drafted_one, lemma_fed_row, lemma_members, lemma_not_put,
    lemma_one_value, lemma_passes_on, lemma_percentile, lemma_read_back, lemma_read_by,
    lemma_same_read, lemma_settled_gives, lemma_turned_settled, lemma_where, one_says, read_values,
    shown, shown_or_text, true_when_of, value_of_part,
};
use super::agg_told::{lemma_gave, reads, rows_read, said_in, values_read};
use super::flows::{
    Hunting, Knows, carries, flow_of, found_at, given_of, hunted, hunting, names_of, nth_name,
    plain,
};
use super::group_told::{
    aggs_named, aggs_say, all_set, always_gives, becomes, but_for, conditions_are, drafted, gave,
    has_set, is_read, own_column, passed, passes_on, pushes, read_off, read_rows, says_agg,
    says_written,
};
use super::groups_told::{lemma_deviation, lemma_mean, lemma_outer, lemma_sum};
use super::lookup_read_told::{
    greatest_alone, lemma_called_worth, lemma_greatest_comes, lemma_plain_functions,
};
use super::meaning::groups::{
    allowed, computed_at, copied_at, gives, has_text, in_this_turn, meets, nan, percentage,
    told_text,
};
use super::meaning::{cell, on, second};
use super::order_told::reads_column;
use super::rows_told::lemma_nth;
use crate::form::{Agg, Aggregate, Predicate, Term, Unknown, Value as _};
use crate::made::nodes::{lemma_agg_percentile, lemma_agg_plain, says_aggregate};
use crate::made::{
    Reads, call_json, dressed, each, lemma_several, open_json, says_function, says_term, several,
    terms_say,
};
use crate::told::groups::are_rows;
use crate::told::plans::{Names, ground};
use crate::told::{true_when, worth};

verus! {

// ---- What is drafted
/// Whether an option is one of two, by one of the profile's open names.
pub open spec fn is_open<T: crate::form::Value>(
    j: formal::Json,
    speaks: Text,
    name: Text,
    a: T,
    b: T,
) -> bool {
    exists|why: Unknown|
        j == open_json(why, formal::Json::List(seq![a.formal(), b.formal()]))
            && #[trigger] why.name() == speaks + seq![':'] + name
}

/// Such an option is the first of the two, or the second where the run has that.
proof fn lemma_taken<T: Reads>(
    j: formal::Json,
    speaks: Text,
    name: Text,
    a: T,
    b: T,
    c: means::Choice<T>,
    e: Env,
)
    requires
        is_open(j, speaks, name, a, b),
        form::option::<T>(j) == Some(c),
        speaks == "powerquery"@,
    ensures
        taken(e, c) == if (e.opened)("powerquery:"@ + name).nth == 1 {
            b
        } else {
            a
        },
{
    let why = choose|why: Unknown|
        j == open_json(why, formal::Json::List(seq![a.formal(), b.formal()]))
            && #[trigger] why.name() == speaks + seq![':'] + name;
    let of = seq![a, b];
    assert(each(of)->List_0 =~= seq![a.formal(), b.formal()]);
    lemma_several(why, of, c);
    reveal_strlit("powerquery");
    reveal_strlit("powerquery:");
    assert(why.name() =~= "powerquery:"@ + name);
}

/// Whether an aggregate of the query computes with its value, or only picks one.
pub open spec fn computes(of: Gives) -> bool {
    !(of is Min || of is Max)
}

/// Whether a draft, the object `j`, is an aggregate of numbers of the query, which reads `t`.
pub open spec fn draws(
    speaks: Text,
    of: Gives,
    x: Part,
    t: Term,
    draft: Agg,
    j: formal::Json,
) -> bool {
    match of {
        Gives::Sum(y) => y == x && draft == Agg::Sum(t),
        Gives::Mean(y) => y == x && draft == Agg::Avg(t),
        Gives::Min(y) => y == x && draft == Agg::Min(t),
        Gives::Max(y) => y == x && draft == Agg::Max(t),
        Gives::Percentile(y, digits) => {
            &&& y == x
            &&& percentage(digits@)
            &&& draft matches Agg::Percentile(v, p, method) && v == t && form::a_number(json(p))
                == written_number(digits@) && is_open(
                method.formal(),
                speaks,
                "percentile-method"@,
                Method::Nearest,
                Method::Linear,
            )
        },
        Gives::Deviation(y) => {
            &&& y == x
            &&& draft matches Agg::Stdev(v, over, _) && v == t && over.formal()
                == Over::Sample.formal()
            &&& get(j, "one"@) matches Some(one) && is_open(
                one,
                speaks,
                "one-value-stdev"@,
                OfOne::Missing,
                OfOne::Zero,
            )
        },
        _ => false,
    }
}

// ---- What the number is
/// The options of the definition's aggregate, as the draft's are read.
proof fn lemma_drawn(
    speaks: Text,
    of: Gives,
    x: Part,
    t: Term,
    name: Text,
    draft: Agg,
    conditions: Seq<Predicate>,
    j: formal::Json,
    a: means::Agg,
    e: Env,
)
    requires
        speaks == "powerquery"@,
        draws(speaks, of, x, t, draft, j),
        is_draft(j, name, draft, conditions),
        form::agg(j) == Some(a),
    ensures
        match of {
            Gives::Sum(_) => a is Sum,
            Gives::Mean(_) => a is Avg,
            Gives::Min(_) => a is Min,
            Gives::Max(_) => a is Max,
            Gives::Percentile(_, digits) => a matches means::Agg::Percentile(p, method) && Some(p)
                == written_number(digits@) && taken(e, method) == if (e.opened)(
                "powerquery:"@ + "percentile-method"@,
            ).nth == 1 {
                Method::Linear
            } else {
                Method::Nearest
            },
            Gives::Deviation(_) => a matches means::Agg::Stdev(over, of_one) && taken(e, over)
                == Over::Sample && (taken(e, of_one) is Zero <==> (e.opened)(
                "powerquery:"@ + "one-value-stdev"@,
            ).nth == 1),
            _ => false,
        },
{
    lemma_members(name, draft);
    lemma_not_put();
    assert(get(j, "agg"@) == Some(formal::Json::Str(draft.says().0)));
    match of {
        Gives::Percentile(_, digits) => {
            let (p, method) = match draft {
                Agg::Percentile(_, p, method) => (p, method),
                _ => arbitrary(),
            };
            assert(get(j, "p"@) == Some(json(p)));
            assert(get(j, "method"@) == Some(method.formal()));
            lemma_agg_percentile(j, a, json(p), method.formal());
            lemma_taken(
                method.formal(),
                speaks,
                "percentile-method"@,
                Method::Nearest,
                Method::Linear,
                a->Percentile_1,
                e,
            );
        },
        Gives::Deviation(_) => {
            let over = match draft {
                Agg::Stdev(_, over, _) => over,
                _ => arbitrary(),
            };
            assert(get(j, "over"@) == Some(over.formal()));
            let one = get(j, "one"@)->0;
            Over::Sample.lemma_reads();
            assert(a matches means::Agg::Stdev(c, d) && form::option::<Over>(over.formal()) == Some(
                c,
            ) && form::option::<OfOne>(one) == Some(d)) by {
                letters!["agg" "count" "distinct" "sum" "avg" "min" "max" "stdev" "variance"];
                reveal(form::agg);
            }
            lemma_taken(
                one,
                speaks,
                "one-value-stdev"@,
                OfOne::Missing,
                OfOne::Zero,
                a->Stdev_1,
                e,
            );
        },
        _ => {
            lemma_agg_plain(j, a, draft.says().0);
        },
    }
}

/// What the meaning says of the number of some rows.
pub open spec fn number_says(
    w: World,
    s: super::meaning::Hunted,
    k: Knows,
    found: Seq<Value>,
    agg: hunt::Agg,
    x: Part,
    rows: Tuples,
    members: Seq<int>,
    v: Value,
) -> bool {
    let wide = flow_of(s, k, rows);
    let read = read_rows(s, agg.when@, found, wide, members);
    let values = read_values(s, found, wide, read, x, computes(agg.gives));
    &&& one(v) == v
    &&& agg.gives is Sum ==> !(v is Str)
    &&& told_text(x, values) ==> gives(s, agg.gives, found, wide, read, nan())
    &&& !told_text(x, values) ==> gives(
        s,
        agg.gives,
        found,
        wide,
        read,
        shown(v, !(agg.gives is Sum)),
    )
}

/// What the number's own draft gives of any rows.
#[verifier::spinoff_prover]
proof fn lemma_number(
    w: World,
    names: Names,
    of: Hunting,
    terms: Seq<Term>,
    k: Knows,
    found: Seq<Value>,
    speaks: Text,
    agg: hunt::Agg,
    x: Part,
    t: Term,
    draft: Agg,
    conditions: Seq<Predicate>,
    j: formal::Json,
    m: means::Aggregate,
    set: Seq<(String, Term)>,
    rows: Tuples,
)
    requires
        carries(w, names),
        found_at(w, terms, found),
        speaks == "powerquery"@,
        draws(speaks, agg.gives, x, t, draft, j),
        is_draft(j, agg.column@, draft, conditions),
        says_aggregate(j, m),
        conditioned(names, of, terms, conditions, agg.when@),
        fed(names, of, terms, set, t, x, computes(agg.gives)),
        all_set(w, set, rows),
    ensures
        m.name == agg.column@,
        m.estimate is None,
        always_gives(w, m, rows),
        forall|members: Seq<int>, v: Value|
            are_rows(members, rows.len()) && #[trigger] gave(w, m, rows, members, v)
                ==> number_says(w, hunted(ground(w), of), k, found, agg, x, rows, members, v),
{
    hide(told_text);
    let s = hunted(ground(w), of);
    let computed = computes(agg.gives);
    assert(draft.reads() == Some(t));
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
        agg.column@,
        draft,
        m,
        set,
        x,
        computed,
        rows,
    );
    lemma_drawn(speaks, agg.gives, x, t, agg.column@, draft, conditions, j, m.agg, w.env);
    assert forall|members: Seq<int>, v: Value|
        are_rows(members, rows.len()) && #[trigger] gave(
            w,
            m,
            rows,
            members,
            v,
        ) implies number_says(w, s, k, found, agg, x, rows, members, v) by {
        let wide = flow_of(s, k, rows);
        let read = read_rows(s, agg.when@, found, wide, members);
        let values = read_values(s, found, wide, read, x, computed);
        assert(gives_read(w, s, k, found, agg.when@, x, computed, rows, members, m, v));
        let turn = choose|turn: Seq<int>| #[trigger] given_in(w.env, m, values, turn, v);
        assert(given_in(w.env, m, values, turn, v));
        assert forall|i: int| 0 <= i < values.len() implies one(#[trigger] values[i])
            == values[i] by {
            if computed {
                lemma_one_is_settled(
                    super::super::meaning::value(on(s, wide.rows[read[i]].cols, found), x),
                );
            } else {
                lemma_one_is_settled(
                    super::super::meaning::kept(on(s, wide.rows[read[i]].cols, found), x),
                );
            }
        }
        lemma_turned_settled(values, turn);
        lemma_settled_gives(w.env, m, in_this_turn(values, turn));
        assert(told_text(x, values) ==> gives(s, agg.gives, found, wide, read, nan())) by {
            reveal(told_text);
        }
        if !told_text(x, values) {
            match agg.gives {
                Gives::Sum(_) => lemma_sum(w.env, m, x, values, turn),
                Gives::Mean(_) => lemma_mean(w.env, m, x, values, turn),
                Gives::Min(_) => lemma_outer(w.env, m, x, values, turn, false),
                Gives::Max(_) => lemma_outer(w.env, m, x, values, turn, true),
                Gives::Percentile(_, digits) => {
                    lemma_percentile(w.env, s, m, x, values, turn, digits@);
                },
                Gives::Deviation(_) => lemma_deviation(w.env, s, m, x, values, turn),
                _ => {},
            }
        }
    }
}

// ---- The count of the texts
/// Whether a term tells where the value of a part is a text: it is worth one there and only there.
/// A list of one text is that text.
pub open spec fn told_by(
    names: Names,
    of: Hunting,
    terms: Seq<Term>,
    set: Seq<(String, Term)>,
    text: Term,
    x: Part,
    computed: bool,
) -> bool {
    forall|w: World, found: Seq<Value>, here: Scope|
        #![trigger found_at(w, terms, found), has_set(w, set, here.row), plain(here)]
        carries(w, names) && found_at(w, terms, found) && plain(here) && has_set(w, set, here.row)
            ==> source_at(
            w,
            text,
            here,
            one(value_of_part(hunted(ground(w), of), x, found, computed)(here.row)),
        )
}

/// The same of one value in one place.
pub open spec fn source_at(w: World, text: Term, here: Scope, v: Value) -> bool {
    exists|u: Value| #[trigger] worth(w, text, here, u) && (u is Str <==> v is Str)
}

/// The value of a field or of a column is no list of one.
pub proof fn lemma_read_settled(
    s: super::meaning::Hunted,
    x: Part,
    found: Seq<Value>,
    computed: bool,
    row: Record,
)
    requires
        x.says is Field || x.says is Column,
        super::super::meaning::kind_of(x) != Some(super::super::kind::Kind::Time),
    ensures
        one(value_of_part(s, x, found, computed)(row)) == value_of_part(s, x, found, computed)(row),
{
    let q = on(s, row, found);
    match x.says {
        Says::Field(name) => {
            lemma_one_is_settled(
                opentide_semantics::value::column(
                    Value::Map(q.row),
                    super::super::meaning::column_of(name@),
                ),
            );
        },
        Says::Column(name, _) => {
            lemma_one_is_settled(opentide_semantics::value::column(Value::Map(q.row), name@));
        },
        _ => {},
    }
}

/// Whether a term is worth what a part of the query is, wherever a command reads it.
pub open spec fn tells_part(
    names: Names,
    of: Hunting,
    terms: Seq<Term>,
    value: Term,
    x: Part,
    computed: bool,
) -> bool {
    forall|w: World, here: Scope, found: Seq<Value>|
        carries(w, names) && plain(here) && #[trigger] found_at(w, terms, found)
            ==> #[trigger] worth(
            w,
            value,
            here,
            value_of_part(hunted(ground(w), of), x, found, computed)(here.row),
        )
}

/// The value of a field or of a column tells by itself whether it is a text.
pub proof fn lemma_told_read(
    names: Names,
    of: Hunting,
    terms: Seq<Term>,
    set: Seq<(String, Term)>,
    value: Term,
    text: Term,
    x: Part,
    computed: bool,
)
    requires
        tells_part(names, of, terms, value, x, computed),
        text.formal() == value.formal(),
        x.says is Field || x.says is Column,
        !super::meaning::groups::is_sure(x),
    ensures
        told_by(names, of, terms, set, text, x, computed),
{
    assert forall|w: World, found: Seq<Value>, here: Scope|
        #![trigger found_at(w, terms, found), has_set(w, set, here.row), plain(here)]
        carries(w, names) && found_at(w, terms, found) && plain(here) && has_set(
            w,
            set,
            here.row,
        ) implies source_at(
        w,
        text,
        here,
        one(value_of_part(hunted(ground(w), of), x, found, computed)(here.row)),
    ) by {
        let s = hunted(ground(w), of);
        let v = value_of_part(s, x, found, computed)(here.row);
        lemma_read_settled(s, x, found, computed, here.row);
        assert(worth(w, value, here, v));
        assert(worth(w, text, here, v));
    }
}

/// So does the column that holds the value: a read of it is no list of one.
pub proof fn lemma_told_set(
    names: Names,
    of: Hunting,
    terms: Seq<Term>,
    set: Seq<(String, Term)>,
    value: Term,
    read: Term,
    text: Term,
    x: Part,
    computed: bool,
    n: nat,
)
    requires
        tells_part(names, of, terms, value, x, computed),
        text.formal() == read.formal(),
        set.len() == 1,
        set[0].1 == value,
        set[0].0@ == nth_name("$value"@, n),
        reads_column(read, nth_name("$value"@, n)),
    ensures
        told_by(names, of, terms, set, text, x, computed),
{
    let column = nth_name("$value"@, n);
    assert forall|w: World, found: Seq<Value>, here: Scope|
        #![trigger found_at(w, terms, found), has_set(w, set, here.row), plain(here)]
        carries(w, names) && found_at(w, terms, found) && plain(here) && has_set(
            w,
            set,
            here.row,
        ) implies source_at(
        w,
        text,
        here,
        one(value_of_part(hunted(ground(w), of), x, found, computed)(here.row)),
    ) by {
        let g = value_of_part(hunted(ground(w), of), x, found, computed)(here.row);
        let row = here.row;
        let there = Scope {
            row,
            of: Map::empty(),
            params: Map::empty(),
            elements: Map::empty(),
            site: arbitrary(),
        };
        assert(plain(there));
        assert(is_read(set[0].1));
        assert(worth(w, set[0].1, there, value_at(row, set[0].0@)));
        assert(there.row == row);
        assert(worth(
            w,
            value,
            there,
            value_of_part(hunted(ground(w), of), x, found, computed)(there.row),
        ));
        lemma_fed_row(w, value, row, n, g);
        lemma_one_is_settled(cell(row, column));
        let u = one(cell(row, column));
        assert(worth(w, read, here, u));
        assert(worth(w, text, here, u));
    }
}

/// And so does the greatest of the value alone: that of a list of one is what the list holds.
pub proof fn lemma_told_greatest(
    names: Names,
    of: Hunting,
    terms: Seq<Term>,
    set: Seq<(String, Term)>,
    value: Term,
    again: Term,
    made: Term,
    text: Term,
    x: Part,
    computed: bool,
)
    requires
        tells_part(names, of, terms, value, x, computed),
        again.formal() == value.formal(),
        dressed(text.formal(), made.formal()),
        made.formal() == call_json("greatest"@, each(seq![again])),
        forall|y: means::Term| #[trigger]
            says_term(made.formal(), y) ==> (y matches means::Term::Call(g, xs, false) && terms_say(
                each(seq![again]),
                xs,
            ) && says_function(made.formal(), g)),
    ensures
        told_by(names, of, terms, set, text, x, computed),
{
    assert forall|w: World, found: Seq<Value>, here: Scope|
        #![trigger found_at(w, terms, found), has_set(w, set, here.row), plain(here)]
        carries(w, names) && found_at(w, terms, found) && plain(here) && has_set(
            w,
            set,
            here.row,
        ) implies source_at(
        w,
        text,
        here,
        one(value_of_part(hunted(ground(w), of), x, found, computed)(here.row)),
    ) by {
        let v = value_of_part(hunted(ground(w), of), x, found, computed)(here.row);
        assert(worth(w, value, here, v));
        assert(worth(w, again, here, v));
        assert forall|y: means::Term| #[trigger] says_term(made.formal(), y) implies (
        y matches means::Term::Call(g, xs, false) && terms_say(each(seq![again]), xs) && g
            == means::Function::Greatest) by {
            lemma_plain_functions(each(seq![again]), y->Call_0);
        }
        lemma_greatest_comes(w.env, v);
        lemma_called_worth(
            w,
            text,
            made,
            seq![again],
            means::Function::Greatest,
            here,
            seq![v],
            greatest_alone(v),
        );
        assert(source_at(w, text, here, one(v)));
    }
}

/// A filter by two conditions leaves something where one of what the first leaves meets the other.
pub proof fn lemma_some_left(
    of: Seq<int>,
    a: spec_fn(int) -> bool,
    b: spec_fn(int) -> bool,
    both: spec_fn(int) -> bool,
)
    requires
        forall|i: int| #[trigger] of.contains(i) ==> both(i) == (a(i) && b(i)),
    ensures
        of.filter(both).len() > 0 <==> exists|q: int|
            0 <= q < of.filter(a).len() && b(#[trigger] of.filter(a)[q]),
{
    let (few, some) = (of.filter(both), of.filter(a));
    if few.len() > 0 {
        let i = few[0];
        assert(few.contains(i));
        of.lemma_filter_contains_rev(both, i);
        of.lemma_filter_pred(both, 0);
        let p = choose|p: int| 0 <= p < of.len() && of[p] == i;
        of.lemma_filter_contains(a, p);
        let q = choose|q: int| 0 <= q < some.len() && some[q] == i;
        assert(b(some[q]));
    }
    if exists|q: int| 0 <= q < some.len() && b(#[trigger] some[q]) {
        let q = choose|q: int| 0 <= q < some.len() && b(#[trigger] some[q]);
        let i = some[q];
        assert(some.contains(i));
        of.lemma_filter_contains_rev(a, i);
        of.lemma_filter_pred(a, q);
        let p = choose|p: int| 0 <= p < of.len() && of[p] == i;
        of.lemma_filter_contains(both, p);
    }
}

/// The count beside the number is above 0 where one of the values that it reads is a text.
#[verifier::spinoff_prover]
proof fn lemma_texts(
    w: World,
    names: Names,
    of: Hunting,
    terms: Seq<Term>,
    k: Knows,
    found: Seq<Value>,
    when: Seq<Part>,
    x: Part,
    computed: bool,
    text: Term,
    p: Predicate,
    name: Text,
    conditions: Seq<Predicate>,
    j: formal::Json,
    m: means::Aggregate,
    set: Seq<(String, Term)>,
    rows: Tuples,
)
    requires
        carries(w, names),
        found_at(w, terms, found),
        is_draft(j, name, Agg::Rows, conditions.push(p)),
        says_aggregate(j, m),
        conditioned(names, of, terms, conditions, when),
        told_by(names, of, terms, set, text, x, computed),
        super::agg_numbers_told::tells_text(p, text),
        all_set(w, set, rows),
    ensures
        m.name == name,
        always_gives(w, m, rows),
        forall|members: Seq<int>, v: Value|
            are_rows(members, rows.len()) && #[trigger] gave(w, m, rows, members, v) ==> v is Int
                && v->Int_0 >= 0 && (v->Int_0 > 0 <==> has_text(
                read_values(
                    hunted(ground(w), of),
                    found,
                    flow_of(hunted(ground(w), of), k, rows),
                    read_rows(
                        hunted(ground(w), of),
                        when,
                        found,
                        flow_of(hunted(ground(w), of), k, rows),
                        members,
                    ),
                    x,
                    computed,
                ),
            )),
{
    let s = hunted(ground(w), of);
    let all = conditions.push(p);
    lemma_draft_reads(j, name, Agg::Rows, all, m);
    lemma_agg_plain(j, m.agg, "count"@);
    let value = value_of_part(s, x, found, computed);
    let good = |row: Record| has_set(w, set, row);
    let met = |row: Record| meets(s, when, found, row);
    let is_text = |row: Record| one(value(row)) is Str;
    let only = |row: Record| met(row) && is_text(row);
    let hold = |i: int, row: Record|
        if i < when.len() {
            holds(on(s, row, found), when[i], false)
        } else {
            is_text(row)
        };
    assert forall|i: int, here: Scope|
        0 <= i < all.len() && plain(here) && good(here.row) implies #[trigger] true_when(
        w,
        all[i],
        here,
        hold(i, here.row),
    ) by {
        if i < when.len() {
            assert(all[i] == conditions[i]);
            assert(true_when_of(w, conditions[i], here, found, of, when[i]));
        } else {
            assert(source_at(w, text, here, one(value(here.row))));
            let u = choose|u: Value| #[trigger]
                worth(w, text, here, u) && (u is Str <==> one(value(here.row)) is Str);
            assert(true_when(w, p, here, u is Str));
        }
    }
    assert forall|row: Record| #[trigger]
        only(row) <==> forall|i: int| 0 <= i < all.len() ==> #[trigger] hold(i, row) by {
        if only(row) {
            assert forall|i: int| 0 <= i < all.len() implies #[trigger] hold(i, row) by {
                if i < when.len() {
                    assert(holds(on(s, row, found), when[i], false));
                }
            }
        }
        if forall|i: int| 0 <= i < all.len() ==> #[trigger] hold(i, row) {
            assert(hold(when.len() as int, row));
            assert forall|c: int| 0 <= c < when.len() implies holds(
                on(s, row, found),
                #[trigger] when[c],
                false,
            ) by {
                assert(hold(c, row));
            }
        }
    }
    lemma_where(w, j, all, m, hold, good, only);
    let none = |row: Record| Value::Missing;
    assert(reads(w, m, none, only, good));
    assert forall|i: int| 0 <= i < rows.len() implies good(#[trigger] rows[i].row) by {
        assert(has_set(w, set, rows[i].row));
    }
    lemma_gave(w, m, rows, none, only, good);
    assert forall|members: Seq<int>, v: Value|
        are_rows(members, rows.len()) && #[trigger] gave(w, m, rows, members, v) implies v is Int
        && v->Int_0 >= 0 && (v->Int_0 > 0 <==> has_text(
        read_values(
            s,
            found,
            flow_of(s, k, rows),
            read_rows(s, when, found, flow_of(s, k, rows), members),
            x,
            computed,
        ),
    )) by {
        let wide = flow_of(s, k, rows);
        let counted = rows_read(rows, members, only);
        let mine = values_read(rows, counted, none);
        let (turn, exact) = choose|turn: Seq<int>, exact: Value| #[trigger]
            said_in(w.env, m, mine, turn, exact) && (v == exact || (m.estimate is Some && exists|
                site: opentide_semantics::env::Site,
            | #[trigger]
                (w.env.estimates)(site, exact) == v));
        assert(said_in(w.env, m, mine, turn, v));
        assert(v == Value::Int(counted.len() as int));
        lemma_same_read(s, k, when, found, rows, members, met);
        let read = read_rows(s, when, found, wide, members);
        let values = read_values(s, found, wide, read, x, computed);
        let a = |i: int| met(rows[i].row);
        let b = |i: int| is_text(rows[i].row);
        let both = |i: int| only(rows[i].row);
        assert(read == members.filter(a));
        assert(counted == members.filter(both));
        lemma_some_left(members, a, b, both);
        assert forall|q: int| 0 <= q < read.len() implies (#[trigger] values[q] is Str <==> b(
            read[q],
        )) by {
            assert(read[q] == rows_read(rows, members, met)[q]);
            assert(wide.rows[read[q]].cols == rows[read[q]].row);
        }
        if exists|q: int| 0 <= q < read.len() && b(#[trigger] read[q]) {
            let q = choose|q: int| 0 <= q < read.len() && b(#[trigger] read[q]);
            assert(values[q] is Str);
        }
        if has_text(values) {
            let q = choose|q: int| 0 <= q < values.len() && (#[trigger] values[q]) is Str;
            assert(b(read[q]));
        }
    }
}

// ---- The two together
/// The number alone: no value can be a text.
#[verifier::spinoff_prover]
pub proof fn lemma_drafted_sure(
    names: Names,
    of: Hunting,
    terms: Seq<Term>,
    k: Knows,
    speaks: Text,
    agg: hunt::Agg,
    n: nat,
    x: Part,
    t: Term,
    draft: Agg,
    conditions: Seq<Predicate>,
    set: Seq<(String, Term)>,
    aggs: Seq<Aggregate>,
    term: Option<Term>,
)
    requires
        names.given == given_of(speaks),
        super::meaning::groups::is_sure(x),
        set.len() <= 1,
        set.len() == 1 ==> set[0].0@ == nth_name("$value"@, n) && says_written(
            names,
            of,
            terms,
            set[0].1,
        ),
        aggs.len() == 1,
        draws(speaks, agg.gives, x, t, draft, aggs[0].formal()),
        is_draft(aggs[0].formal(), agg.column@, draft, conditions),
        conditioned(names, of, terms, conditions, agg.when@),
        fed(names, of, terms, set, t, x, computes(agg.gives)),
        term is None == agg.gives is Sum,
        term matches Some(r) ==> forall|w: World, here: Scope| #[trigger]
            worth(w, r, here, shown(one(cell(here.row, agg.column@)), true)),
    ensures
        drafted(names, of, terms, k, agg, n, set, aggs, term),
{
    hide(number_says);
    let name = agg.column@;
    let none_is_nan = !(agg.gives is Sum);
    assert forall|w: World, found: Seq<Value>, m: means::Aggregate|
        carries(w, names) && found_at(w, terms, found) && says_aggregate(
            aggs[0].formal(),
            m,
        ) implies #[trigger] one_says(
        w,
        hunted(ground(w), of),
        k,
        agg,
        found,
        set,
        m,
        term,
        name,
    ) by {
        let s = hunted(ground(w), of);
        assert((names.given)(ground(w)));
        assert forall|rows: Tuples| #[trigger] all_set(w, set, rows) implies always_gives(
            w,
            m,
            rows,
        ) && (forall|members: Seq<int>, v: Value|
            are_rows(members, rows.len()) && #[trigger] gave(w, m, rows, members, v)
                ==> number_says(w, s, k, found, agg, x, rows, members, v)) by {
            lemma_number(
                w,
                names,
                of,
                terms,
                k,
                found,
                speaks,
                agg,
                x,
                t,
                draft,
                conditions,
                aggs[0].formal(),
                m,
                set,
                rows,
            );
        }
        assert(all_set(w, set, Seq::empty()));
        lemma_number(
            w,
            names,
            of,
            terms,
            k,
            found,
            speaks,
            agg,
            x,
            t,
            draft,
            conditions,
            aggs[0].formal(),
            m,
            set,
            Seq::empty(),
        );
        assert forall|rows: Tuples, members: Seq<int>, row: Record|
            all_set(w, set, rows) && are_rows(members, rows.len()) && #[trigger] gave(
                w,
                m,
                rows,
                members,
                value_at(row, name),
            ) && has_name(row, name) implies super::agg_numbers_told::comes_to(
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
            let v = value_at(row, name);
            assert(number_says(w, s, k, found, agg, x, rows, members, v));
            reveal(number_says);
            lemma_read_back(w, term, name, name, row, v, none_is_nan);
            assert(becomes(w, term, name, row, shown(v, none_is_nan)));
        }
        if agg.gives is Sum {
            lemma_passes_on(w, set, seq![m], name);
            assert forall|rows: Tuples, members: Seq<int>, v: Value|
                all_set(w, set, rows) && are_rows(members, rows.len()) && #[trigger] gave(
                    w,
                    m,
                    rows,
                    members,
                    v,
                ) implies !(one(v) is Str) by {
                assert(number_says(w, s, k, found, agg, x, rows, members, v));
                reveal(number_says);
            }
        }
    }
    super::agg_numbers_told::lemma_draft_exact(aggs[0].formal(), name, draft, conditions);
    assert(super::group_told::is_allowed(k, agg)) by {
        reveal(draws);
    }
    lemma_drafted_one(names, of, terms, k, agg, n, set, aggs, term, name);
}

/// What the term after the node is worth, by the count of the texts.
pub open spec fn chooses(term: Term, text: Text, column: Text, none_is_nan: bool) -> bool {
    forall|w: World, here: Scope|
        #![trigger worth(w, term, here, shown_or_text(
            one(cell(here.row, text)),
            one(cell(here.row, column)),
            none_is_nan,
        ))]
        one(cell(here.row, text)) is Int && one(cell(here.row, text))->Int_0 >= 0 ==> worth(
            w,
            term,
            here,
            shown_or_text(one(cell(here.row, text)), one(cell(here.row, column)), none_is_nan),
        )
}

/// What that term makes of a row that holds both columns.
proof fn lemma_chosen(
    w: World,
    term: Term,
    text: Text,
    column: Text,
    none_is_nan: bool,
    row: Record,
)
    requires
        chooses(term, text, column, none_is_nan),
        has_name(row, text),
        has_name(row, column),
        value_at(row, text) is Int,
        value_at(row, text)->Int_0 >= 0,
    ensures
        becomes(
            w,
            Some(term),
            column,
            row,
            shown_or_text(value_at(row, text), one(value_at(row, column)), none_is_nan),
        ),
{
    lemma_cell_one(row, text);
    lemma_cell_one(row, column);
    let v = shown_or_text(value_at(row, text), one(value_at(row, column)), none_is_nan);
    assert forall|here: Scope| plain(here) && here.row == row implies #[trigger] worth(
        w,
        term,
        here,
        v,
    ) by {
        assert(worth(
            w,
            term,
            here,
            shown_or_text(one(cell(here.row, text)), one(cell(here.row, column)), none_is_nan),
        ));
    }
}

/// The number and the count of the texts, and the term that chooses between it and `NaN`.
#[verifier::spinoff_prover]
pub proof fn lemma_drafted_unsure(
    names: Names,
    of: Hunting,
    terms: Seq<Term>,
    k: Knows,
    speaks: Text,
    agg: hunt::Agg,
    n: nat,
    x: Part,
    t: Term,
    text: Term,
    p: Predicate,
    draft: Agg,
    conditions: Seq<Predicate>,
    again: Seq<Predicate>,
    set: Seq<(String, Term)>,
    aggs: Seq<Aggregate>,
    term: Term,
)
    requires
        names.given == given_of(speaks),
        !super::meaning::groups::is_sure(x),
        agg.column@ != nth_name("$text"@, n),
        set.len() <= 1,
        set.len() == 1 ==> set[0].0@ == nth_name("$value"@, n) && says_written(
            names,
            of,
            terms,
            set[0].1,
        ),
        aggs.len() == 2,
        draws(speaks, agg.gives, x, t, draft, aggs[0].formal()),
        is_draft(aggs[0].formal(), agg.column@, draft, conditions),
        is_draft(aggs[1].formal(), nth_name("$text"@, n), Agg::Rows, again.push(p)),
        conditioned(names, of, terms, conditions, agg.when@),
        conditioned(names, of, terms, again, agg.when@),
        fed(names, of, terms, set, t, x, computes(agg.gives)),
        told_by(names, of, terms, set, text, x, computes(agg.gives)),
        super::agg_numbers_told::tells_text(p, text),
        chooses(term, nth_name("$text"@, n), agg.column@, !(agg.gives is Sum)),
    ensures
        drafted(names, of, terms, k, agg, n, set, aggs, Some(term)),
{
    hide(number_says);
    hide(has_text);
    hide(draws);
    hide(is_draft);
    hide(conditioned);
    hide(fed);
    hide(told_by);
    hide(chooses);
    hide(shown_or_text);
    let (name, count) = (agg.column@, nth_name("$text"@, n));
    let none_is_nan = !(agg.gives is Sum);
    let computed = computes(agg.gives);
    assert(agg.gives is Count ==> false) by {
        reveal(draws);
    }
    assert(draft is Sum || draft is Avg || draft is Min || draft is Max || draft is Stdev
        || draft is Percentile) by {
        reveal(draws);
    }
    super::agg_numbers_told::lemma_draft_exact(aggs[0].formal(), name, draft, conditions);
    assert(super::group_told::is_allowed(k, agg)) by {
        reveal(draws);
    }
    assert forall|w: World, found: Seq<Value>, ms: Seq<means::Aggregate>|
        #![trigger found_at(w, terms, found), aggs_say(aggs, ms)]
        carries(w, names) && found_at(w, terms, found) && aggs_say(aggs, ms) implies {
        &&& forall|i: int| 0 <= i < ms.len() ==> own_column(n, name, #[trigger] ms[i].name)
        &&& aggs_named(ms).no_duplicates()
        &&& says_agg(w, hunted(ground(w), of), k, agg, found, set, ms, Some(term))
        &&& agg.gives is Sum ==> {
            &&& ms[0].name == name
            &&& ms[0].estimate is None
            &&& passes_on(w, set, ms, Some(term), name)
            &&& forall|rows: Tuples, members: Seq<int>, v: Value|
                all_set(w, set, rows) && are_rows(members, rows.len()) && #[trigger] gave(
                    w,
                    ms[0],
                    rows,
                    members,
                    v,
                ) ==> !(one(v) is Str)
        }
    } by {
        let s = hunted(ground(w), of);
        assert((names.given)(ground(w)));
        let (number, texts) = (ms[0], ms[1]);
        assert(says_aggregate(aggs[0].formal(), ms[0]) && says_aggregate(aggs[1].formal(), ms[1]));
        let told = |rows: Tuples, members: Seq<int>|
            has_text(
                read_values(
                    s,
                    found,
                    flow_of(s, k, rows),
                    read_rows(s, agg.when@, found, flow_of(s, k, rows), members),
                    x,
                    computed,
                ),
            );
        assert forall|rows: Tuples| #[trigger] all_set(w, set, rows) implies {
            &&& always_gives(w, number, rows)
            &&& always_gives(w, texts, rows)
            &&& forall|members: Seq<int>, v: Value|
                are_rows(members, rows.len()) && #[trigger] gave(w, number, rows, members, v)
                    ==> number_says(w, s, k, found, agg, x, rows, members, v)
            &&& forall|members: Seq<int>, v: Value|
                are_rows(members, rows.len()) && #[trigger] gave(w, texts, rows, members, v)
                    ==> v is Int && v->Int_0 >= 0 && (v->Int_0 > 0 <==> told(rows, members))
        } by {
            lemma_number(
                w,
                names,
                of,
                terms,
                k,
                found,
                speaks,
                agg,
                x,
                t,
                draft,
                conditions,
                aggs[0].formal(),
                number,
                set,
                rows,
            );
            lemma_texts(
                w,
                names,
                of,
                terms,
                k,
                found,
                agg.when@,
                x,
                computed,
                text,
                p,
                count,
                again,
                aggs[1].formal(),
                texts,
                set,
                rows,
            );
        }
        assert(all_set(w, set, Seq::empty()));
        lemma_number(
            w,
            names,
            of,
            terms,
            k,
            found,
            speaks,
            agg,
            x,
            t,
            draft,
            conditions,
            aggs[0].formal(),
            number,
            set,
            Seq::empty(),
        );
        lemma_texts(
            w,
            names,
            of,
            terms,
            k,
            found,
            agg.when@,
            x,
            computed,
            text,
            p,
            count,
            again,
            aggs[1].formal(),
            texts,
            set,
            Seq::empty(),
        );
        let named = aggs_named(ms);
        assert(named.len() == 2 && named[0] == name && named[1] == count);
        assert forall|rows: Tuples, i: int|
            0 <= i < ms.len() && all_set(w, set, rows) implies #[trigger] always_gives(
            w,
            ms[i],
            rows,
        ) by {
            assert(i == 0 || i == 1);
        }
        assert forall|rows: Tuples, members: Seq<int>, row: Record| #[trigger]
            read_off(w, set, ms, rows, members, row) implies exists|v: Value| #[trigger]
            becomes(w, Some(term), name, row, v) && (allowed(flow_of(s, k, rows), agg) ==> gives(
                s,
                agg.gives,
                found,
                flow_of(s, k, rows),
                read_rows(s, agg.when@, found, flow_of(s, k, rows), members),
                v,
            )) by {
            let (v, c) = (value_at(row, name), value_at(row, count));
            assert(gave(w, ms[0], rows, members, value_at(row, ms[0].name)));
            assert(gave(w, ms[1], rows, members, value_at(row, ms[1].name)));
            assert(number_says(w, s, k, found, agg, x, rows, members, v));
            assert(c->Int_0 > 0 <==> told(rows, members));
            lemma_chosen(w, term, count, name, none_is_nan, row);
            reveal(number_says);
            reveal(shown_or_text);
            assert(allowed(flow_of(s, k, rows), agg));
            let r = shown_or_text(c, one(v), none_is_nan);
            assert(becomes(w, Some(term), name, row, r));
        }
        if agg.gives is Sum {
            assert forall|rows: Tuples, members: Seq<int>, a: Record, b: Record|
                #![trigger read_off(w, set, ms, rows, members, a), but_for(a, b, name)]
                read_off(w, set, ms, rows, members, a) && but_for(a, b, name) implies exists|
                none: bool,
            | #[trigger]
                passed(w, Some(term), name, a, none) && passed(w, Some(term), name, b, none) by {
                assert(gave(w, ms[1], rows, members, value_at(a, ms[1].name)));
                let c = value_at(a, count);
                assert(value_at(b, count) == c);
                lemma_chosen(w, term, count, name, none_is_nan, a);
                lemma_chosen(w, term, count, name, none_is_nan, b);
                reveal(shown_or_text);
                let none = counted_above(c);
                assert(passed(w, Some(term), name, a, none));
                assert(passed(w, Some(term), name, b, none));
            }
            assert forall|rows: Tuples, members: Seq<int>, v: Value|
                all_set(w, set, rows) && are_rows(members, rows.len()) && #[trigger] gave(
                    w,
                    ms[0],
                    rows,
                    members,
                    v,
                ) implies !(one(v) is Str) by {
                assert(number_says(w, s, k, found, agg, x, rows, members, v));
                reveal(number_says);
            }
        }
    }
}

// ---- What the lowering puts
/// Whether an aggregate of the query is one of numbers.
pub open spec fn computes_numbers(of: Gives) -> bool {
    of is Sum || of is Mean || of is Min || of is Max || of is Percentile || of is Deviation
}

/// Whether it reads just this.
pub open spec fn reads_part(of: Gives, x: Part) -> bool {
    match of {
        Gives::Sum(y)
        | Gives::Mean(y)
        | Gives::Min(y)
        | Gives::Max(y)
        | Gives::Percentile(y, _)
        | Gives::Deviation(y) => y == x,
        _ => false,
    }
}

/// Whether what it gives is this aggregate of the module, whose value of one number is not said
/// yet.
pub open spec fn reckons(speaks: Text, of: Gives, t: Term, draft: Agg) -> bool {
    match of {
        Gives::Sum(_) => draft == Agg::Sum(t),
        Gives::Mean(_) => draft == Agg::Avg(t),
        Gives::Min(_) => draft == Agg::Min(t),
        Gives::Max(_) => draft == Agg::Max(t),
        Gives::Percentile(_, digits) => {
            &&& percentage(digits@)
            &&& draft matches Agg::Percentile(v, p, method) && v == t && form::a_number(json(p))
                == written_number(digits@) && is_open(
                method.formal(),
                speaks,
                "percentile-method"@,
                Method::Nearest,
                Method::Linear,
            )
        },
        Gives::Deviation(_) => draft matches Agg::Stdev(v, over, _) && v == t && over.formal()
            == Over::Sample.formal(),
        _ => false,
    }
}

/// Whether nothing is set before the node for the aggregate at `n`, or one column that holds a part
/// of the query.
pub open spec fn set_once(
    names: Names,
    of: Hunting,
    terms: Seq<Term>,
    n: nat,
    set: Seq<(String, Term)>,
) -> bool {
    &&& set.len() <= 1
    &&& set.len() == 1 ==> set[0].0@ == nth_name("$value"@, n) && says_written(
        names,
        of,
        terms,
        set[0].1,
    )
}

/// A term of what is computed with is the value of a part.
proof fn lemma_part_computed(names: Names, of: Hunting, terms: Seq<Term>, value: Term, x: Part)
    requires
        super::flows::reads_written(x),
        tells_part(names, of, terms, value, x, true),
    ensures
        says_written(names, of, terms, value),
{
    assert forall|w: World, here: Scope, found: Seq<Value>|
        carries(w, names) && plain(here) && #[trigger] found_at(
            w,
            terms,
            found,
        ) implies #[trigger] worth(
        w,
        value,
        here,
        super::super::meaning::value(on(hunted(ground(w), of), here.row, found), x),
    ) by {
        assert(worth(
            w,
            value,
            here,
            value_of_part(hunted(ground(w), of), x, found, true)(here.row),
        ));
    }
    assert(super::group_told::is_computed(names, of, terms, value, x));
}

/// And so is one of what is only copied.
proof fn lemma_part_kept(names: Names, of: Hunting, terms: Seq<Term>, value: Term, x: Part)
    requires
        super::flows::reads_written(x),
        tells_part(names, of, terms, value, x, false),
    ensures
        says_written(names, of, terms, value),
{
    assert forall|w: World, here: Scope, found: Seq<Value>|
        carries(w, names) && plain(here) && #[trigger] found_at(
            w,
            terms,
            found,
        ) implies #[trigger] worth(
        w,
        value,
        here,
        super::super::meaning::kept(on(hunted(ground(w), of), here.row, found), x),
    ) by {
        assert(worth(
            w,
            value,
            here,
            value_of_part(hunted(ground(w), of), x, found, false)(here.row),
        ));
    }
    assert(super::group_told::is_kept(names, of, terms, value, x));
}

/// What `once` sets is so.
pub(in crate::s1ql) proof fn lemma_set_once(
    names: Names,
    of: Hunting,
    terms: Seq<Term>,
    n: nat,
    set: Seq<(String, Term)>,
    value: Term,
    x: Part,
    computed: bool,
)
    requires
        super::flows::reads_written(x),
        tells_part(names, of, terms, value, x, computed),
        set.len() <= 1,
        set.len() == 1 ==> set[0].0@ == nth_name("$value"@, n) && set[0].1 == value,
    ensures
        set_once(names, of, terms, n, set),
{
    if set.len() == 1 {
        if computed {
            lemma_part_computed(names, of, terms, value, x);
        } else {
            lemma_part_kept(names, of, terms, value, x);
        }
    }
}

/// The aggregate with its place and what one value gives is what is drafted.
pub(in crate::s1ql) proof fn lemma_reckons(
    speaks: Text,
    of: Gives,
    x: Part,
    t: Term,
    draft: Agg,
    whole: formal::Json,
    j: formal::Json,
)
    requires
        reads_part(of, x),
        reckons(speaks, of, t, draft),
        dressed(j, whole),
        of is Deviation ==> (get(whole, "one"@) matches Some(one) && is_open(
            one,
            speaks,
            "one-value-stdev"@,
            OfOne::Missing,
            OfOne::Zero,
        )),
    ensures
        draws(speaks, of, x, t, draft, j),
{
    if of is Deviation {
        reveal_strlit("one");
        reveal_strlit("at");
        reveal_strlit("via");
        reveal_strlit("written");
        assert("one"@.len() == 3 && "via"@.len() == 3 && "one"@[0] == 'o' && "via"@[0] == 'v');
        assert("at"@.len() == 2 && "written"@.len() == 7);
        assert(get(j, "one"@) == get(whole, "one"@));
    }
}

/// The conditions of an aggregate, as the lemmas of the drafts take them.
proof fn lemma_conditioned(
    me: Making<'_, '_>,
    terms: Seq<Term>,
    conditions: Seq<Predicate>,
    again: Seq<Predicate>,
    when: Seq<Part>,
)
    requires
        conditions_are(me, terms, conditions, when),
        again.len() == conditions.len(),
        forall|c: int|
            0 <= c < again.len() ==> (#[trigger] again[c]).formal() == conditions[c].formal(),
    ensures
        conditioned(names_of(me), hunting(me), terms, again, when),
{
    assert forall|w: World, found: Seq<Value>, i: int, here: Scope|
        carries(w, names_of(me)) && found_at(w, terms, found) && 0 <= i < again.len() && plain(
            here,
        ) implies #[trigger] true_when_of(w, again[i], here, found, hunting(me), when[i]) by {
        assert(super::flows::meets(me, terms, conditions[i], when[i], false));
        assert(again[i].formal() == conditions[i].formal());
        assert(true_when(
            w,
            conditions[i],
            here,
            holds(on(hunted(ground(w), hunting(me)), here.row, found), when[i], false),
        ));
    }
}

/// The count that `count()` puts.
pub(in crate::s1ql) proof fn lemma_pushes_rows(
    me: Making<'_, '_>,
    terms: Seq<Term>,
    k: Knows,
    agg: hunt::Agg,
    n: nat,
    conditions: Seq<Predicate>,
    before: Seq<Aggregate>,
    after: Seq<Aggregate>,
)
    requires
        agg.gives is Count,
        conditions_are(me, terms, conditions, agg.when@),
        after.len() == before.len() + 1,
        after.take(before.len() as int) == before,
        is_draft(after.last().formal(), agg.column@, Agg::Rows, conditions),
    ensures
        pushes(me, terms, k, agg, n, Seq::empty(), before, after, None),
{
    let (names, of) = (names_of(me), hunting(me));
    let tail = after.skip(before.len() as int);
    assert(tail =~= seq![after.last()]);
    lemma_conditioned(me, terms, conditions, conditions, agg.when@);
    assert forall|w: World, found: Seq<Value>, m: means::Aggregate|
        carries(w, names) && found_at(w, terms, found) && says_aggregate(
            tail[0].formal(),
            m,
        ) implies #[trigger] one_says(
        w,
        hunted(ground(w), of),
        k,
        agg,
        found,
        Seq::empty(),
        m,
        None,
        agg.column@,
    ) by {
        super::agg_numbers_told::lemma_one_count(
            w,
            names,
            of,
            terms,
            k,
            found,
            agg,
            conditions,
            tail[0].formal(),
            m,
        );
    }
    super::agg_numbers_told::lemma_draft_exact(
        tail[0].formal(),
        agg.column@,
        Agg::Rows,
        conditions,
    );
    lemma_drafted_one(names, of, terms, k, agg, n, Seq::empty(), tail, None, agg.column@);
}

/// The pick that `any(x)` puts.
pub(in crate::s1ql) proof fn lemma_pushes_any(
    me: Making<'_, '_>,
    terms: Seq<Term>,
    k: Knows,
    agg: hunt::Agg,
    n: nat,
    x: Part,
    t: Term,
    conditions: Seq<Predicate>,
    before: Seq<Aggregate>,
    after: Seq<Aggregate>,
)
    requires
        agg.gives == Gives::Any(x),
        conditions_are(me, terms, conditions, agg.when@),
        super::flows::gives_kept(me, terms, t, x),
        after.len() == before.len() + 1,
        after.take(before.len() as int) == before,
        is_draft(after.last().formal(), agg.column@, Agg::Any(t), conditions),
    ensures
        pushes(me, terms, k, agg, n, Seq::empty(), before, after, None),
{
    let (names, of) = (names_of(me), hunting(me));
    let set = Seq::<(String, Term)>::empty();
    let tail = after.skip(before.len() as int);
    assert(tail =~= seq![after.last()]);
    lemma_conditioned(me, terms, conditions, conditions, agg.when@);
    assert(tells_part(names, of, terms, t, x, false));
    super::agg_numbers_told::lemma_fed(names, of, terms, set, t, t, x, false, n);
    assert forall|w: World, found: Seq<Value>, m: means::Aggregate|
        carries(w, names) && found_at(w, terms, found) && says_aggregate(
            tail[0].formal(),
            m,
        ) implies #[trigger] one_says(
        w,
        hunted(ground(w), of),
        k,
        agg,
        found,
        set,
        m,
        None,
        agg.column@,
    ) by {
        super::agg_numbers_told::lemma_one_any(
            w,
            names,
            of,
            terms,
            k,
            found,
            agg,
            x,
            conditions,
            tail[0].formal(),
            m,
            set,
            t,
            None,
            agg.column@,
        );
    }
    lemma_drafted_one(names, of, terms, k, agg, n, set, tail, None, agg.column@);
}

/// The aggregates of a number, and the term after them, are what [`drafted`] says.
#[verifier::spinoff_prover]
pub(in crate::s1ql) proof fn lemma_pushes_reckoned(
    me: Making<'_, '_>,
    terms: Seq<Term>,
    k: Knows,
    agg: hunt::Agg,
    n: nat,
    x: Part,
    t: Term,
    text: Term,
    draft: Agg,
    conditions: Seq<Predicate>,
    again: Seq<Predicate>,
    set: Seq<(String, Term)>,
    before: Seq<Aggregate>,
    first: Seq<Aggregate>,
    after: Seq<Aggregate>,
    sure: bool,
    r: Option<Term>,
)
    requires
        super::flows::is_plain(agg.column@) || super::flows::starts(agg.column@, "$agg"@),
        conditions_are(me, terms, conditions, agg.when@),
        again.len() == conditions.len(),
        forall|c: int|
            0 <= c < again.len() ==> (#[trigger] again[c]).formal() == conditions[c].formal(),
        set_once(names_of(me), hunting(me), terms, n, set),
        fed(names_of(me), hunting(me), terms, set, t, x, computes(agg.gives)),
        sure == super::meaning::groups::is_sure(x),
        !sure ==> told_by(names_of(me), hunting(me), terms, set, text, x, computes(agg.gives)),
        first.len() == before.len() + 1,
        first.take(before.len() as int) == before,
        is_draft(first.last().formal(), agg.column@, draft, conditions),
        draws(me.session.speaks(), agg.gives, x, t, draft, first.last().formal()),
        r is None == (sure && agg.gives is Sum),
        sure ==> after == first,
        sure ==> (r matches Some(r) ==> forall|w: World, here: Scope| #[trigger]
            worth(w, r, here, super::meaning::groups::or_nan(one(cell(here.row, agg.column@))))),
        !sure ==> after.len() == first.len() + 1,
        !sure ==> after.take(first.len() as int) == first,
        !sure ==> exists|p: Predicate| #[trigger]
            super::agg_numbers_told::tells_text(p, text) && is_draft(
                after.last().formal(),
                nth_name("$text"@, n),
                Agg::Rows,
                again.push(p),
            ),
        !sure ==> (r matches Some(r) ==> chooses(
            r,
            nth_name("$text"@, n),
            agg.column@,
            !(agg.gives is Sum),
        )),
    ensures
        pushes(me, terms, k, agg, n, set, before, after, r),
{
    hide(fed);
    hide(told_by);
    hide(chooses);
    hide(draws);
    hide(is_draft);
    let (names, of) = (names_of(me), hunting(me));
    let speaks = me.session.speaks();
    let tail = after.skip(before.len() as int);
    lemma_conditioned(me, terms, conditions, conditions, agg.when@);
    lemma_conditioned(me, terms, conditions, again, agg.when@);
    if sure {
        assert(tail =~= seq![first.last()]);
        if let Some(r) = r {
            assert forall|w: World, here: Scope| #[trigger]
                worth(w, r, here, shown(one(cell(here.row, agg.column@)), true)) by {
                let v = one(cell(here.row, agg.column@));
                assert(shown(v, true) == super::meaning::groups::or_nan(v));
                assert(worth(w, r, here, super::meaning::groups::or_nan(v)));
            }
        }
        lemma_drafted_sure(
            names,
            of,
            terms,
            k,
            speaks,
            agg,
            n,
            x,
            t,
            draft,
            conditions,
            set,
            tail,
            r,
        );
    } else {
        assert(after.take(before.len() as int) =~= before) by {
            assert forall|i: int| 0 <= i < before.len() implies after[i] == before[i] by {
                assert(after.take(first.len() as int)[i] == first[i]);
                assert(first.take(before.len() as int)[i] == before[i]);
            }
        }
        assert(tail =~= seq![first.last(), after.last()]) by {
            assert(after.take(first.len() as int)[before.len() as int] == first.last());
        }
        let p = choose|p: Predicate| #[trigger]
            super::agg_numbers_told::tells_text(p, text) && is_draft(
                after.last().formal(),
                nth_name("$text"@, n),
                Agg::Rows,
                again.push(p),
            );
        assert(agg.column@ != nth_name("$text"@, n)) by {
            super::grouped_told::lemma_agg_column(agg.column@);
            lemma_nth("$text"@, n);
            reveal_strlit("$text");
            let other = Seq::<char>::empty();
            if nth_name("$text"@, n) == other {
                assert(nth_name("$text"@, n).len() >= "$text"@.len());
            }
            super::grouped_told::lemma_beside_column(n, other, nth_name("$text"@, n));
        }
        lemma_drafted_unsure(
            names,
            of,
            terms,
            k,
            speaks,
            agg,
            n,
            x,
            t,
            text,
            p,
            draft,
            conditions,
            again,
            set,
            tail,
            r->0,
        );
    }
}

} // verus!
