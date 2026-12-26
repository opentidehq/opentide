//! The proof that the plan which is made reads as the two windows and the map over them, and so
//! has the numbers of each hit.
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::canonical::{get, member};
use opentide_semantics::env::{Env, Scope, Stop, Tuple};
use opentide_semantics::form::{self, readers};
use opentide_semantics::json as formal;
use opentide_semantics::meaning::{World, term};
use opentide_semantics::module as means;
use opentide_semantics::value::{Record, Text, Value, one};
use opentide_semantics::words::{Edges, ListKey, MissingKey};
use opentide_sigma::rule::{Correlation, Word};
use vstd::prelude::*;

use super::super::super::correlated::{Rules, between, choice, seconds, span};
use super::super::are_once;
use super::super::says::{
    all_prepared, by_column, gives_numbers, has_all_numbers, has_the_numbers, reading, seen,
    time_column,
};
use super::can_count;
use super::frames::{
    Both, cell, counted, first_cell, first_read, grid_of, has_cell, has_row, laid, layout,
    least_time, lemma_marked_rows, lemma_two_windows, marked_rows, missing_keys, missing_of,
    named_apart, sliding_of,
};
use super::rows::{
    Count, How, Says, count_name, counted_as, drafts, drafts_are, fixed_name, has_at, has_made,
    is_column, is_made, lemma_reads_column, plan_of, read_of, says_reading,
};
use super::totals::{fresh, lemma_fresh_names, lemma_names_once, reads_as};
use crate::form::{Agg, Order, Unknown, Value as _};
use crate::made::nodes::{
    aggregate_json, is_node, lemma_agg, lemma_aggregate_says, lemma_frame, lemma_map_says,
    lemma_order, lemma_window_says, says_aggregate, says_frame, says_order,
};
use crate::made::{
    lemma_absent, lemma_read_term, lemma_several, lemma_there, open_json, says_plan, says_term,
    several, term_opens,
};
use crate::told::windowed::{
    Windowed, is_window, lemma_map_rows, lemma_window_rows, reads_row, reads_rows, windows,
};
use crate::told::{alike, gives};
use crate::words::Edges as Ends;

/// The names of keys, letter by letter.
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

verus! {

// ---- the members of an object ----

/// The members of an object, no two with one name.
pub open spec fn distinct_names(of: Seq<(Seq<char>, formal::Json)>) -> bool {
    forall|i: int, n: int| 0 <= i < n < of.len() ==> (#[trigger] of[i]).0 != (#[trigger] of[n]).0
}

/// Members that differ in the value of the first alone have the same under every other name.
proof fn lemma_member_rest(
    a: Seq<(Seq<char>, formal::Json)>,
    b: Seq<(Seq<char>, formal::Json)>,
    k: Seq<char>,
)
    requires
        a.len() == b.len(),
        a.len() > 0,
        a[0].0 == b[0].0,
        a[0].0 != k,
        forall|i: int| 0 < i < a.len() ==> #[trigger] a[i] == b[i],
    ensures
        member(a, k) == member(b, k),
    decreases a.len(),
{
    if a.len() > 1 {
        assert(a[a.len() - 1] == b[b.len() - 1]);
        assert forall|i: int| 0 < i < a.len() - 1 implies #[trigger] a.drop_last()[i]
            == b.drop_last()[i] by {
            assert(a[i] == b[i]);
        }
        lemma_member_rest(a.drop_last(), b.drop_last(), k);
    } else {
        assert(a.drop_last() =~= b.drop_last());
        assert(member(a.drop_last(), k) == member(b.drop_last(), k));
    }
}

// ---- the aggregates ----

/// Whether a draft of an aggregate is one of this, under this name.
pub open spec fn named(j: formal::Json, name: Text, agg: Agg) -> bool {
    &&& get(j, "name"@) == Some(formal::Json::Str(name))
    &&& forall|k: Seq<char>|
        k != "name"@ ==> #[trigger] get(j, k) == get(aggregate_json(name, agg), k)
}

/// Whether an aggregate is one of those that a count makes here.
pub open spec fn ours(agg: Agg) -> bool {
    agg is Distinct || agg is Sum || agg is Avg || agg is Min || agg is Percentile
}

/// An aggregate that is made has its name under `name`, and under every other name what it has
/// whatever it is called.
proof fn lemma_named_made(a: Text, b: Text, agg: Agg)
    requires
        ours(agg),
    ensures
        get(aggregate_json(a, agg), "name"@) == Some(formal::Json::Str(a)),
        forall|k: Seq<char>|
            k != "name"@ ==> #[trigger] get(aggregate_json(a, agg), k) == get(
                aggregate_json(b, agg),
                k,
            ),
{
    letters!["name" "agg" "of" "p" "method"];
    let one = aggregate_json(a, agg)->Object_0;
    let two = aggregate_json(b, agg)->Object_0;
    assert(one.len() == two.len() && one[0].0 == "name"@ && two[0].0 == "name"@);
    assert(forall|i: int| 0 < i < one.len() ==> #[trigger] one[i] == two[i]);
    assert(forall|n: int| 0 < n < one.len() ==> (#[trigger] one[n]).0 != "name"@);
    lemma_there(one, 0);
    assert forall|k: Seq<char>| k != "name"@ implies #[trigger] get(aggregate_json(a, agg), k)
        == get(aggregate_json(b, agg), k) by {
        lemma_member_rest(one, two, k);
    }
}

/// What an aggregate that is made has under each name that an aggregate is read from.
proof fn lemma_made_members(name: Text, agg: Agg)
    requires
        ours(agg),
        agg.reads() is Some,
    ensures
        ({
            let j = aggregate_json(name, agg);
            &&& get(j, "of"@) == Some(agg.reads()->0.formal())
            &&& get(j, "where"@) is None
            &&& get(j, "elements"@) is None
            &&& get(j, "order"@) is None
            &&& get(j, "estimate"@) is None
            &&& get(j, "empty"@) is None
        }),
{
    letters!["name" "agg" "of" "p" "method" "where" "elements" "order" "estimate" "empty"];
    let all = aggregate_json(name, agg)->Object_0;
    lemma_there(all, 2);
    lemma_absent(all);
}

/// An aggregate that is read from a draft counts as the draft says.
proof fn lemma_agg_read(
    w: World,
    j: formal::Json,
    name: Text,
    agg: Agg,
    a: means::Aggregate,
    c: Count,
)
    requires
        named(j, name, agg),
        says_aggregate(j, a),
        drafts(agg, c),
    ensures
        a.name == name,
        reads_as(w.env, a, c.how),
        a.agg is Distinct || a.agg is Sum || a.agg is Avg || a.agg is Min || a.agg is Percentile,
        a.of matches Some(x) && reads_row(w, x, read_of(c.of)),
{
    letters!["name" "agg" "of" "p" "method" "where" "elements" "order" "estimate" "empty"];
    lemma_aggregate_says(j, a);
    assert(ours(agg));
    lemma_named_made(name, name, agg);
    lemma_made_members(name, agg);
    assert(get(j, "of"@) == get(aggregate_json(name, agg), "of"@));
    assert(get(j, "where"@) == get(aggregate_json(name, agg), "where"@));
    assert(get(j, "elements"@) == get(aggregate_json(name, agg), "elements"@));
    assert(get(j, "order"@) == get(aggregate_json(name, agg), "order"@));
    assert(get(j, "estimate"@) == get(aggregate_json(name, agg), "estimate"@));
    assert(get(j, "empty"@) == get(aggregate_json(name, agg), "empty"@));
    lemma_agg(name, agg, j, a.agg);
    let t = agg.reads()->0;
    assert(says_reading(t.formal(), c.of));
    let x = a.of->0;
    assert(says_term(t.formal(), x));
    if let How::Percentile(p) = c.how {
        lemma_method(w.env, agg, a, p);
    }
}

/// The percentile that is read is the one asked for, found as the product finds it.
proof fn lemma_method(e: Env, agg: Agg, a: means::Aggregate, p: int)
    requires
        drafts(agg, Count { how: How::Percentile(p), of: Says::Column(Seq::empty()) }) || (
        agg matches Agg::Percentile(_, n, method) && opentide_mir::json(n) == formal::Json::Int(p)
            && super::rows::opens_to(method.formal(), "percentile"@, super::rows::methods())),
        super::super::super::super::made::nodes::agg_says(agg, a.agg),
    ensures
        a.agg matches means::Agg::Percentile(n, m) && n == Value::Int(p)
            && opentide_semantics::env::taken(e, m) == between(e),
{
    if let Agg::Percentile(_, n, method) = agg {
        let m = a.agg->Percentile_1;
        let why = choose|why: Unknown| #[trigger]
            why.name() == "sigma:"@ + "percentile"@ && method.formal() == open_json(
                why,
                formal::Json::List(super::rows::methods()),
            );
        let both = seq![crate::words::Method::Nearest, crate::words::Method::Linear];
        assert(crate::made::each(both)->List_0 =~= super::rows::methods());
        lemma_several(why, both, m);
    }
}

/// Two things that a term reads are one thing.
proof fn lemma_reads_once(
    w: World,
    x: means::Term,
    f: spec_fn(Record) -> Value,
    g: spec_fn(Record) -> Value,
)
    requires
        reads_row(w, x, f),
        reads_row(w, x, g),
    ensures
        forall|row: Record| #[trigger] f(row) == g(row),
{
    assert forall|row: Record| #[trigger] f(row) == g(row) by {
        let at = vstd::prelude::arbitrary::<Scope>().on(0nat, row);
        crate::told::windowed::lemma_reads_row(w, x, f, at);
        crate::told::windowed::lemma_reads_row(w, x, g, at);
    }
}

// ---- the drafts of the windows ----

/// What a draft of a window has under each of its names.
pub open spec fn window_has(
    j: formal::Json,
    input: formal::Json,
    keys: Seq<formal::Json>,
    missing: Option<formal::Json>,
    order: formal::Json,
    frame: formal::Json,
    aggs: Seq<formal::Json>,
) -> bool {
    &&& get(j, "node"@) == Some(formal::Json::Str("window"@))
    &&& get(j, "input"@) == Some(input)
    &&& get(j, "partition"@) == Some(formal::Json::List(keys))
    &&& get(j, "missing_key"@) == missing
    &&& get(j, "list_key"@) is None
    &&& get(j, "order"@) == Some(order)
    &&& get(j, "frame"@) == Some(frame)
    &&& get(j, "reset"@) is None
    &&& get(j, "aggs"@) == Some(formal::Json::List(aggs))
}

/// What is said beside the keys of a node.
pub open spec fn beside(missing: Option<formal::Json>) -> Seq<(Seq<char>, formal::Json)> {
    match missing {
        Some(m) => seq![("missing_key"@, m)],
        None => Seq::empty(),
    }
}

/// A node that is a window has these under its names.
pub proof fn lemma_window_has(
    j: formal::Json,
    input: formal::Json,
    keys: Seq<formal::Json>,
    missing: Option<formal::Json>,
    order: formal::Json,
    frame: formal::Json,
    aggs: Seq<formal::Json>,
)
    requires
        is_node(
            j,
            "window"@,
            seq![("input"@, input), ("partition"@, formal::Json::List(keys))] + beside(missing)
                + seq![("order"@, order)] + seq![("frame"@, frame)] + seq![
                ("aggs"@, formal::Json::List(aggs)),
            ],
        ),
    ensures
        window_has(j, input, keys, missing, order, frame, aggs),
{
    letters!["node" "input" "partition" "missing_key" "list_key" "order" "frame" "reset" "aggs"];
    let of = seq![("input"@, input), ("partition"@, formal::Json::List(keys))] + beside(missing)
        + seq![("order"@, order)] + seq![("frame"@, frame)] + seq![
        ("aggs"@, formal::Json::List(aggs)),
    ];
    let all = seq![("node"@, formal::Json::Str("window"@))] + of;
    assert(forall|k: Seq<char>| #[trigger] get(j, k) == member(all, k));
    lemma_absent(all);
    let n = if missing is Some {
        1int
    } else {
        0int
    };
    assert(all.len() == 6 + n);
    lemma_there(all, 0);
    lemma_there(all, 1);
    lemma_there(all, 2);
    if missing is Some {
        lemma_there(all, 3);
    }
    lemma_there(all, 3 + n);
    lemma_there(all, 4 + n);
    lemma_there(all, 5 + n);
}

/// A window whose frame is set anew.
pub proof fn lemma_framed(
    j: formal::Json,
    r: formal::Json,
    input: formal::Json,
    keys: Seq<formal::Json>,
    missing: Option<formal::Json>,
    order: formal::Json,
    frame: formal::Json,
    aggs: Seq<formal::Json>,
    edges: formal::Json,
)
    requires
        window_has(j, input, keys, missing, order, frame, aggs),
        j is Object,
        crate::made::put_in(j, "frame"@, edges, r),
    ensures
        window_has(r, input, keys, missing, order, edges, aggs),
{
    letters!["node" "input" "partition" "missing_key" "list_key" "order" "frame" "reset" "aggs"];
}

/// What a window is read as, from its draft.
proof fn lemma_window(
    j: formal::Json,
    input: formal::Json,
    keys: Seq<formal::Json>,
    missing: Option<formal::Json>,
    order: formal::Json,
    frame: formal::Json,
    aggs: Seq<formal::Json>,
    p: means::Plan,
)
    requires
        says_plan(j, p),
        window_has(j, input, keys, missing, order, frame, aggs),
    ensures
        p matches means::Plan::Window {
            input: from,
            partition,
            order: by,
            frame: within,
            before,
            after,
            aggs: list,
        } && {
            &&& says_plan(input, *from)
            &&& partition.terms.len() == keys.len()
            &&& forall|k: int|
                0 <= k < keys.len() ==> says_term(#[trigger] keys[k], partition.terms[k])
            &&& match missing {
                Some(m) => partition.missing matches Some(c) && form::option::<MissingKey>(m)
                    == Some(c),
                None => partition.missing is None,
            }
            &&& partition.list == means::Choice::Set(ListKey::Whole)
            &&& says_order(order, by)
            &&& says_frame(frame, within)
            &&& before is None
            &&& after is None
            &&& list.len() == aggs.len()
            &&& forall|n: int| 0 <= n < aggs.len() ==> says_aggregate(#[trigger] aggs[n], list[n])
        },
{
    lemma_window_says(j, p);
}

/// Where keys may miss a part, the product does what it is asked to.
proof fn lemma_missing(e: Env, m: formal::Json, c: means::Choice<MissingKey>)
    requires
        is_missing(m),
        form::option::<MissingKey>(m) == Some(c),
    ensures
        opentide_semantics::env::taken(e, c) == missing_keys(e),
{
    let why = choose|why: Unknown| #[trigger]
        why.name() == "sigma:"@ + "missing_key"@ && m == open_json(
            why,
            formal::Json::List(seq![MissingKey::Drop.formal(), MissingKey::Same.formal()]),
        );
    let both = seq![MissingKey::Drop, MissingKey::Same];
    assert(crate::made::each(both)->List_0 =~= seq![
        MissingKey::Drop.formal(),
        MissingKey::Same.formal(),
    ]);
    lemma_several(why, both, c);
}

// ---- the frame that ends at a row ----

/// The draft of that frame.
pub open spec fn edges_json(dt: Seq<char>, of: formal::Json, edges: formal::Json) -> formal::Json {
    formal::Json::Object(
        seq![
            (
                "span"@,
                formal::Json::List(seq![formal::Json::Str("-"@ + dt), formal::Json::Str("0s"@)]),
            ),
            ("of"@, of),
            ("edges"@, edges),
        ],
    )
}

/// Whether a draft of a choice of edges is that of `edge`, which Sigma leaves open.
pub open spec fn is_edge(edges: formal::Json) -> bool {
    exists|why: Unknown| #[trigger]
        why.name() == "sigma:"@ + "edge"@ && edges == open_json(
            why,
            formal::Json::List(seq![Ends::Closed.formal(), Ends::LeftOpen.formal()]),
        )
}

/// A length of time, a time frame before, and no time after.
proof fn lemma_ends(s: int, n: formal::Json)
    requires
        0 < s <= i64::MAX,
        n == formal::Json::Str("-"@ + opentide_semantics::text::duration_text(s)),
    ensures
        form::number_or_duration(n) == Some(Value::Duration(-s)),
        form::number_or_duration(formal::Json::Str("0s"@)) == Some(Value::Duration(0)),
{
    reveal(form::number_or_duration);
    reveal(form::a_duration);
    crate::clock::lemma_length(-s);
    crate::clock::lemma_length(0);
    assert(opentide_semantics::text::duration_text(-s) == "-"@
        + opentide_semantics::text::duration_text(s));
}

/// The draft of the frame reads as the frame.
proof fn lemma_edges(e: Env, s: int, of: formal::Json, edges: formal::Json, f: means::Frame)
    requires
        0 < s <= i64::MAX,
        is_edge(edges),
        says_frame(edges_json(opentide_semantics::text::duration_text(s), of, edges), f),
    ensures
        f matches means::Frame::Span { from, to, of: x, edges: kept, rows } && {
            &&& from == Some(Value::Duration(-s))
            &&& to == Some(Value::Duration(0))
            &&& says_term(of, x)
            &&& opentide_semantics::env::taken(e, kept) == super::frames::edges_of(e)
            &&& rows is None
        },
{
    letters!["all" "rows" "span" "of" "edges"];
    let dt = opentide_semantics::text::duration_text(s);
    let j = edges_json(dt, of, edges);
    reveal(says_frame);
    let deep = choose|deep: nat| #[trigger] form::frame(readers(deep), j) == Some(f);
    let all = j->Object_0;
    lemma_absent(all);
    lemma_there(all, 0);
    lemma_there(all, 1);
    lemma_there(all, 2);
    reveal(form::frame);
    assert(!form::exactly(j, seq!["rows"@])) by {
        reveal(form::exactly);
        assert(all[0].0 == "span"@);
        assert(!seq!["rows"@].contains("span"@));
    }
    assert(form::exactly(j, seq!["span"@, "of"@, "edges"@, "rows"@])) by {
        reveal(form::exactly);
        let keys = seq!["span"@, "of"@, "edges"@, "rows"@];
        assert(keys[0] == "span"@ && keys[1] == "of"@ && keys[2] == "edges"@);
    }
    lemma_ends(s, formal::Json::Str("-"@ + dt));
    let read = readers(deep);
    assert(f matches means::Frame::Span { from, to, of: x, edges: kept, rows }
        && from == Some(Value::Duration(-s)) && to == Some(Value::Duration(0)) && (read.term)(of)
        == Some(x) && form::option::<Edges>(edges) == Some(kept) && rows is None);
    let x = f->Span_of;
    assert(says_term(of, x)) by {
        reveal(crate::made::says_term);
    }
    let why = choose|why: Unknown| #[trigger]
        why.name() == "sigma:"@ + "edge"@ && edges == open_json(
            why,
            formal::Json::List(seq![Ends::Closed.formal(), Ends::LeftOpen.formal()]),
        );
    let both = seq![Ends::Closed, Ends::LeftOpen];
    assert(crate::made::each(both)->List_0 =~= seq![
        Ends::Closed.formal(),
        Ends::LeftOpen.formal(),
    ]);
    lemma_several(why, both, f->Span_edges);
}

// ---- the bin of a grid ----

/// The draft of the key of a grid.
pub open spec fn bin_json(of: formal::Json, width: Seq<char>) -> formal::Json {
    formal::Json::Object(
        seq![
            ("call"@, formal::Json::Str("bin"@)),
            ("args"@, formal::Json::List(seq![of])),
            ("width"@, formal::Json::Str(width)),
        ],
    )
}

/// The draft reads as a `bin` of the term.
proof fn lemma_bin_form(s: int, of: formal::Json, x: means::Term) -> (y: means::Term)
    requires
        0 < s <= i64::MAX,
        says_term(bin_json(of, opentide_semantics::text::duration_text(s)), x),
    ensures
        says_term(of, y),
        x == means::Term::Call(
            means::Function::Bin {
                width: means::Choice::Set(Value::Duration(s)),
                origin: None,
            },
            seq![y],
            false,
        ),
{
    letters![
        "field" "const" "call" "choose" "bool" "scalar" "run" "param" "element" "row" "box" "open"
        "from" "args" "lists" "width" "origin" "lower" "upper" "length" "substring" "concat" "trim"
        "replace" "capture" "split" "join" "truncate" "cast" "add" "subtract" "multiply" "divide"
        "modulo" "abs" "floor" "ceil" "sqrt" "log" "pow" "round" "least" "greatest" "coalesce" "bin"
    ];
    let dt = opentide_semantics::text::duration_text(s);
    let j = bin_json(of, dt);
    let all = j->Object_0;
    let deep = lemma_read_term(j, x);
    lemma_absent(all);
    lemma_there(all, 0);
    lemma_there(all, 1);
    lemma_there(all, 2);
    reveal(form::term_form);
    reveal(form::function_form);
    reveal(form::bin_form);
    let r = readers(deep);
    assert(form::function_form(r, j) == form::bin_form(r, j));
    let width = formal::Json::Str(dt);
    assert(form::amount(width) == Some(means::Choice::Set(Value::Duration(s)))) by {
        reveal(form::amount);
        reveal(form::number_or_duration);
        reveal(form::a_duration);
        crate::clock::lemma_length(s);
    }
    assert(form::only(j, form::call_keys(seq!["width"@, "origin"@]))) by {
        reveal(form::exactly);
        let keys = form::call_keys(seq!["width"@, "origin"@]);
        assert(keys[0] == "call"@ && keys[1] == "args"@ && keys[3] == "width"@);
    }
    let y = x->Call_1[0];
    assert(x->Call_1 =~= seq![y]);
    assert((r.term)(of) == Some(y));
    assert(says_term(of, y)) by {
        reveal(crate::made::says_term);
    }
    y
}

/// A `bin` of a column by a length of time is the part of the grid that the row lies in.
proof fn lemma_bin_reads(w: World, tc: Text, s: int, y: means::Term)
    requires
        reads_row(w, y, read_of(Says::Column(tc))),
    ensures
        reads_row(
            w,
            means::Term::Call(
                means::Function::Bin {
                    width: means::Choice::Set(Value::Duration(s)),
                    origin: None,
                },
                seq![y],
                false,
            ),
            super::frames::bin_read(tc, s),
        ),
{
    let f = means::Function::Bin { width: means::Choice::Set(Value::Duration(s)), origin: None };
    let x = means::Term::Call(f, seq![y], false);
    let read = super::frames::bin_read(tc, s);
    reveal(gives);
    assert forall|at: Scope| #[trigger] gives(w, x, at, read(at.row)) by {
        assert forall|here: Scope| #[trigger] alike(here, at) implies (term(w, x, here) matches Ok(
            u,
        ) && u == read(at.row)) by {
            lemma_bin_at(w, tc, s, y, here);
        }
    }
}

/// The same at one place.
proof fn lemma_bin_at(w: World, tc: Text, s: int, y: means::Term, at: Scope)
    requires
        reads_row(w, y, read_of(Says::Column(tc))),
    ensures
        term(
            w,
            means::Term::Call(
                means::Function::Bin {
                    width: means::Choice::Set(Value::Duration(s)),
                    origin: None,
                },
                seq![y],
                false,
            ),
            at,
        ) == Ok::<Value, Stop>((super::frames::bin_read(tc, s))(at.row)),
{
    let f = means::Function::Bin { width: means::Choice::Set(Value::Duration(s)), origin: None };
    let args = seq![y];
    let v = seen(at.row, tc);
    assert(at.part(0).row == at.row);
    crate::told::windowed::lemma_reads_row(w, y, read_of(Says::Column(tc)), at.part(0));
    opentide_semantics::spelled::lemma_call(w, f, args, false, at);
    let h = opentide_semantics::spelled::nth_term(w, args, at);
    assert(h(0) == Ok::<Value, Stop>(v));
    crate::told::lemma_each(args.len(), h);
    let inner = opentide_semantics::spelled::inner_of(w, f, at.part(args.len()));
    if let Ok(found) = opentide_semantics::env::each(args.len(), h) {
        assert(h(0) == Ok::<Value, Stop>(found[0]));
        assert(found =~= seq![v]);
    }
    assert(one(v) == v) by {
        opentide_semantics::value::lemma_one_is_settled(
            opentide_semantics::value::column(Value::Map(at.row), tc),
        );
    }
    lemma_bin_call(w.env, s, v, inner);
}

/// `bin` of one value.
proof fn lemma_bin_call(
    e: Env,
    s: int,
    v: Value,
    inner: spec_fn(int, Value) -> opentide_semantics::env::Fate<Value>,
)
    requires
        one(v) == v,
    ensures
        opentide_semantics::function::call(
            e,
            means::Function::Bin { width: means::Choice::Set(Value::Duration(s)), origin: None },
            seq![v],
            false,
            inner,
        ) == Ok::<Value, Stop>(
            opentide_semantics::number::bin(
                v,
                Value::Duration(s),
                match v {
                    Value::Time(_) => Value::Time(0),
                    Value::Duration(_) => Value::Duration(0),
                    _ => Value::Int(0),
                },
            ),
        ),
{
    reveal(opentide_semantics::function::call);
    reveal(opentide_semantics::function::function);
    let f = means::Function::Bin { width: means::Choice::Set(Value::Duration(s)), origin: None };
    let args = seq![v].map_values(|u: Value| one(u));
    assert(args =~= seq![v]);
    assert(args[0] == v);
}

// ---- the map ----

/// What the two windows and the map over them are made of.
pub ghost struct Drafts {
    /// The rows they are over.
    pub input: formal::Json,
    /// The first window, its frame set.
    pub sliding: formal::Json,
    /// The second.
    pub grid: formal::Json,
    /// The plan.
    pub plan: formal::Json,
    /// The keys, made for each window.
    pub keys: Seq<formal::Json>,
    pub again: Seq<formal::Json>,
    /// What a missing part of a key does, in each.
    pub missing: formal::Json,
    pub missed: formal::Json,
    /// The order of the windows, which has no key.
    pub order: Order,
    /// The time that the frame reads, its edges.
    pub time: formal::Json,
    pub edges: formal::Json,
    /// The key of the grid, of this time.
    pub bin: formal::Json,
    pub binned: formal::Json,
    /// The aggregates of the counts, under their names, and those of each window.
    pub made: Seq<formal::Json>,
    pub aggs1: Seq<formal::Json>,
    pub aggs2: Seq<formal::Json>,
    /// The two terms of the time of the first row, and the term the map reads it with.
    pub first: formal::Json,
    pub fixed: formal::Json,
    pub chosen: formal::Json,
    pub last: formal::Json,
    /// The aggregates of the time of the first row.
    pub least1: Agg,
    pub least2: Agg,
}

/// The column of the time that a correlation reads.
pub open spec fn time_of(nested: bool) -> Text {
    if nested {
        "sigma::time"@
    } else {
        "$time"@
    }
}

/// Whether drafts are of the columns of the keys.
pub open spec fn are_keys(keys: Seq<formal::Json>, once: Seq<&Word>) -> bool {
    &&& keys.len() == once.len()
    &&& forall|k: int|
        0 <= k < once.len() ==> is_column(#[trigger] keys[k], by_column(once[k].text@))
}

/// Whether a draft of what a missing part of a key does is that of the value Sigma leaves open.
pub open spec fn is_missing(missing: formal::Json) -> bool {
    exists|why: Unknown| #[trigger]
        why.name() == "sigma:"@ + "missing_key"@ && missing == open_json(
            why,
            formal::Json::List(seq![MissingKey::Drop.formal(), MissingKey::Same.formal()]),
        )
}

/// Whether the windows are drafted so.
pub open spec fn windows_drafted(
    d: Drafts,
    once: Seq<&Word>,
    nested: bool,
    s: int,
) -> bool {
    let tc = time_of(nested);
    &&& are_keys(d.keys, once)
    &&& are_keys(d.again, once)
    &&& is_missing(d.missing)
    &&& is_missing(d.missed)
    &&& d.order.0@.len() == 0
    &&& says_reading(d.time, Says::Column(tc))
    &&& is_edge(d.edges)
    &&& says_reading(d.binned, Says::Column(tc))
    &&& d.bin == bin_json(d.binned, opentide_semantics::text::duration_text(s))
    &&& window_has(
        d.sliding,
        d.input,
        d.keys,
        if once.len() == 0 {
            None
        } else {
            Some(d.missing)
        },
        d.order.formal(),
        edges_json(opentide_semantics::text::duration_text(s), d.time, d.edges),
        d.aggs1,
    )
    &&& window_has(
        d.grid,
        d.sliding,
        d.again.push(d.bin),
        Some(d.missed),
        d.order.formal(),
        crate::form::Frame::All.formal(),
        d.aggs2,
    )
}

/// Whether the aggregates of the windows are drafted so.
pub open spec fn aggs_drafted(d: Drafts, counts: Seq<Vec<Agg>>, inner: bool, nested: bool) -> bool {
    let tc = time_of(nested);
    let m = d.made.len() as int;
    &&& d.aggs1.len() == d.aggs2.len() == if inner {
        m + 1
    } else {
        m
    }
    &&& forall|n: int| 0 <= n < m ==> #[trigger] d.aggs1[n] == d.made[n]
    &&& forall|n: int|
        0 <= n < m ==> crate::made::put_in(
            d.made[n],
            "name"@,
            formal::Json::Str(fixed_name(n + 1)),
            #[trigger] d.aggs2[n],
        )
    &&& inner ==> {
        &&& d.aggs1[m] == aggregate_json("sigma::first"@, d.least1)
        &&& d.aggs2[m] == aggregate_json("sigma::first::fixed"@, d.least2)
        &&& d.least1 matches Agg::Min(t) && says_reading(t.formal(), Says::Column(tc))
        &&& d.least2 matches Agg::Min(t) && says_reading(t.formal(), Says::Column(tc))
    }
}

/// Whether the plan is the windows, with the map over them where another correlation names this
/// one.
pub open spec fn map_drafted(d: Drafts, inner: bool, nested: bool) -> bool {
    if inner {
        &&& is_node(
            d.plan,
            "map"@,
            seq![
                ("input"@, d.grid),
                (
                    "set"@,
                    formal::Json::List(
                        seq![
                            formal::Json::List(
                                seq![formal::Json::Str("sigma::first"@), d.chosen],
                            ),
                            formal::Json::List(seq![formal::Json::Str("sigma::last"@), d.last]),
                        ],
                    ),
                ),
            ],
        )
        &&& is_column(d.first, "sigma::first"@)
        &&& is_column(d.fixed, "sigma::first::fixed"@)
        &&& exists|why: Unknown| #[trigger]
            why.name() == "sigma:"@ + "time_frame"@ && forall|x: means::Term| #[trigger]
                says_term(d.chosen, x) ==> (x matches means::Term::Open(of) && term_opens(
                    of,
                    why,
                    d.first,
                    d.fixed,
                ))
        &&& says_reading(d.last, Says::Column(time_of(nested)))
    } else {
        d.plan == d.grid
    }
}

/// The count of the aggregate with number `n`.
spec fn count_at(
    counts: Seq<Vec<Agg>>,
    made: Seq<formal::Json>,
    plan: Seq<Seq<Count>>,
    n: int,
) -> Count {
    let at = choose|at: (int, int)| #[trigger] is_made(counts, made, at.0, at.1, n);
    plan[at.0][at.1]
}

/// The counts of the aggregates of the windows, and that of the time of the first row.
spec fn cells(
    counts: Seq<Vec<Agg>>,
    made: Seq<formal::Json>,
    plan: Seq<Seq<Count>>,
    nested: bool,
    len: nat,
) -> Seq<Count> {
    Seq::new(
        len,
        |n: int|
            if n < made.len() {
                count_at(counts, made, plan, n)
            } else {
                least_time(time_of(nested))
            },
    )
}

/// What the aggregates read of a row.
spec fn reads_of(of: Seq<Count>) -> Seq<spec_fn(Record) -> Value> {
    of.map_values(|c: Count| read_of(c.of))
}

/// The aggregate with number `n` of a window is read as its count, under its name.
proof fn lemma_one_agg(
    w: World,
    counts: Seq<Vec<Agg>>,
    made: Seq<formal::Json>,
    plan: Seq<Seq<Count>>,
    i: int,
    k: int,
    n: int,
    j: formal::Json,
    name: Text,
    a: means::Aggregate,
)
    requires
        drafts_are(counts, plan),
        is_made(counts, made, i, k, n),
        says_aggregate(j, a),
        (j == made[n] && name == count_name(n + 1)) || crate::made::put_in(
            made[n],
            "name"@,
            formal::Json::Str(name),
            j,
        ),
    ensures
        a.name == name,
        reads_as(w.env, a, plan[i][k].how),
        a.agg is Distinct || a.agg is Sum || a.agg is Avg || a.agg is Min || a.agg is Percentile,
        a.of matches Some(x) && reads_row(w, x, read_of(plan[i][k].of)),
{
    let agg = counts[i]@[k];
    let c = plan[i][k];
    assert(drafts(agg, c));
    assert(ours(agg));
    assert(made[n] == aggregate_json(count_name(n + 1), agg));
    lemma_named_made(count_name(n + 1), name, agg);
    lemma_named_made(name, count_name(n + 1), agg);
    if j == made[n] && name == count_name(n + 1) {
        assert(named(j, name, agg));
    } else {
        assert(made[n] is Object);
        assert forall|key: Seq<char>| key != "name"@ implies #[trigger] get(j, key) == get(
            aggregate_json(name, agg),
            key,
        ) by {
            assert(get(j, key) == get(made[n], key));
        }
        assert(named(j, name, agg));
    }
    lemma_agg_read(w, j, name, agg, a, c);
}

/// What holds of the aggregates of both windows, read from the drafts.
proof fn lemma_layout(
    w: World,
    counts: Seq<Vec<Agg>>,
    names: Seq<Seq<Text>>,
    d: Drafts,
    plan: Seq<Seq<Count>>,
    inner: bool,
    nested: bool,
    a1: Seq<means::Aggregate>,
    a2: Seq<means::Aggregate>,
)
    requires
        drafts_are(counts, plan),
        counted_as(counts, names, d.made),
        aggs_drafted(d, counts, inner, nested),
        a1.len() == d.aggs1.len(),
        a2.len() == d.aggs2.len(),
        forall|n: int| 0 <= n < d.aggs1.len() ==> says_aggregate(#[trigger] d.aggs1[n], a1[n]),
        forall|n: int| 0 <= n < d.aggs2.len() ==> says_aggregate(#[trigger] d.aggs2[n], a2[n]),
    ensures
        ({
            let r = reads_of(cells(counts, d.made, plan, nested, a1.len()));
            let both = Both { a1, r1: r, a2, r2: r };
            &&& layout(w.env, both, plan, names, inner, time_of(nested))
            &&& forall|n: int|
                0 <= n < a1.len() ==> {
                    &&& (#[trigger] a1[n]).agg is Distinct || a1[n].agg is Sum || a1[n].agg is Avg
                        || a1[n].agg is Min || a1[n].agg is Max || a1[n].agg is Percentile
                    &&& a1[n].condition is None && !a1[n].each && a1[n].order is None
                        && a1[n].estimate is None
                    &&& a1[n].of matches Some(x) && reads_row(w, x, r[n])
                }
            &&& forall|n: int|
                0 <= n < a2.len() ==> {
                    &&& (#[trigger] a2[n]).agg is Distinct || a2[n].agg is Sum || a2[n].agg is Avg
                        || a2[n].agg is Min || a2[n].agg is Max || a2[n].agg is Percentile
                    &&& a2[n].condition is None && !a2[n].each && a2[n].order is None
                        && a2[n].estimate is None
                    &&& a2[n].of matches Some(x) && reads_row(w, x, r[n])
                }
        }),
{
    let e = w.env;
    let tc = time_of(nested);
    let m = d.made.len() as int;
    let cs = cells(counts, d.made, plan, nested, a1.len());
    let r = reads_of(cs);
    let both = Both { a1, r1: r, a2, r2: r };
    assert(a1.len() == a2.len() && r.len() == a1.len());
    assert forall|n: int| 0 <= n < a1.len() implies {
        &&& #[trigger] laid(e, a1, r, n, a1[n].name, cs[n])
        &&& laid(e, a2, r, n, a2[n].name, cs[n])
        &&& a1[n].name == if n < m {
            count_name(n + 1)
        } else {
            "sigma::first"@
        }
        &&& a2[n].name == if n < m {
            fixed_name(n + 1)
        } else {
            "sigma::first::fixed"@
        }
        &&& a1[n].of matches Some(x) && reads_row(w, x, r[n])
        &&& a2[n].of matches Some(x) && reads_row(w, x, r[n])
        &&& a1[n].agg is Distinct || a1[n].agg is Sum || a1[n].agg is Avg || a1[n].agg is Min
            || a1[n].agg is Percentile
        &&& a2[n].agg is Distinct || a2[n].agg is Sum || a2[n].agg is Avg || a2[n].agg is Min
            || a2[n].agg is Percentile
    } by {
        assert(r[n] == read_of(cs[n].of));
        assert(says_aggregate(d.aggs1[n], a1[n]));
        assert(says_aggregate(d.aggs2[n], a2[n]));
        if n < m {
            assert(has_made(counts, d.made, n));
            let (i, k) = choose|i: int, k: int| #[trigger] is_made(counts, d.made, i, k, n);
            assert(is_made(counts, d.made, (i, k).0, (i, k).1, n));
            let at = choose|at: (int, int)| #[trigger] is_made(counts, d.made, at.0, at.1, n);
            assert(cs[n] == plan[at.0][at.1]);
            assert(d.aggs1[n] == d.made[n]);
            lemma_one_agg(
                w,
                counts,
                d.made,
                plan,
                at.0,
                at.1,
                n,
                d.aggs1[n],
                count_name(n + 1),
                a1[n],
            );
            lemma_one_agg(
                w,
                counts,
                d.made,
                plan,
                at.0,
                at.1,
                n,
                d.aggs2[n],
                fixed_name(n + 1),
                a2[n],
            );
        } else {
            assert(cs[n] == least_time(tc));
            lemma_least(w, d.aggs1[n], "sigma::first"@, d.least1, a1[n], tc);
            lemma_least(w, d.aggs2[n], "sigma::first::fixed"@, d.least2, a2[n], tc);
        }
    }
    assert forall|i: int, k: int| 0 <= i < plan.len() && 0 <= k
        < plan[i].len() implies #[trigger] has_cell(
        e,
        both,
        names[i][k],
        plan[i][k],
    ) by {
        assert(counts.len() == plan.len() && counts[i]@.len() == plan[i].len());
        assert(has_at(counts, names, d.made, i, k));
        let n = choose|n: int| #[trigger] super::rows::is_at(counts, names, d.made, i, k, n);
        assert(is_made(counts, d.made, i, k, n));
        assert(d.aggs1[n] == d.made[n]);
        assert(laid(e, a1, r, n, a1[n].name, cs[n]));
        lemma_same_count(w, counts, d, plan, i, k, n, a1[n], a2[n], r[n]);
        assert(cell(e, both, names[i][k], n, plan[i][k]));
    }
    assert(counted(e, both, plan, names)) by {
        assert forall|i: int| 0 <= i < plan.len() implies (#[trigger] names[i]).len()
            == plan[i].len() by {
            assert(counts[i]@.len() == plan[i].len());
        }
    }
    assert(named_apart(both)) by {
        letters!["sigma::first" "sigma::first::fixed" "sigma::count::"];
        assert forall|i: int, n: int| 0 <= i < n < a1.len() implies (#[trigger] a1[i]).name != (
        #[trigger] a1[n]).name by {
            assert(laid(e, a1, r, i, a1[i].name, cs[i]));
            assert(laid(e, a1, r, n, a1[n].name, cs[n]));
            lemma_names_once((i + 1) as nat, (n + 1) as nat);
            if n == m {
                assert(count_name(i + 1)[7] == 'c');
                assert("sigma::first"@[7] == 'f');
            }
        }
        assert forall|i: int, n: int| 0 <= i < n < a2.len() implies (#[trigger] a2[i]).name != (
        #[trigger] a2[n]).name by {
            assert(laid(e, a1, r, i, a1[i].name, cs[i]));
            assert(laid(e, a1, r, n, a1[n].name, cs[n]));
            lemma_names_once((i + 1) as nat, (n + 1) as nat);
            if n == m {
                super::totals::lemma_fresh_names(i + 1);
                assert(fixed_name(i + 1)[7] == 'c') by {
                    letters!["::fixed"];
                }
                assert("sigma::first::fixed"@[7] == 'f');
            }
        }
        assert forall|n: int| 0 <= n < a1.len() implies fresh((#[trigger] a1[n]).name) by {
            assert(laid(e, a1, r, n, a1[n].name, cs[n]));
            lemma_fresh_names(n + 1);
        }
        assert forall|n: int| 0 <= n < a2.len() implies (#[trigger] a2[n]).name == fixed_name(n + 1)
            || a2[n].name == "sigma::first::fixed"@ by {
            assert(laid(e, a1, r, n, a1[n].name, cs[n]));
        }
    }
    if inner {
        assert(laid(e, a1, r, m, a1[m].name, cs[m]));
        assert(cs[m] == least_time(tc));
        assert(first_cell(e, both, tc, m));
    }
    assert forall|n: int| 0 <= n < a1.len() implies {
        &&& (#[trigger] a1[n]).agg is Distinct || a1[n].agg is Sum || a1[n].agg is Avg
            || a1[n].agg is Min
            || a1[n].agg is Max || a1[n].agg is Percentile
        &&& a1[n].condition is None && !a1[n].each && a1[n].order is None && a1[n].estimate is None
        &&& a1[n].of matches Some(x) && reads_row(w, x, r[n])
    } by {
        assert(laid(e, a1, r, n, a1[n].name, cs[n]));
    }
    assert forall|n: int| 0 <= n < a2.len() implies {
        &&& (#[trigger] a2[n]).agg is Distinct || a2[n].agg is Sum || a2[n].agg is Avg
            || a2[n].agg is Min
            || a2[n].agg is Max || a2[n].agg is Percentile
        &&& a2[n].condition is None && !a2[n].each && a2[n].order is None && a2[n].estimate is None
        &&& a2[n].of matches Some(x) && reads_row(w, x, r[n])
    } by {
        assert(laid(e, a1, r, n, a1[n].name, cs[n]));
        assert(laid(e, a2, r, n, a2[n].name, cs[n]));
    }
}

/// Where two counts are drafted as one aggregate, they read the same.
proof fn lemma_same_count(
    w: World,
    counts: Seq<Vec<Agg>>,
    d: Drafts,
    plan: Seq<Seq<Count>>,
    i: int,
    k: int,
    n: int,
    a1: means::Aggregate,
    a2: means::Aggregate,
    read: spec_fn(Record) -> Value,
)
    requires
        drafts_are(counts, plan),
        is_made(counts, d.made, i, k, n),
        says_aggregate(d.made[n], a1),
        crate::made::put_in(
            d.made[n],
            "name"@,
            formal::Json::Str(fixed_name(n + 1)),
            d.aggs2[n],
        ),
        says_aggregate(d.aggs2[n], a2),
        a1.of matches Some(x) && reads_row(w, x, read),
        a2.of matches Some(x) && reads_row(w, x, read),
    ensures
        a1.name == count_name(n + 1),
        a2.name == fixed_name(n + 1),
        reads_as(w.env, a1, plan[i][k].how),
        reads_as(w.env, a2, plan[i][k].how),
        forall|row: Record| #[trigger] read(row) == (read_of(plan[i][k].of))(row),
{
    lemma_one_agg(w, counts, d.made, plan, i, k, n, d.made[n], count_name(n + 1), a1);
    lemma_one_agg(w, counts, d.made, plan, i, k, n, d.aggs2[n], fixed_name(n + 1), a2);
    lemma_reads_once(w, a1.of->0, read, read_of(plan[i][k].of));
}

/// The aggregate of the time of the first row.
proof fn lemma_least(
    w: World,
    j: formal::Json,
    name: Text,
    agg: Agg,
    a: means::Aggregate,
    tc: Text,
)
    requires
        j == aggregate_json(name, agg),
        says_aggregate(j, a),
        agg matches Agg::Min(t) && says_reading(t.formal(), Says::Column(tc)),
    ensures
        a.name == name,
        reads_as(w.env, a, How::Min),
        a.agg is Min,
        a.of matches Some(x) && reads_row(w, x, read_of(Says::Column(tc))),
{
    lemma_named_made(name, name, agg);
    assert(named(j, name, agg));
    let c = least_time(tc);
    assert(drafts(agg, c));
    lemma_agg_read(w, j, name, agg, a, c);
}

// ---- the whole plan ----

/// A time frame is some time that can be written.
pub(super) proof fn lemma_span(of: Correlation)
    ensures
        span(of) matches Some(s) ==> 0 < s <= i64::MAX,
{
    if let Some(t) = of.timespan {
        if let Some(s) = seconds(t.unit) {
            if t.count > 0 {
                assert(s > 0);
                assert(t.count * s * 1_000_000_000 > 0) by (nonlinear_arith)
                    requires
                        t.count > 0,
                        s > 0,
                ;
            }
        }
    }
}

/// Whether a plan is a window of these keys, order, frame and aggregates.
spec fn window_of(
    p: means::Plan,
    keys: Seq<formal::Json>,
    missing: Option<formal::Json>,
    order: formal::Json,
    frame: formal::Json,
    aggs: Seq<formal::Json>,
) -> bool {
    p matches means::Plan::Window {
        input,
        partition,
        order: by,
        frame: within,
        before,
        after,
        aggs: list,
    } && {
        &&& partition.terms.len() == keys.len()
        &&& forall|k: int| 0 <= k < keys.len() ==> says_term(#[trigger] keys[k], partition.terms[k])
        &&& match missing {
            Some(m) => partition.missing matches Some(c) && form::option::<MissingKey>(m) == Some(
                c,
            ),
            None => partition.missing is None,
        }
        &&& partition.list == means::Choice::Set(ListKey::Whole)
        &&& says_order(order, by)
        &&& says_frame(frame, within)
        &&& before is None
        &&& after is None
        &&& list.len() == aggs.len()
        &&& forall|n: int| 0 <= n < aggs.len() ==> says_aggregate(#[trigger] aggs[n], list[n])
    }
}

/// The first window reads as the window over the time frame that ends at each row.
proof fn lemma_sliding_window(
    w: World,
    p: means::Plan,
    d: Drafts,
    once: Seq<&Word>,
    nested: bool,
    s: int,
    reads: Seq<spec_fn(Record) -> Value>,
)
    requires
        windows_drafted(d, once, nested, s),
        0 < s <= i64::MAX,
        window_of(
            p,
            d.keys,
            if once.len() == 0 {
                None
            } else {
                Some(d.missing)
            },
            d.order.formal(),
            edges_json(opentide_semantics::text::duration_text(s), d.time, d.edges),
            d.aggs1,
        ),
        p matches means::Plan::Window { aggs, .. } && reads.len() == aggs.len() && forall|n: int|
            0 <= n < aggs.len() ==> {
                &&& (#[trigger] aggs[n]).agg is Distinct || aggs[n].agg is Sum || aggs[n].agg is Avg
                    || aggs[n].agg is Min || aggs[n].agg is Max || aggs[n].agg is Percentile
                &&& aggs[n].condition is None && !aggs[n].each && aggs[n].order is None
                    && aggs[n].estimate is None
                &&& aggs[n].of matches Some(x) && reads_row(w, x, reads[n])
            },
    ensures
        is_window(w, p, sliding_of(w.env, once, time_of(nested), s), reads),
{
    let e = w.env;
    let tc = time_of(nested);
    let of = sliding_of(e, once, tc, s);
    if let means::Plan::Window { input, partition, order, frame, before, after, aggs } = p {
        lemma_order(d.order, order);
        assert(order->Set_0 =~= Seq::<means::OrderKey>::empty());
        assert(reads_rows(w, partition.terms, of.by)) by {
            assert forall|k: int| 0 <= k < partition.terms.len() implies reads_row(
                w,
                #[trigger] partition.terms[k],
                of.by[k],
            ) by {
                assert(says_term(d.keys[k], partition.terms[k]));
                assert(is_column(d.keys[k], by_column(once[k].text@)));
                lemma_reads_column(w, by_column(once[k].text@));
            }
        }
        reveal(opentide_semantics::meaning::missing_key);
        if once.len() > 0 {
            lemma_missing(e, d.missing, partition.missing->0);
        }
        assert(opentide_semantics::meaning::missing_key(w, partition.missing) == of.missing);
        lemma_edges(e, s, d.time, d.edges, frame);
        let x = frame->Span_of;
        assert(reads_row(w, x, read_of(Says::Column(tc))));
    }
}

/// The second reads as the window over the part of a grid that each row lies in.
proof fn lemma_grid_window(
    w: World,
    p: means::Plan,
    d: Drafts,
    once: Seq<&Word>,
    nested: bool,
    s: int,
    reads: Seq<spec_fn(Record) -> Value>,
)
    requires
        windows_drafted(d, once, nested, s),
        0 < s <= i64::MAX,
        window_of(
            p,
            d.again.push(d.bin),
            Some(d.missed),
            d.order.formal(),
            crate::form::Frame::All.formal(),
            d.aggs2,
        ),
        p matches means::Plan::Window { aggs, .. } && reads.len() == aggs.len() && forall|n: int|
            0 <= n < aggs.len() ==> {
                &&& (#[trigger] aggs[n]).agg is Distinct || aggs[n].agg is Sum || aggs[n].agg is Avg
                    || aggs[n].agg is Min || aggs[n].agg is Max || aggs[n].agg is Percentile
                &&& aggs[n].condition is None && !aggs[n].each && aggs[n].order is None
                    && aggs[n].estimate is None
                &&& aggs[n].of matches Some(x) && reads_row(w, x, reads[n])
            },
    ensures
        is_window(w, p, grid_of(w.env, once, time_of(nested), s), reads),
{
    let e = w.env;
    let tc = time_of(nested);
    let of = grid_of(e, once, tc, s);
    if let means::Plan::Window { input, partition, order, frame, before, after, aggs } = p {
        lemma_order(d.order, order);
        assert(order->Set_0 =~= Seq::<means::OrderKey>::empty());
        lemma_frame(crate::form::Frame::All, frame);
        let keys = d.again.push(d.bin);
        assert(reads_rows(w, partition.terms, of.by)) by {
            assert forall|k: int| 0 <= k < partition.terms.len() implies reads_row(
                w,
                #[trigger] partition.terms[k],
                of.by[k],
            ) by {
                assert(says_term(keys[k], partition.terms[k]));
                if k < once.len() {
                    assert(keys[k] == d.again[k]);
                    assert(is_column(d.again[k], by_column(once[k].text@)));
                    lemma_reads_column(w, by_column(once[k].text@));
                } else {
                    assert(keys[k] == d.bin);
                    let y = lemma_bin_form(s, d.binned, partition.terms[k]);
                    assert(reads_row(w, y, read_of(Says::Column(tc))));
                    lemma_bin_reads(w, tc, s, y);
                }
            }
        }
        reveal(opentide_semantics::meaning::missing_key);
        lemma_missing(e, d.missed, partition.missing->0);
    }
}

/// What the map reads of a row.
proof fn lemma_map_reads(
    w: World,
    d: Drafts,
    nested: bool,
    first: means::Term,
    last: means::Term,
)
    requires
        map_drafted(d, true, nested),
        says_term(d.chosen, first),
        says_term(d.last, last),
    ensures
        reads_row(w, first, first_read(w.env)),
        reads_row(w, last, read_of(Says::Column(time_of(nested)))),
{
    let e = w.env;
    let why = choose|why: Unknown| #[trigger]
        why.name() == "sigma:"@ + "time_frame"@ && forall|x: means::Term| #[trigger]
            says_term(d.chosen, x) ==> (x matches means::Term::Open(of) && term_opens(
                of,
                why,
                d.first,
                d.fixed,
            ));
    let of = first->Open_0;
    let xs = of.candidates->0;
    assert(xs[0] == means::Term::Field("sigma::first"@, None));
    assert(xs[1] == means::Term::Field("sigma::first::fixed"@, None));
    let read = first_read(e);
    reveal(gives);
    assert forall|at: Scope| #[trigger] gives(w, first, at, read(at.row)) by {
        assert forall|here: Scope| #[trigger] alike(here, at) implies (term(
            w,
            first,
            here,
        ) matches Ok(u) && u == read(at.row)) by {
            opentide_semantics::spelled::lemma_open_term(w, of, here);
            let name = super::super::says::read_column(e, "sigma::first"@);
            letters!["sigma::first" "sigma::first::fixed" "::fixed"];
            assert("sigma::first"@ + "::fixed"@ =~= "sigma::first::fixed"@);
            opentide_semantics::spelled::lemma_field(w, name, None, here);
        }
    }
}

/// Over any rows, the plan has the numbers of each.
proof fn lemma_run(
    w: World,
    at: Scope,
    rules: Rules,
    of: Correlation,
    inner: bool,
    nested: bool,
    once: Seq<&Word>,
    s: int,
    counts: Seq<Vec<Agg>>,
    names: Seq<Seq<Text>>,
    d: Drafts,
    p: means::Plan,
    grid: means::Plan,
    sliding: means::Plan,
    q: means::Plan,
)
    requires
        windows_drafted(d, once, nested, s),
        aggs_drafted(d, counts, inner, nested),
        map_drafted(d, inner, nested),
        drafts_are(counts, plan_of(of)),
        counted_as(counts, names, d.made),
        are_once(once, of.group_by@),
        span(of) == Some(s),
        0 < s <= i64::MAX,
        can_count(of, nested),
        time_column(rules, of) == time_of(nested),
        window_of(
            grid,
            d.again.push(d.bin),
            Some(d.missed),
            d.order.formal(),
            crate::form::Frame::All.formal(),
            d.aggs2,
        ),
        window_of(
            sliding,
            d.keys,
            if once.len() == 0 {
                None
            } else {
                Some(d.missing)
            },
            d.order.formal(),
            edges_json(opentide_semantics::text::duration_text(s), d.time, d.edges),
            d.aggs1,
        ),
        *grid->Window_input == sliding,
        *sliding->Window_input == q,
        if inner {
            p matches means::Plan::Map { input, set, keep, drop } && {
                &&& *input == grid
                &&& keep is None && drop.names.len() == 0 && drop.like.len() == 0
                &&& set.len() == 2
                &&& set[0].0 == "sigma::first"@ && set[1].0 == "sigma::last"@
                &&& says_term(d.chosen, set[0].1) && says_term(d.last, set[1].1)
            }
        } else {
            p == grid
        },
    ensures
        has_the_numbers(
            rules,
            of,
            inner,
            w,
            q,
            opentide_semantics::meaning::table(w, p, at),
            names,
        ),
{
    let e = w.env;
    let tc = time_of(nested);
    let at2 = if inner {
        at.part(0)
    } else {
        at
    };
    let at1 = at2.part(0);
    let below = at1.part(0);
    let a1 = sliding->Window_aggs;
    let a2 = grid->Window_aggs;
    let plan = plan_of(of);
    let cs = cells(counts, d.made, plan, nested, a1.len());
    let r = reads_of(cs);
    let both = Both { a1, r1: r, a2, r2: r };
    lemma_layout(w, counts, names, d, plan, inner, nested, a1, a2);
    lemma_sliding_window(w, sliding, d, once, nested, s, r);
    lemma_grid_window(w, grid, d, once, nested, s, r);
    lemma_window_rows(w, sliding, at1, sliding_of(e, once, tc, s), r);
    lemma_window_rows(w, grid, at2, grid_of(e, once, tc, s), r);
    if inner {
        lemma_map_table(w, at, d, nested, p, grid);
    }
    let table = opentide_semantics::meaning::table(w, p, at);
    let from = opentide_semantics::meaning::table(w, q, below);
    match from {
        Err(stop) => {
            assert(table == Err::<Seq<Tuple>, Stop>(stop));
        },
        Ok(rows) => {
            let out1 = opentide_semantics::meaning::table(w, sliding, at1)->Ok_0;
            let which1 = choose|which: Seq<int>| #[trigger]
                windows(w, a1, sliding_of(e, once, tc, s), r, rows, out1, which);
            let out2 = opentide_semantics::meaning::table(w, grid, at2)->Ok_0;
            let which2 = choose|which: Seq<int>| #[trigger]
                windows(w, a2, grid_of(e, once, tc, s), r, out1, out2, which);
            let out = table->Ok_0;
            assert(table matches Ok(out));
            assert forall|hits: Seq<super::super::super::correlated::Hit>| #[trigger]
                all_prepared(e, rules, of, hits, rows) implies exists|which: Seq<int>| #[trigger]
                has_all_numbers(e, rules, of, inner, hits, rows, out, which, names) by {
                lemma_two_windows(
                    w,
                    rules,
                    of,
                    nested,
                    inner,
                    once,
                    hits,
                    rows,
                    s,
                    both,
                    out1,
                    which1,
                    out2,
                    which2,
                    names,
                );
                let which = which2.map_values(|m: int| which1[m]);
                if inner {
                    lemma_reading(e, of, nested);
                    lemma_marked_rows(e, rules, of, both, s, hits, rows, out2, which, names);
                }
                assert(has_all_numbers(e, rules, of, inner, hits, rows, out, which, names));
            }
        },
    }
    assert(has_the_numbers(rules, of, inner, w, q, table, names)) by {
        assert(opentide_semantics::meaning::table(w, q, below) == from);
    }
}

/// The reading that the product takes is one of those of the counts.
proof fn lemma_reading(e: Env, of: Correlation, nested: bool)
    requires
        can_count(of, nested),
    ensures
        0 <= reading(e, of) < plan_of(of).len(),
{
    super::rows::lemma_kinds();
}

/// The rows of the map over the windows.
proof fn lemma_map_table(
    w: World,
    at: Scope,
    d: Drafts,
    nested: bool,
    p: means::Plan,
    grid: means::Plan,
)
    requires
        map_drafted(d, true, nested),
        p matches means::Plan::Map { input, set, keep, drop } && {
            &&& *input == grid
            &&& keep is None && drop.names.len() == 0 && drop.like.len() == 0
            &&& set.len() == 2
            &&& set[0].0 == "sigma::first"@ && set[1].0 == "sigma::last"@
            &&& says_term(d.chosen, set[0].1) && says_term(d.last, set[1].1)
        },
    ensures
        opentide_semantics::meaning::table(w, p, at) == match opentide_semantics::meaning::table(
            w,
            grid,
            at.part(0),
        ) {
            Err(stop) => Err(stop),
            Ok(rows) => Ok(marked_rows(w.env, time_of(nested), rows)),
        },
{
    if let means::Plan::Map { input, set, keep, drop } = p {
        let says = seq![first_read(w.env), read_of(Says::Column(time_of(nested)))];
        lemma_map_reads(w, d, nested, set[0].1, set[1].1);
        let terms = set.map_values(|m: (Text, means::Term)| m.1);
        assert(reads_rows(w, terms, says)) by {
            assert forall|i: int| 0 <= i < terms.len() implies reads_row(
                w,
                #[trigger] terms[i],
                says[i],
            ) by {
                if i == 0 {
                } else {
                    assert(i == 1);
                }
            }
        }
        lemma_map_rows(w, p, at, says);
        let names = set.map_values(|m: (Text, means::Term)| m.0);
        assert(names =~= seq!["sigma::first"@, "sigma::last"@]);
        if let Ok(rows) = opentide_semantics::meaning::table(w, grid, at.part(0)) {
            assert(rows.map_values(
                |t: Tuple| Tuple { row: crate::told::windowed::row_with(names, says, t.row), ..t },
            ) =~= marked_rows(w.env, time_of(nested), rows));
        }
    }
}

/// The plan that is made has the numbers of each hit of the rows it is over.
pub(super) proof fn lemma_plan(
    rules: Rules,
    of: Correlation,
    inner: bool,
    nested: bool,
    once: Seq<&Word>,
    s: int,
    counts: Seq<Vec<Agg>>,
    names: Seq<Seq<Text>>,
    d: Drafts,
    p: means::Plan,
)
    requires
        windows_drafted(d, once, nested, s),
        aggs_drafted(d, counts, inner, nested),
        map_drafted(d, inner, nested),
        drafts_are(counts, plan_of(of)),
        counted_as(counts, names, d.made),
        are_once(once, of.group_by@),
        span(of) == Some(s),
        0 < s <= i64::MAX,
        can_count(of, nested),
        time_column(rules, of) == time_of(nested),
        says_plan(d.plan, p),
    ensures
        exists|q: means::Plan| #[trigger]
            says_plan(d.input, q) && gives_numbers(rules, of, inner, q, p, names),
{
    let grid = if inner {
        lemma_the_map(d, nested, p);
        *p->Map_input
    } else {
        p
    };
    let beside = if once.len() == 0 {
        None
    } else {
        Some(d.missing)
    };
    lemma_window(
        d.grid,
        d.sliding,
        d.again.push(d.bin),
        Some(d.missed),
        d.order.formal(),
        crate::form::Frame::All.formal(),
        d.aggs2,
        grid,
    );
    let sliding = *grid->Window_input;
    lemma_window(
        d.sliding,
        d.input,
        d.keys,
        beside,
        d.order.formal(),
        edges_json(opentide_semantics::text::duration_text(s), d.time, d.edges),
        d.aggs1,
        sliding,
    );
    let q = *sliding->Window_input;
    assert forall|w: World, at: Scope|
        has_the_numbers(
            rules,
            of,
            inner,
            w,
            q,
            #[trigger] opentide_semantics::meaning::table(w, p, at),
            names,
        ) by {
        lemma_run(
            w,
            at,
            rules,
            of,
            inner,
            nested,
            once,
            s,
            counts,
            names,
            d,
            p,
            grid,
            sliding,
            q,
        );
    }
    assert(gives_numbers(rules, of, inner, q, p, names));
}

/// What the map over the windows is read as.
proof fn lemma_the_map(d: Drafts, nested: bool, p: means::Plan)
    requires
        map_drafted(d, true, nested),
        says_plan(d.plan, p),
    ensures
        p matches means::Plan::Map { input, set, keep, drop } && {
            &&& says_plan(d.grid, *input)
            &&& keep is None && drop.names.len() == 0 && drop.like.len() == 0
            &&& set.len() == 2
            &&& set[0].0 == "sigma::first"@ && set[1].0 == "sigma::last"@
            &&& says_term(d.chosen, set[0].1) && says_term(d.last, set[1].1)
        },
{
    letters!["node" "input" "set" "keep" "keep_like" "drop" "drop_like"];
    let one = formal::Json::List(seq![formal::Json::Str("sigma::first"@), d.chosen]);
    let two = formal::Json::List(seq![formal::Json::Str("sigma::last"@), d.last]);
    let pairs = formal::Json::List(seq![one, two]);
    let of = seq![("input"@, d.grid), ("set"@, pairs)];
    let all = seq![("node"@, formal::Json::Str("map"@))] + of;
    assert(forall|k: Seq<char>| #[trigger] get(d.plan, k) == member(all, k));
    lemma_absent(all);
    lemma_there(all, 0);
    lemma_there(all, 1);
    lemma_there(all, 2);
    lemma_map_says(d.plan, p);
    let set = p->Map_set;
    assert(pairs->List_0[0] == one && pairs->List_0[1] == two);
    assert(one->List_0[1] == d.chosen && two->List_0[1] == d.last);
}

} // verus!
