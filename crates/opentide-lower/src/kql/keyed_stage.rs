//! `parse-kv` (#5243): what the lowering makes of it is the table that its meaning says.
//!
//! The box that reads the keys gives a row for each. What it writes are the columns that the
//! stage declares, and then a text that a row lacks is `""`.
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::env::{
    Ask, Fate, Reply, Scope, Stop, Table as Tuples, Tuple, each, each_row,
};
use opentide_semantics::equation::box_is;
use opentide_semantics::json as formal;
use opentide_semantics::lineage::each_same;
use opentide_semantics::meaning::{
    World, added, answered, arguments, reply, said_of_one, table, tables, term,
};
use opentide_semantics::module as means;
use opentide_semantics::value::{Record, Text, Value, in_order, over};
use opentide_semantics::words::BoxRows;
use vstd::prelude::*;

use super::Kql;
use super::frame::{had_room, known, reads_alike};
use super::meaning::tables::joined::texts_among;
use super::meaning::tables::keyed::{
    keyed_at, keyed_rows, keyed_shape, keys_of, plainly_kept, texts_kept, with_texts,
};
use super::meaning::tables::rows::{box_of_row, picks, row_by_row, rows_of, set_column, then};
use super::meaning::tables::shapes::set_columns;
use super::meaning::tables::{Kept, columns_of};
use super::meaning::{Asked, Tabled};
use super::sourced::{lemma_knows_on, lemma_map_read, names_of_query, sets_kept};
use super::staged::{
    after_stage, all_fit, at_work, bare, bare_rows, carries, covers_stage, gives, gives_so, runs,
    sees, stands, stood, walks_stage,
};
use super::tree::{Does, Stage};
use super::types::{Table, Type};
use super::united::{lemma_kept_over, lemma_texts_fit, plain_names, puts_texts, set_in};
use crate::cql::flow::boxes::{lemma_names, lemma_rows};
use crate::esql::value::doubled;
use crate::form::{Argument as BoxArgument, Boxed, Plan, Term, Value as _};
use crate::made::nodes::{is_node, lemma_placed_box_says};
use crate::made::{
    arguments_say, box_says, dressed, each as listed, lemma_dressed_term, plainly, put_in,
    says_plan, says_term,
};
use crate::told::applied::lemma_over_in_order;
use crate::told::lemma_each;

verus! {

// ------------------------------------------------------------------ what a box is told of
/// Whether a term is a text that the query writes.
pub(in crate::kql) open spec fn is_text(t: Term) -> bool {
    &&& plainly(t.formal())
    &&& forall|x: means::Term| #[trigger] says_term(t.formal(), x) ==> x is Const
}

/// Whether each argument is a text.
pub(in crate::kql) open spec fn all_texts(of: Seq<BoxArgument>) -> bool {
    forall|i: int| 0 <= i < of.len() ==> (#[trigger] of[i] matches BoxArgument::Of(t) && is_text(t))
}

/// Whether a term is the box of a `let` or of a call, with texts alone.
pub(in crate::kql) open spec fn is_named_box(t: Term) -> bool {
    &&& plainly(t.formal())
    &&& forall|x: means::Term| #[trigger]
        says_term(t.formal(), x) ==> (x matches means::Term::Opaque(call) && (call.name == "let"@
            || call.name == "call"@) && forall|i: int|
            0 <= i < call.args.len() ==> (#[trigger] call.args[i] matches means::Argument::Term(
                _,
                y,
            ) && y is Const))
}

/// Whether each argument is one of these: none stops a row where the environment says
/// something of each `let` and each call.
pub(in crate::kql) open spec fn all_harmless(of: Seq<BoxArgument>) -> bool {
    forall|i: int|
        0 <= i < of.len() ==> (#[trigger] of[i] matches BoxArgument::Of(t) && (is_text(t)
            || is_named_box(t)))
}

/// The box of a `let` or of a call, where it is written, is one of these.
pub(in crate::kql) proof fn lemma_named_harmless(of: Boxed, bare: Term, placed: Term)
    requires
        of.name@ == "let"@ || of.name@ == "call"@,
        all_texts(of.args@),
        plainly(bare.formal()),
        forall|x: means::Term| #[trigger]
            says_term(bare.formal(), x) ==> (x matches means::Term::Opaque(call) && box_says(
                of,
                call,
            )),
        dressed(placed.formal(), bare.formal()),
        plainly(placed.formal()),
    ensures
        is_named_box(placed),
{
    assert forall|x: means::Term| #[trigger] says_term(placed.formal(), x) implies (
    x matches means::Term::Opaque(call) && (call.name == "let"@ || call.name == "call"@) && forall|
        i: int,
    |
        0 <= i < call.args.len() ==> (#[trigger] call.args[i] matches means::Argument::Term(_, y)
            && y is Const)) by {
        lemma_dressed_term(placed.formal(), bare.formal(), x);
        let call = x->Opaque_0;
        assert forall|i: int| 0 <= i < call.args.len() implies (
        #[trigger] call.args[i] matches means::Argument::Term(_, y) && y is Const) by {
            assert(of.args@[i] matches BoxArgument::Of(t) && is_text(t));
            assert(crate::made::argument_says(of.args@[i], call.args[i]));
        }
    }
}

/// None of the arguments of a box stops a row.
proof fn lemma_never_stops(
    q: Asked,
    w: World,
    args: Seq<BoxArgument>,
    xs: Seq<means::Argument>,
    here: Scope,
)
    requires
        says_what_is_around(q),
        w.env == q.env,
        all_harmless(args),
        arguments_say(args, xs),
    ensures
        arguments(w, xs, here) is Ok,
{
    assert forall|i: int| 0 <= i < xs.len() implies (#[trigger] xs[i] matches means::Argument::Term(
        _,
        x,
    ) && term(w, x, here.part(i as nat)) is Ok) by {
        assert(crate::made::argument_says(args[i], xs[i]));
        assert(args[i] matches BoxArgument::Of(t) && (is_text(t) || is_named_box(t)));
        let x = xs[i]->Term_1;
        if x is Opaque {
            lemma_named_stops_nothing(q, w, x->Opaque_0, here.part(i as nat));
        } else {
            reveal(term);
        }
    }
    reveal(term);
    reveal(arguments);
    assert forall|f: spec_fn(int) -> Fate<Value>|
        (forall|i: int| 0 <= i < xs.len() ==> (#[trigger] f(i)) is Ok) implies #[trigger] each(
        xs.len(),
        f,
    ) is Ok by {
        lemma_each(xs.len(), f);
    }
}

/// The box of a `let` or of a call stops no row.
proof fn lemma_named_stops_nothing(q: Asked, w: World, call: means::Opaque, here: Scope)
    requires
        says_what_is_around(q),
        w.env == q.env,
        call.name == "let"@ || call.name == "call"@,
        forall|i: int|
            0 <= i < call.args.len() ==> (#[trigger] call.args[i] matches means::Argument::Term(
                _,
                y,
            ) && y is Const),
    ensures
        term(w, means::Term::Opaque(call), here) is Ok,
{
    reveal(term);
    reveal(arguments);
    reveal(reply);
    assert forall|f: spec_fn(int) -> Fate<Value>|
        (forall|i: int| 0 <= i < call.args.len() ==> #[trigger] f(i) is Ok) implies #[trigger] each(
        call.args.len(),
        f,
    ) is Ok by {
        lemma_each(call.args.len(), f);
    }
    assert(arguments(w, call.args, here) is Ok);
    let args = arguments(w, call.args, here)->Ok_0;
    let ask = Ask { call, args, inputs: Seq::empty(), site: here.site };
    assert((q.env.boxes)(ask) is Gives);
}

// ------------------------------------------------------------------ the box over a table
/// Whether a plan is the box of a stage of this name over another, where it is written.
pub(in crate::kql) open spec fn is_box_of(
    r: formal::Json,
    of: Boxed,
    input: Plan,
    rows: BoxRows,
) -> bool {
    exists|node: formal::Json| #[trigger]
        is_node(
            node,
            "box"@,
            of.says().insert(1, ("inputs"@, listed(seq![input]))).push(("rows"@, rows.formal())),
        ) && dressed(r, node)
}

/// The same of some box of this name whose arguments stop no row.
pub(in crate::kql) open spec fn is_box_over(
    r: formal::Json,
    name: Text,
    input: Plan,
    rows: BoxRows,
) -> bool {
    exists|of: Boxed|
        #![trigger is_box_of(r, of, input, rows)]
        is_box_of(r, of, input, rows) && of.name@ == name && all_harmless(of.args@)
}

pub(in crate::kql) proof fn lemma_box_over(
    of: Boxed,
    node: formal::Json,
    r: formal::Json,
    input: Plan,
    rows: BoxRows,
)
    requires
        is_node(
            node,
            "box"@,
            of.says().insert(1, ("inputs"@, listed(seq![input]))).push(("rows"@, rows.formal())),
        ),
        dressed(r, node),
        all_harmless(of.args@),
    ensures
        is_box_over(r, of.name@, input, rows),
{
    assert(is_box_of(r, of, input, rows));
}

/// The names that some texts are.
pub(in crate::kql) open spec fn names_of_texts(of: Seq<String>) -> Seq<Text> {
    of.map_values(|n: String| n@)
}

/// The rows of tuples that are each in order, part by part.
proof fn lemma_rows_in_turn(
    n: nat,
    f: spec_fn(int) -> Fate<Tuples>,
    g: spec_fn(int) -> Fate<Seq<Record>>,
)
    requires
        forall|i: int| 0 <= i < n ==> #[trigger] g(i) == rows_of(f(i)),
        forall|i: int|
            0 <= i < n ==> (#[trigger] f(i) matches Ok(t) ==> forall|k: int|
                0 <= k < t.len() ==> in_order(#[trigger] t[k].row)),
    ensures
        rows_of(each_row(n, f)) == each_row(n, g),
        each_row(n, f) matches Ok(all) ==> forall|k: int|
            0 <= k < all.len() ==> in_order(#[trigger] all[k].row),
    decreases n,
{
    if n > 0 {
        let less = (n - 1) as nat;
        lemma_rows_in_turn(less, f, g);
        assert(g(n - 1) == rows_of(f(n - 1)));
        match (each_row(less, f), f(n - 1)) {
            (Ok(done), Ok(more)) => {
                assert(bare_rows(done + more) =~= bare_rows(done) + bare_rows(more));
                assert forall|k: int| 0 <= k < (done + more).len() implies in_order(
                    #[trigger] (done + more)[k].row,
                ) by {
                    if k < done.len() {
                        assert((done + more)[k] == done[k]);
                    } else {
                        assert((done + more)[k] == more[k - done.len()]);
                    }
                }
            },
            _ => {},
        }
    } else {
        assert(bare_rows(Seq::<Tuple>::empty()) =~= Seq::<Record>::empty());
    }
}

/// What the box answers for a row is what the meaning allows of it, and its row is in order.
proof fn lemma_one_row(
    q: Asked,
    given: Seq<(Text, Type)>,
    before: Seq<Record>,
    i: int,
    ask: Ask,
    one: Tuple,
)
    requires
        0 <= i < before.len(),
        before[i] == one.row,
        in_order(one.row),
        ask.call.name == "parse-kv"@,
    ensures
        ({
            let said = said_of_one(reply(q.env, ask), false, Some(keys_of(given)), one);
            &&& keyed_at(q, given, before)(i, rows_of(said))
            &&& said matches Ok(t) ==> forall|k: int|
                0 <= k < t.len() ==> in_order(#[trigger] t[k].row)
        }),
{
    let names = Some(keys_of(given));
    let said = said_of_one(reply(q.env, ask), false, names, one);
    assert(box_of_row(q, "parse-kv"@, before[i], ask, names, one.behind, rows_of(said)));
    reveal(said_of_one);
    if let Ok(t) = said {
        assert forall|k: int| 0 <= k < t.len() implies in_order(#[trigger] t[k].row) by {
            match reply(q.env, ask) {
                Reply::Gives(v) => {
                    lemma_over_in_order(one.row, added(v, names));
                },
                _ => {
                    lemma_over_in_order(one.row, added(Value::Missing, names));
                },
            }
        }
    }
}

/// What the box gives of the rows of its input.
#[verifier::spinoff_prover]
proof fn lemma_box_rows(
    q: Asked,
    w: World,
    p: means::Plan,
    at: Scope,
    given: Seq<(Text, Type)>,
    args: Seq<BoxArgument>,
    rows_in: Tuples,
)
    requires
        p matches means::Plan::Opaque { call, inputs, rows, sets } && inputs.len() == 1 && rows
            == BoxRows::Each && sets == Some(keys_of(given)) && call.name == "parse-kv"@
            && arguments_say(args, call.args) && table(w, inputs[0], at.part(0)) == Ok::<
            Tuples,
            Stop,
        >(rows_in),
        says_what_is_around(q),
        w.env == q.env,
        all_harmless(args),
        forall|i: int| 0 <= i < rows_in.len() ==> in_order(#[trigger] rows_in[i].row),
    ensures
        row_by_row(rows_in.len(), keyed_at(q, given, bare_rows(rows_in)))(rows_of(table(w, p, at))),
        table(w, p, at) matches Ok(out) ==> forall|k: int|
            0 <= k < out.len() ==> in_order(#[trigger] out[k].row),
{
    if let means::Plan::Opaque { call, inputs, rows, sets } = p {
        box_is(w, p, at);
        lemma_one_table(w, inputs, at, rows_in);
        let found = seq![rows_in];
        let own = at.part(9);
        let f = |i: int|
            {
                let t = found[0][i];
                let here = own.on(i as nat, t.row);
                match arguments(w, call.args, here) {
                    Err(stop) => Err(stop),
                    Ok(a) => said_of_one(
                        reply(w.env, Ask { call, args: a, inputs: found, site: here.site }),
                        rows is Some,
                        sets,
                        t,
                    ),
                }
            };
        assert(table(w, p, at) == each_row(rows_in.len(), f)) by {
            reveal(answered);
        }
        let before = bare_rows(rows_in);
        let pick = |i: int| rows_of(f(i));
        assert forall|i: int| 0 <= i < rows_in.len() implies keyed_at(q, given, before)(
            i,
            #[trigger] pick(i),
        ) && (f(i) matches Ok(t) ==> forall|k: int|
            0 <= k < t.len() ==> in_order(#[trigger] t[k].row)) by {
            let t = rows_in[i];
            let here = own.on(i as nat, t.row);
            lemma_never_stops(q, w, args, call.args, here);
            let a = arguments(w, call.args, here)->Ok_0;
            let ask = Ask { call, args: a, inputs: found, site: here.site };
            lemma_one_row(q, given, before, i, ask, t);
        }
        assert forall|i: int| 0 <= i < rows_in.len() implies (#[trigger] f(i) matches Ok(t)
            ==> forall|k: int| 0 <= k < t.len() ==> in_order(#[trigger] t[k].row)) by {
            let seen = pick(i);
        }
        lemma_rows_in_turn(rows_in.len(), f, pick);
        assert(picks(rows_in.len(), keyed_at(q, given, before), pick, rows_of(table(w, p, at))));
    }
}

/// The one table of a plan over one.
proof fn lemma_one_table(w: World, inputs: Seq<means::Plan>, at: Scope, found: Tuples)
    requires
        inputs.len() == 1,
        table(w, inputs[0], at.part(0)) == Ok::<Tuples, Stop>(found),
    ensures
        tables(w, inputs, at) == Ok::<Seq<Tuples>, Stop>(seq![found]),
{
    reveal(tables);
    assert forall|f: spec_fn(int) -> Fate<Tuples>|
        f(0) == Ok::<Tuples, Stop>(found) implies #[trigger] each(1, f) == Ok::<Seq<Tuples>, Stop>(
        seq![found],
    ) by {
        lemma_each(1, f);
        assert(each(1, f)->Ok_0 =~= seq![found]);
    }
}

/// A stop of the one input stops the box.
proof fn lemma_box_stops(w: World, p: means::Plan, at: Scope, stop: Stop)
    requires
        p matches means::Plan::Opaque { call, inputs, rows, sets } && inputs.len() == 1 && rows
            == BoxRows::Each && table(w, inputs[0], at.part(0)) == Err::<Tuples, Stop>(stop),
    ensures
        table(w, p, at) == Err::<Tuples, Stop>(stop),
{
    if let means::Plan::Opaque { call, inputs, rows, sets } = p {
        box_is(w, p, at);
        reveal(tables);
        assert forall|f: spec_fn(int) -> Fate<Tuples>|
            f(0) == Err::<Tuples, Stop>(stop) implies #[trigger] each(1, f) == Err::<
            Seq<Tuples>,
            Stop,
        >(stop) by {
            reveal_with_fuel(each, 2);
        }
    }
}

// ------------------------------------------------------------------ the columns
/// A column set keeps the names plain.
proof fn lemma_plain_set(columns: Seq<(Text, Type)>, more: Seq<(Text, Type)>, n: nat)
    requires
        plain_names(columns),
        plain_names(more),
    ensures
        plain_names(set_columns(columns, more, n)),
    decreases n,
{
    if 0 < n <= more.len() {
        let less = set_columns(columns, more, (n - 1) as nat);
        lemma_plain_set(columns, more, (n - 1) as nat);
        let (name, ty) = more[n - 1];
        assert(doubled(more[n - 1].0) == more[n - 1].0);
        let made = set_column(less, name, ty);
        assert forall|m: int| 0 <= m < made.len() implies doubled((#[trigger] made[m]).0)
            == made[m].0 by {
            if m < less.len() {
                assert(doubled(less[m].0) == less[m].0);
            }
        }
    }
}

/// Where no column is kept under another name, each is kept under its own.
proof fn lemma_all_plainly(t: Tabled)
    requires
        t.stored == Map::<Text, Text>::empty(),
    ensures
        plainly_kept(t).columns == t.columns,
{
    let keep = |c: (Text, Type)| !t.stored.dom().contains(c.0);
    assert forall|i: int| 0 <= i < t.columns.len() implies keep(#[trigger] t.columns[i]) by {}
    lemma_keeps_all(t.columns, keep);
}

proof fn lemma_keeps_all<T>(of: Seq<T>, keep: spec_fn(T) -> bool)
    requires
        forall|i: int| 0 <= i < of.len() ==> keep(#[trigger] of[i]),
    ensures
        of.filter(keep) == of,
    decreases of.len(),
{
    reveal(Seq::filter);
    if of.len() > 0 {
        let less = of.drop_last();
        assert forall|i: int| 0 <= i < less.len() implies keep(#[trigger] less[i]) by {
            assert(less[i] == of[i]);
        }
        lemma_keeps_all(less, keep);
        assert(keep(of[of.len() - 1]));
        assert(of.filter(keep) =~= of);
    }
}

/// With no text to set, the rows are as they were.
proof fn lemma_no_texts(rows: Seq<Record>)
    ensures
        with_texts(Seq::<Kept>::empty(), rows) == rows,
{
    let none = Seq::<Kept>::empty();
    assert forall|i: int| 0 <= i < rows.len() implies #[trigger] with_texts(none, rows)[i]
        == rows[i] by {
        let set = Seq::new(
            none.len(),
            |k: int| (none[k].name, super::meaning::tables::kept_value(none[k], rows[i])),
        );
        assert(set =~= Seq::<(Text, Value)>::empty());
        assert(over(rows[i], set) == rows[i]);
    }
    assert(with_texts(none, rows) =~= rows);
}

// ------------------------------------------------------------------ the stage
/// Whether a `parse-kv` of a table is covered: each column that it declares has a name of its
/// own, and no name begins with `$`.
pub(in crate::kql) open spec fn covers_keyed(
    q: Asked,
    t: Tabled,
    given: Seq<(Text, Type)>,
) -> bool {
    &&& forall|i: int, j: int|
        0 <= i < j < given.len() ==> (#[trigger] given[i]).0 != (#[trigger] given[j]).0
    &&& plain_names(given)
    &&& plain_names(t.columns)
    &&& says_what_is_around(q)
}

/// Whether the environment says something of each `let` and each call that a box is told of.
/// They are written for the person who answers for it, and the row goes with one that fails.
pub(in crate::kql) open spec fn says_what_is_around(q: Asked) -> bool {
    forall|ask: Ask| #[trigger]
        (q.env.boxes)(ask) is Gives || !(ask.call.name == "let"@ || ask.call.name == "call"@)
}

/// What the walk of a `parse-kv` promises.
pub(in crate::kql) open spec fn walks_keyed(
    before: Kql,
    from: Table,
    after: Kql,
    to: Table,
    given: Seq<(String, Type)>,
) -> bool {
    forall|s: Stage|
        (s.is matches Does::ParseKv(of) && of@ == given) ==> #[trigger] walks_stage(
            before,
            from,
            after,
            to,
            s,
        )
}

/// What the walk did: the box over the table before, the columns it may write, the columns of
/// the table, and then the texts.
pub(in crate::kql) proof fn lemma_keyed(
    k: Kql,
    from: Table,
    after: Kql,
    to: Table,
    set: Table,
    given: Seq<(String, Type)>,
    boxed: formal::Json,
    names: Seq<String>,
)
    requires
        after.s == k.s,
        after.work >= k.work,
        reads_alike(k, after),
        set.open == from.open,
        set.order@.len() == 0,
        set.split@.len() == 0,
        set.copies.keeps_none(),
        from.copies.keeps_none() && from.order@.len() == 0 ==> {
            &&& known(set.columns@) == set_columns(
                known(from.columns@),
                columns_of(given),
                given.len(),
            )
            &&& is_box_over(boxed, "parse-kv"@, from.plan, BoxRows::Each)
        },
        put_in(boxed, "sets"@, listed(names), set.plan.formal()),
        names_of_texts(names) == keys_of(columns_of(given)),
        to == (Table { plan: to.plan, ..set }),
        puts_texts(*after.names, set.plan.formal(), known(set.columns@), to.plan.formal()),
    ensures
        walks_keyed(k, from, after, to, given),
{
    assert forall|s: Stage|
        (s.is matches Does::ParseKv(of) && of@ == given) implies #[trigger] walks_stage(
        k,
        from,
        after,
        to,
        s,
    ) by {
        assert forall|q: Asked, w: World, t: Tabled|
            #![trigger at_work(k, from, q, t), sees(q, w)]
            at_work(k, from, q, t) && sees(q, w) && covers_stage(q, t, s) implies carries(
            k,
            from,
            after,
            to,
            q,
            t,
            after_stage(q, t, s),
        ) by {
            let of = columns_of(given);
            let u = after_stage(q, t, s);
            assert(u.columns == set_columns(t.columns, of, of.len()));
            assert(u.stored =~= Map::<Text, Text>::empty());
            assert(u.open == t.open);
            lemma_knows_on(k, after, q);
            assert(at_work(after, to, q, u));
            if stands(k, from, q, t) {
                lemma_keyed_gives(
                    k,
                    from,
                    q,
                    t,
                    of,
                    boxed,
                    names,
                    set.plan.formal(),
                    to.plan.formal(),
                    *after.names,
                    u,
                );
            }
        }
    }
}

/// The plan of a `parse-kv` gives what the meaning allows of it.
#[verifier::spinoff_prover]
proof fn lemma_keyed_gives(
    k: Kql,
    from: Table,
    q: Asked,
    t: Tabled,
    given: Seq<(Text, Type)>,
    boxed: formal::Json,
    names: Seq<String>,
    written: formal::Json,
    r: formal::Json,
    set_names: std::collections::BTreeSet<String>,
    u: Tabled,
)
    requires
        stands(k, from, q, t),
        covers_keyed(q, t, given),
        t.stored == Map::<Text, Text>::empty(),
        is_box_over(boxed, "parse-kv"@, from.plan, BoxRows::Each),
        put_in(boxed, "sets"@, listed(names), written),
        names_of_texts(names) == keys_of(given),
        puts_texts(set_names, written, u.columns, r),
        q.names == names_of_query(set_names),
        u.columns == set_columns(t.columns, given, given.len()),
        u.beside == t.beside,
        u.stored == Map::<Text, Text>::empty(),
        u.may == then(
            t.may,
            |rows: Seq<Record>|
                keyed_rows(q, given, texts_kept(q, plainly_kept(keyed_shape(t, given))), rows),
        ),
    ensures
        gives(r, k.s.named(), q, u),
{
    let shape = keyed_shape(t, given);
    assert(shape.stored =~= Map::<Text, Text>::empty());
    assert(shape.columns == u.columns);
    lemma_all_plainly(shape);
    let kept = texts_among(q.names, u.columns, u.columns.len());
    assert(texts_kept(q, plainly_kept(shape)) == kept);
    lemma_plain_set(t.columns, given, given.len());
    reveal(gives);
    assert forall|w: World, p: means::Plan, at: Scope|
        says_plan(r, p) && runs(q, w, k.s.named()) && stood(u, at) implies #[trigger] gives_so(
        q,
        u,
        w,
        p,
        at,
    ) by {
        if kept.len() == 0 {
            lemma_box_gives(
                q,
                w,
                t,
                u,
                given,
                boxed,
                names,
                written,
                from.plan,
                k.s.named(),
                p,
                at,
                kept,
            );
            if let Ok(out) = table(w, p, at) {
                assert(kept =~= Seq::<Kept>::empty());
                lemma_no_texts(bare_rows(out));
            }
        } else {
            let set = choose|set: Seq<(String, Term)>| #[trigger]
                sets_kept(set, kept) && is_node(
                    r,
                    "map"@,
                    seq![("input"@, written), ("set"@, crate::made::each_pair(set))],
                );
            lemma_map_read(r, written, set, p);
            let input = *p->Map_input;
            lemma_box_gives(
                q,
                w,
                t,
                u,
                given,
                boxed,
                names,
                written,
                from.plan,
                k.s.named(),
                input,
                at.part(0),
                kept,
            );
            lemma_kept_over(w, p, at, set, kept);
        }
    }
}

/// The box gives, with the texts set, what the meaning allows.
#[verifier::spinoff_prover]
proof fn lemma_box_gives(
    q: Asked,
    w: World,
    t: Tabled,
    u: Tabled,
    given: Seq<(Text, Type)>,
    boxed: formal::Json,
    names: Seq<String>,
    written: formal::Json,
    input: Plan,
    named: Seq<(Text, formal::Json)>,
    p: means::Plan,
    at: Scope,
    kept: Seq<Kept>,
)
    requires
        gives(input.formal(), named, q, t),
        says_what_is_around(q),
        is_box_over(boxed, "parse-kv"@, input, BoxRows::Each),
        put_in(boxed, "sets"@, listed(names), written),
        names_of_texts(names) == keys_of(given),
        says_plan(written, p),
        runs(q, w, named),
        stood(t, at),
        kept == texts_among(q.names, u.columns, u.columns.len()),
        u.stored == Map::<Text, Text>::empty(),
        plain_names(u.columns),
        u.may == then(t.may, |rows: Seq<Record>| keyed_rows(q, given, kept, rows)),
    ensures
        match table(w, p, at) {
            Err(stop) => (u.may)(Err(stop)),
            Ok(out) => (u.may)(Ok(set_in(kept, bare_rows(out)))) && all_fit(
                q,
                u,
                set_in(kept, bare_rows(out)),
            ),
        },
{
    let of = choose|of: Boxed|
        #![trigger is_box_of(boxed, of, input, BoxRows::Each)]
        is_box_of(boxed, of, input, BoxRows::Each) && of.name@ == "parse-kv"@ && all_harmless(
            of.args@,
        );
    let rows_word = BoxRows::Each;
    let node = choose|node: formal::Json| #[trigger]
        is_node(
            node,
            "box"@,
            of.says().insert(1, ("inputs"@, listed(seq![input]))).push(
                ("rows"@, rows_word.formal()),
            ),
        ) && dressed(boxed, node);
    lemma_placed_box_says(
        of,
        listed(seq![input]),
        rows_word.formal(),
        Some(listed(names)),
        node,
        boxed,
        written,
        p,
    );
    lemma_read_box(of, written, input, names, p);
    if let means::Plan::Opaque { call, inputs, rows, sets } = p {
        let under = at.part(0);
        assert(stood(t, under));
        super::staged::lemma_gives(input.formal(), named, q, t, w, inputs[0], under);
        match table(w, inputs[0], under) {
            Err(stop) => {
                lemma_box_stops(w, p, at, stop);
                assert((t.may)(Err(stop)));
                assert((u.may)(Err::<Seq<Record>, Stop>(stop)));
            },
            Ok(rows_in) => {
                let before = bare_rows(rows_in);
                assert forall|i: int| 0 <= i < rows_in.len() implies in_order(
                    #[trigger] rows_in[i].row,
                ) by {
                    assert(super::staged::fits_row(q, t, before[i]));
                }
                lemma_box_rows(q, w, p, at, given, of.args@, rows_in);
                let step = |rows: Seq<Record>| keyed_rows(q, given, kept, rows);
                let texts = |rows: Seq<Record>|
                    super::meaning::tables::rows::exactly(Ok(with_texts(kept, rows)));
                let by_row = row_by_row(before.len(), keyed_at(q, given, before));
                assert((t.may)(Ok(before)));
                let h = rows_of(table(w, p, at));
                assert(by_row(h));
                match table(w, p, at) {
                    Err(stop) => {
                        assert(then(by_row, texts)(Err::<Seq<Record>, Stop>(stop)));
                        assert(step(before) == then(by_row, texts));
                        assert((u.may)(Err::<Seq<Record>, Stop>(stop)));
                    },
                    Ok(out) => {
                        let made = set_in(kept, bare_rows(out));
                        assert(made == with_texts(kept, bare_rows(out)));
                        let f = Ok::<Seq<Record>, Stop>(made);
                        assert(texts(bare_rows(out))(f));
                        assert(then(by_row, texts)(f));
                        assert(step(before) == then(by_row, texts));
                        assert((u.may)(f));
                        assert forall|i: int| 0 <= i < made.len() implies super::staged::fits_row(
                            q,
                            u,
                            #[trigger] made[i],
                        ) by {
                            assert(in_order(out[i].row));
                            lemma_texts_fit(q, u, bare_rows(out)[i]);
                        }
                    },
                }
            },
        }
    }
}

/// The node of the box, written with its columns, is read as that box.
proof fn lemma_read_box(of: Boxed, j: formal::Json, input: Plan, names: Seq<String>, p: means::Plan)
    requires
        crate::made::nodes::box_node_says(of, j, p),
        opentide_semantics::canonical::get(j, "inputs"@) == Some(listed(seq![input])),
        opentide_semantics::canonical::get(j, "rows"@) == Some(BoxRows::Each.formal()),
        opentide_semantics::canonical::get(j, "sets"@) == Some(listed(names)),
    ensures
        p matches means::Plan::Opaque { call, inputs, rows, sets } && box_says(of, call)
            && inputs.len() == 1 && says_plan(input.formal(), inputs[0]) && rows == BoxRows::Each
            && sets == Some(names_of_texts(names)),
{
    lemma_rows(BoxRows::Each);
    lemma_names(names);
    if let means::Plan::Opaque { call, inputs, rows, sets } = p {
        assert(listed(seq![input])->List_0[0] == input.formal());
    }
}

} // verus!
