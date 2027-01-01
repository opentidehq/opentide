//! What the parts of a node read in two worlds that differ only in the events
//! of their runs: the same, once each term and each predicate is.

use vstd::prelude::*;

use crate::env::*;
#[cfg(verus_keep_ghost)]
use crate::function::call;
#[cfg(verus_keep_ghost)]
use crate::lineage::each_same;
use crate::meaning::World;
#[cfg(verus_keep_ghost)]
use crate::meaning::*;
use crate::module::*;
#[cfg(verus_keep_ghost)]
use crate::near::{lemma_arguments_by, lemma_terms_by};
#[cfg(verus_keep_ghost)]
use crate::part;
use crate::part::{Part, Parts};
#[cfg(verus_keep_ghost)]
use crate::part::{
    Role, aggregate_own, aggregate_parts, call_parts, each_aggregate, each_argument, each_order,
    each_update, frame_terms, key_terms, maybe_term, one_predicate, one_term, order_terms,
    set_terms, some_terms,
};
use crate::sequence::StepOf;
#[cfg(verus_keep_ghost)]
use crate::test::test;
use crate::value::*;
use crate::words::BoxRows;

verus! {

/// Whether a part, a term or a predicate, is the same everywhere.
pub open spec fn same_part(w: World, v: World, of: Part) -> bool {
    match of {
        Part::Term(x) => forall|at: Scope| #[trigger] term(w, x, at) == term(v, x, at),
        Part::Predicate(p) => forall|at: Scope| #[trigger] pred(w, p, at) == pred(v, p, at),
        _ => true,
    }
}

/// Whether all of these are.
pub open spec fn same_parts(w: World, v: World, of: Parts) -> bool {
    forall|i: int| 0 <= i < of.len() ==> same_part(w, v, (#[trigger] of[i]).0)
}

/// Two lots of parts are the same everywhere together exactly when each lot is.
pub broadcast proof fn same_and(w: World, v: World, a: Parts, b: Parts)
    ensures
        #[trigger] same_parts(w, v, a + b) <==> same_parts(w, v, a) && same_parts(w, v, b),
{
    hide(same_part);
    if same_parts(w, v, a + b) {
        assert forall|i: int| 0 <= i < a.len() implies same_part(w, v, (#[trigger] a[i]).0) by {
            assert((a + b)[i] == a[i]);
        }
        assert forall|i: int| 0 <= i < b.len() implies same_part(w, v, (#[trigger] b[i]).0) by {
            assert((a + b)[a.len() + i] == b[i]);
        }
    }
}

/// Where the parts of all the lists are the same everywhere, so are those of each list.
pub proof fn same_flat(w: World, v: World, of: Seq<Parts>)
    requires
        same_parts(w, v, of.flatten()),
    ensures
        forall|i: int| 0 <= i < of.len() ==> same_parts(w, v, #[trigger] of[i]),
    decreases of.len(),
{
    hide(same_parts);
    if of.len() > 0 {
        let rest = of.drop_first();
        same_and(w, v, of.first(), rest.flatten());
        same_flat(w, v, rest);
        assert forall|i: int| 0 <= i < of.len() implies same_parts(w, v, #[trigger] of[i]) by {
            if i > 0 {
                assert(rest[i - 1] == of[i]);
            }
        }
    }
}

/// `each_row` of what is the same one by one is the same.
pub broadcast proof fn each_row_same<T>(
    n: nat,
    f: spec_fn(int) -> Fate<Seq<T>>,
    g: spec_fn(int) -> Fate<Seq<T>>,
)
    requires
        forall|i: int| 0 <= i < n ==> #[trigger] f(i) == g(i),
    ensures
        #[trigger] each_row(n, f) == #[trigger] each_row(n, g),
    decreases n,
{
    if n > 0 {
        each_row_same((n - 1) as nat, f, g);
    }
}

/// What a box makes of a row.
spec fn answer_row(
    w: World,
    of: Opaque,
    inputs: Seq<Table>,
    rows: BoxRows,
    names: Option<Seq<Text>>,
    at: Scope,
    i: int,
) -> Fate<Table> {
    let t = inputs[0][i];
    let here = at.on(i as nat, t.row);
    match arguments(w, of.args, here) {
        Err(stop) => Err(stop),
        Ok(args) => said_of_one(
            reply(w.env, Ask { call: of, args, inputs, site: here.site }),
            rows is Some,
            names,
            t,
        ),
    }
}

/// A box that answers row by row, by what it makes of each.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn answered_rows(
    w: World,
    of: Opaque,
    inputs: Seq<Table>,
    rows: BoxRows,
    names: Option<Seq<Text>>,
    at: Scope,
)
    requires
        !(rows is Any || inputs.len() == 0),
    ensures
        answered(w, of, inputs, rows, names, at) == each_row(
            inputs[0].len(),
            |i: int| answer_row(w, of, inputs, rows, names, at, i),
        ),
{
    reveal(answered);
    reveal(arguments);
    broadcast use each_row_same;

}

/// One that answers all at once, by its arguments.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn answered_once(
    w: World,
    of: Opaque,
    inputs: Seq<Table>,
    rows: BoxRows,
    names: Option<Seq<Text>>,
    at: Scope,
)
    requires
        rows is Any || inputs.len() == 0,
    ensures
        answered(w, of, inputs, rows, names, at) == match arguments(w, of.args, at) {
            Err(stop) => Err(stop),
            Ok(args) => said_of_all(
                reply(w.env, Ask { call: of, args, inputs, site: at.site }),
                names,
                inputs,
            ),
        },
{
    reveal(answered);
    reveal(arguments);
}

/// One of them is.
pub proof fn same_one(w: World, v: World, of: Parts, i: int)
    requires
        same_parts(w, v, of),
        0 <= i < of.len(),
    ensures
        same_part(w, v, of[i].0),
{
}

/// Terms.
#[verifier::spinoff_prover]
pub proof fn reads_same(w: World, v: World, of: Seq<Term>)
    requires
        w.env == v.env,
        same_parts(w, v, some_terms(of)),
    ensures
        reads(w, of) == reads(v, of),
{
    hide(same_parts);
    reveal(reads);
    reveal(term);

    assert forall|i: int| 0 <= i < of.len() implies reads(w, of)[i] == #[trigger] reads(
        v,
        of,
    )[i] by {
        same_one(w, v, some_terms(of), i);
        assert forall|at: Scope| #[trigger] reads(w, of)[i](at) == reads(v, of)[i](at) by {
            assert(term(w, of[i], at) == term(v, of[i], at));
        }
        assert(reads(w, of)[i] =~= reads(v, of)[i]);
    }
    assert(reads(w, of) =~= reads(v, of));
}

/// Columns that are set.
#[verifier::spinoff_prover]
pub proof fn sets_same(w: World, v: World, of: Seq<(Text, Term)>)
    requires
        w.env == v.env,
        same_parts(w, v, set_terms(of)),
    ensures
        sets(w, of) == sets(v, of),
{
    hide(same_parts);
    reveal(sets);
    reveal(term);

    assert forall|i: int| 0 <= i < of.len() implies sets(w, of)[i] == #[trigger] sets(v, of)[i] by {
        same_one(w, v, set_terms(of), i);
        assert forall|at: Scope| #[trigger] sets(w, of)[i].1(at) == sets(v, of)[i].1(at) by {
            assert(term(w, of[i].1, at) == term(v, of[i].1, at));
        }
        assert(sets(w, of)[i].1 =~= sets(v, of)[i].1);
    }
    assert(sets(w, of) =~= sets(v, of));
}

/// A predicate that may be left out.
#[verifier::spinoff_prover]
pub proof fn says_same(w: World, v: World, p: Option<Predicate>)
    requires
        p matches Some(of) ==> same_part(w, v, Part::Predicate(of)),
    ensures
        says(w, p) == says(v, p),
{
    reveal(says);
    reveal(pred);

    if let Some(of) = p {
        assert forall|at: Scope| #[trigger] says(w, p)->0(at) == says(v, p)->0(at) by {
            assert(pred(w, of, at) == pred(v, of, at));
        }
        assert(says(w, p)->0 =~= says(v, p)->0);
    }
}

/// The keys of an order.
#[verifier::spinoff_prover]
pub proof fn by_same(w: World, v: World, of: Seq<OrderKey>)
    requires
        w.env == v.env,
        same_parts(w, v, key_terms(of)),
    ensures
        by(w, of) == by(v, of),
{
    hide(same_parts);
    reveal(by);
    reveal(term);

    assert forall|i: int| 0 <= i < of.len() implies by(w, of)[i] == #[trigger] by(v, of)[i] by {
        same_one(w, v, key_terms(of), i);
        assert forall|at: Scope| #[trigger] (by(w, of)[i].term)(at) == (by(v, of)[i].term)(at) by {
            assert(term(w, of[i].by, at) == term(v, of[i].by, at));
        }
        assert((by(w, of)[i].term) =~= (by(v, of)[i].term));
    }
    assert(by(w, of) =~= by(v, of));
}

/// An order.
#[verifier::spinoff_prover]
pub proof fn ordering_same(w: World, v: World, order: Choice<Seq<OrderKey>>)
    requires
        w.env == v.env,
        same_parts(w, v, order_terms(order)),
    ensures
        ordering(w, order) == ordering(v, order),
{
    hide(same_parts);
    reveal(ordering);
    reveal(by);

    match order {
        Choice::Set(keys) => by_same(w, v, keys),
        Choice::Open(open) => match open.candidates {
            Some(of) => {
                same_flat(w, v, each_order(of));
                let nth = candidate(w.env, open);
                if 0 <= nth < of.len() {
                    assert(each_order(of)[nth] == key_terms(of[nth]));
                    by_same(w, v, of[nth]);
                }
            },
            None => {
                let ours = ordering(w, order)[0].term;
                let theirs = ordering(v, order)[0].term;
                assert(ours =~= theirs);
            },
        },
    }
}

/// Keys.
#[verifier::spinoff_prover]
pub proof fn keyed_same(w: World, v: World, k: Keyed)
    requires
        w.env == v.env,
        same_parts(w, v, some_terms(k.terms)),
    ensures
        keyed(w, k) == keyed(v, k),
{
    hide(same_parts);
    reveal(missing_key);
    reveal(keyed);
    reveal(reads);

    reads_same(w, v, k.terms);
}

/// An aggregate.
#[verifier::spinoff_prover]
pub proof fn agg_same(w: World, v: World, a: Aggregate)
    requires
        w.env == v.env,
        same_parts(w, v, aggregate_own(a)),
    ensures
        agg(w, a) == agg(v, a),
{
    hide(same_parts);
    reveal(agg);
    reveal(ordering);
    reveal(says);
    reveal(term);
    broadcast use same_and;

    if let Some(p) = a.condition {
        same_one(w, v, seq![(Part::Predicate(p), seq![Role::Optional])], 0);
    }
    says_same(w, v, a.condition);
    if let Some(order) = a.order {
        ordering_same(w, v, order);
    }
    if let Some(x) = a.of {
        same_one(w, v, maybe_term(a.of), 0);
        assert forall|at: Scope| #[trigger] (agg(w, a).of->0)(at) == (agg(v, a).of->0)(at) by {
            assert(term(w, x, at) == term(v, x, at));
        }
        assert((agg(w, a).of->0) =~= (agg(v, a).of->0));
    }
}

/// Aggregates.
#[verifier::spinoff_prover]
pub proof fn aggs_same(w: World, v: World, of: Seq<Aggregate>)
    requires
        w.env == v.env,
        same_parts(w, v, aggregate_parts(of)),
    ensures
        aggs(w, of) == aggs(v, of),
{
    hide(same_parts);
    reveal(aggs);
    reveal(agg);

    assert forall|i: int| 0 <= i < of.len() implies aggs(w, of)[i] == #[trigger] aggs(v, of)[i] by {
        same_flat(w, v, each_aggregate(of));
        assert(each_aggregate(of)[i] == aggregate_own(of[i]));
        agg_same(w, v, of[i]);
    }
    assert(aggs(w, of) =~= aggs(v, of));
}

/// A frame.
#[verifier::spinoff_prover]
pub proof fn frame_same(w: World, v: World, f: Frame)
    requires
        w.env == v.env,
        same_parts(w, v, frame_terms(f)),
    ensures
        frame(w, f) == frame(v, f),
{
    hide(same_parts);
    reveal(frame);
    reveal(term);

    if let Frame::Span { of, .. } = f {
        same_one(w, v, frame_terms(f), 0);
        assert forall|at: Scope| #[trigger]
            ((frame(w, f).span->0).0)(at) == ((frame(v, f).span->0).0)(at) by {
            assert(term(w, of, at) == term(v, of, at));
        }
        assert(((frame(w, f).span->0).0) =~= ((frame(v, f).span->0).0));
    }
}

/// The steps of a scan.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn moves_same(w: World, v: World, of: Seq<(Predicate, Seq<(Text, Term)>)>)
    requires
        w.env == v.env,
        same_parts(w, v, each_update(of).flatten()),
    ensures
        moves(w, of) == moves(v, of),
{
    hide(same_parts);
    reveal(moves);
    reveal(sets);
    reveal(pred);

    assert forall|i: int| 0 <= i < of.len() implies moves(w, of)[i] == #[trigger] moves(
        v,
        of,
    )[i] by {
        same_flat(w, v, each_update(of));
        assert(each_update(of)[i] == one_predicate(of[i].0) + set_terms(of[i].1));
        same_and(w, v, one_predicate(of[i].0), set_terms(of[i].1));
        same_one(w, v, one_predicate(of[i].0), 0);
        sets_same(w, v, of[i].1);
        assert forall|at: Scope| #[trigger] moves(w, of)[i].0(at) == moves(v, of)[i].0(at) by {
            assert(pred(w, of[i].0, at) == pred(v, of[i].0, at));
        }
        assert(moves(w, of)[i].0 =~= moves(v, of)[i].0);
    }
    assert(moves(w, of) =~= moves(v, of));
}

/// Plans.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn tables_same(w: World, v: World, of: Seq<Plan>, at: Scope)
    requires
        forall|i: int|
            0 <= i < of.len() ==> table(w, #[trigger] of[i], at.part(i as nat)) == table(
                v,
                of[i],
                at.part(i as nat),
            ),
    ensures
        tables(w, of, at) == tables(v, of, at),
{
    reveal(tables);
    reveal(table);

    let n = of.len();
    assert forall|f: spec_fn(int) -> Fate<Table>, g: spec_fn(int) -> Fate<Table>|
        #![trigger each(n, f), each(n, g)]
        (forall|i: int| 0 <= i < n ==> #[trigger] f(i) == g(i)) implies each(n, f) == each(
        n,
        g,
    ) by {
        each_same(n, f, g);
    }
}

/// A step.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn step_same(w: World, v: World, s: Step, at: Scope)
    requires
        w.env == v.env,
        table(w, *s.input, at) == table(v, *s.input, at),
        same_parts(w, v, some_terms(s.by)),
        s.condition matches Some(p) ==> same_part(w, v, Part::Predicate(p)),
    ensures
        step(w, s, at) == step(v, s, at),
{
    hide(same_parts);
    reveal(step);
    reveal(reads);
    reveal(says);
    reveal(table);

    reads_same(w, v, s.by);
    says_same(w, v, s.condition);
}

/// The steps of a sequence.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn steps_same(w: World, v: World, of: Seq<Step>, at: Scope)
    requires
        forall|i: int|
            0 <= i < of.len() ==> step(w, #[trigger] of[i], at.part(i as nat)) == step(
                v,
                of[i],
                at.part(i as nat),
            ),
    ensures
        steps(w, of, at) == steps(v, of, at),
{
    reveal(steps);
    reveal(step);

    let n = of.len();
    assert forall|f: spec_fn(int) -> Fate<StepOf>, g: spec_fn(int) -> Fate<StepOf>|
        #![trigger each(n, f), each(n, g)]
        (forall|i: int| 0 <= i < n ==> #[trigger] f(i) == g(i)) implies each(n, f) == each(
        n,
        g,
    ) by {
        each_same(n, f, g);
    }
}

/// The values of some terms.
#[verifier::spinoff_prover]
pub proof fn terms_same(w: World, v: World, of: Seq<Term>, at: Scope)
    requires
        same_parts(w, v, some_terms(of)),
    ensures
        terms(w, of, at) == terms(v, of, at),
{
    hide(same_parts);

    assert forall|i: int| 0 <= i < of.len() implies term(w, #[trigger] of[i], at.part(i as nat))
        == term(v, of[i], at.part(i as nat)) by {
        same_one(w, v, some_terms(of), i);
        assert(some_terms(of)[i].0 == Part::Term(of[i]));
    }
    lemma_terms_by(w, v, of, at, at);
}

/// The arguments of a box.
#[verifier::spinoff_prover]
pub proof fn arguments_same(w: World, v: World, of: Seq<Argument>, at: Scope)
    requires
        same_parts(w, v, each_argument(of).flatten()),
    ensures
        arguments(w, of, at) == arguments(v, of, at),
{
    hide(same_parts);

    same_flat(w, v, each_argument(of));
    assert forall|i: int| 0 <= i < of.len() implies ((#[trigger] of[i]) matches Argument::Term(_, x)
        ==> term(w, x, at.part(i as nat)) == term(v, x, at.part(i as nat))) by {
        if let Argument::Term(_, x) = of[i] {
            assert(each_argument(of)[i] == one_term(x));
            same_one(w, v, one_term(x), 0);
        }
    }
    lemma_arguments_by(w, v, of, at, at);
}

/// The rows of `values`.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn written_same(w: World, v: World, columns: Seq<Text>, of: Seq<Seq<Term>>, at: Scope)
    requires
        same_parts(w, v, part::each_row(of).flatten()),
    ensures
        written(w, columns, of, at) == written(v, columns, of, at),
{
    hide(same_parts);
    reveal(written);
    reveal(terms);

    same_flat(w, v, part::each_row(of));
    assert forall|i: int| 0 <= i < of.len() implies terms(w, #[trigger] of[i], at.part(i as nat))
        == terms(v, of[i], at.part(i as nat)) by {
        assert(part::each_row(of)[i] == some_terms(of[i]));
        terms_same(w, v, of[i], at.part(i as nat));
    }
    broadcast use each_row_same;

}

/// The answer of a box.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn answered_same(
    w: World,
    v: World,
    of: Opaque,
    inputs: Seq<Table>,
    rows: BoxRows,
    names: Option<Seq<Text>>,
    at: Scope,
)
    requires
        w.env == v.env,
        same_parts(w, v, call_parts(of)),
    ensures
        answered(w, of, inputs, rows, names, at) == answered(v, of, inputs, rows, names, at),
{
    hide(same_parts);

    broadcast use same_and;

    assert forall|x: Scope| #[trigger] arguments(w, of.args, x) == arguments(v, of.args, x) by {
        arguments_same(w, v, of.args, x);
    }
    if rows is Any || inputs.len() == 0 {
        answered_once(w, of, inputs, rows, names, at);
        answered_once(v, of, inputs, rows, names, at);
        assert(arguments(w, of.args, at) == arguments(v, of.args, at));
    } else {
        answered_rows(w, of, inputs, rows, names, at);
        answered_rows(v, of, inputs, rows, names, at);
        let ours = |i: int| answer_row(w, of, inputs, rows, names, at, i);
        let theirs = |i: int| answer_row(v, of, inputs, rows, names, at, i);
        assert forall|i: int| #[trigger] ours(i) == theirs(i) by {
            let here = at.on(i as nat, inputs[0][i].row);
            assert(arguments(w, of.args, here) == arguments(v, of.args, here));
        }
        assert(ours =~= theirs);
    }
}

} // verus!
