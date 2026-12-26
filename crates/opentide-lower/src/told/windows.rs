//! What the nodes that put tables one after the other, open a list into rows, or
//! set columns over a part of the rows give of their input's rows.
//!
//! What is proved: a `union` with no tag gives the rows of its inputs, one input
//! after the other. It stops only where an input does.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Table;
#[cfg(verus_keep_ghost)]
use opentide_semantics::equation::union_is;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::tables;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::with;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::*;

verus! {

// ---- `union`
/// What the input with this number gives, read in its own place.
pub open spec fn input_table(w: World, inputs: Seq<means::Plan>, at: Scope, i: int) -> Fate<Table> {
    table(w, inputs[i], at.part(i as nat))
}

/// The tables of the inputs, in their order, where each has one.
pub open spec fn input_tables(w: World, inputs: Seq<means::Plan>, at: Scope) -> Seq<Table> {
    Seq::new(inputs.len(), |i: int| input_table(w, inputs, at, i)->Ok_0)
}

/// "Every row of every input": a `union` with no tag gives the rows of its inputs,
/// one input after the other. It stops as the first input that stops does, and
/// only then.
pub proof fn lemma_union_tells(w: World, p: means::Plan, at: Scope)
    requires
        p matches means::Plan::Union { tag, .. } && tag is None,
    ensures
        p matches means::Plan::Union { inputs, .. } && {
            &&& (forall|i: int|
                0 <= i < inputs.len() ==> (#[trigger] input_table(w, inputs, at, i)) is Ok) ==> table(
                w,
                p,
                at,
            ) == Ok::<Table, Stop>(input_tables(w, inputs, at).flatten())
            &&& forall|i: int|
                0 <= i < inputs.len() && (#[trigger] input_table(w, inputs, at, i)) is Err && (forall|
                    j: int,
                |
                    0 <= j < i ==> (#[trigger] input_table(w, inputs, at, j)) is Ok) ==> table(w, p, at)
                    == Err::<Table, Stop>(input_table(w, inputs, at, i)->Err_0)
        },
{
    union_is(w, p, at);
    if let means::Plan::Union { inputs, tag } = p {
        let n = inputs.len();
        let f = |i: int|
            if 0 <= i < inputs.len() {
                table(w, inputs[i], at.part(i as nat))
            } else {
                Ok(Seq::empty())
            };
        assert(tables(w, inputs, at) == each(n, f)) by {
            reveal(opentide_semantics::meaning::tables);
        }
        assert forall|i: int| 0 <= i < n implies #[trigger] f(i) == input_table(w, inputs, at, i) by {}
        if forall|i: int| 0 <= i < n ==> (#[trigger] input_table(w, inputs, at, i)) is Ok {
            lemma_each(n, f);
            assert forall|i: int| 0 <= i < n implies (#[trigger] f(i)) is Ok by {
                assert(input_table(w, inputs, at, i) is Ok);
            }
            let found = each(n, f)->Ok_0;
            assert forall|i: int| 0 <= i < n implies #[trigger] found[i] == input_tables(
                w,
                inputs,
                at,
            )[i] by {
                assert(f(i) == Ok::<Table, Stop>(found[i]));
            }
            assert(found =~= input_tables(w, inputs, at));
            lemma_no_tag(found);
        }
        assert forall|i: int|
            0 <= i < n && (#[trigger] input_table(w, inputs, at, i)) is Err && (forall|j: int|
                0 <= j < i ==> (#[trigger] input_table(w, inputs, at, j)) is Ok) implies table(w, p, at)
            == Err::<Table, Stop>(input_table(w, inputs, at, i)->Err_0) by {
            assert(f(i) == input_table(w, inputs, at, i));
            assert forall|j: int| 0 <= j < i implies (#[trigger] f(j)) is Ok by {
                assert(input_table(w, inputs, at, j) is Ok);
            }
            lemma_first_stop(n, f, i);
        }
    }
}

/// The same of two inputs: the rows of the first, then those of the second.
pub proof fn lemma_union_two(w: World, p: means::Plan, at: Scope)
    requires
        p matches means::Plan::Union { inputs, tag } && tag is None && inputs.len() == 2,
    ensures
        p matches means::Plan::Union { inputs, .. } && table(w, p, at) == match (
            table(w, inputs[0], at.part(0)),
            table(w, inputs[1], at.part(1)),
        ) {
            (Err(stop), _) => Err(stop),
            (_, Err(stop)) => Err(stop),
            (Ok(first), Ok(second)) => Ok::<Table, Stop>(first + second),
        },
{
    lemma_union_tells(w, p, at);
    if let means::Plan::Union { inputs, tag } = p {
        let (a, b) = (input_table(w, inputs, at, 0), input_table(w, inputs, at, 1));
        if a is Ok && b is Ok {
            assert forall|i: int| 0 <= i < inputs.len() implies (#[trigger] input_table(
                w,
                inputs,
                at,
                i,
            )) is Ok by {
                assert(i == 0 || i == 1);
            }
            let found = input_tables(w, inputs, at);
            let (x, y) = (a->Ok_0, b->Ok_0);
            assert(found =~= Seq::<Table>::empty().push(x).push(y));
            Seq::<Table>::empty().lemma_flatten_push(x);
            Seq::<Table>::empty().push(x).lemma_flatten_push(y);
            assert(Seq::<Table>::empty().flatten() =~= Seq::<Tuple>::empty());
            assert(found.flatten() =~= x + y);
        } else if a is Err {
            assert(input_table(w, inputs, at, 0) is Err);
        } else {
            assert(input_table(w, inputs, at, 1) is Err);
        }
    }
}

/// With no tag, the rows of the tables are as they were.
proof fn lemma_no_tag(found: Seq<Table>)
    ensures
        nodes::union(found, None) == found.flatten(),
{
    reveal(opentide_semantics::nodes::union);
    let tag: Option<Text> = None;
    let same = Seq::new(
        found.len(),
        |i: int|
            found[i].map_values(
                |t: Tuple|
                    match tag {
                        Some(name) => Tuple { row: with(t.row, name, Value::Int(i)), ..t },
                        None => t,
                    },
            ),
    );
    assert(nodes::union(found, tag) == same.flatten());
    assert forall|i: int| 0 <= i < found.len() implies #[trigger] same[i] == found[i] by {
        assert(same[i] =~= found[i]);
    }
    assert(same =~= found);
}

/// What each number gives stops as the first of them that stops does.
proof fn lemma_first_stop<T>(n: nat, f: spec_fn(int) -> Fate<T>, i: int)
    requires
        0 <= i < n,
        f(i) is Err,
        forall|j: int| 0 <= j < i ==> (#[trigger] f(j)) is Ok,
    ensures
        each(n, f) == Err::<Seq<T>, Stop>(f(i)->Err_0),
    decreases n,
{
    let k = (n - 1) as nat;
    if i < k {
        lemma_first_stop(k, f, i);
    } else {
        lemma_each(k, f);
        assert forall|j: int| 0 <= j < k implies (#[trigger] f(j)) is Ok by {}
    }
}

} // verus!

/// Each lemma on a table of a few rows: an answer it allows and one it refuses.
#[cfg(verus_keep_ghost)]
mod sane {
    use super::*;

    verus! {

/// A row that only its number tells from another.
spec fn row(n: int) -> Tuple {
    Tuple { row: seq![("n"@, Value::Int(n))], behind: Set::empty() }
}

/// Two rows and then one are the three in that order, and in no other.
proof fn union_of_two(w: World, p: means::Plan, at: Scope)
    requires
        p matches means::Plan::Union { inputs, tag } && tag is None && inputs.len() == 2 && table(
            w,
            inputs[0],
            at.part(0),
        ) == Ok::<Table, Stop>(seq![row(1), row(2)]) && table(w, inputs[1], at.part(1)) == Ok::<
            Table,
            Stop,
        >(seq![row(3)]),
    ensures
        table(w, p, at) == Ok::<Table, Stop>(seq![row(1), row(2), row(3)]),
        table(w, p, at) != Ok::<Table, Stop>(seq![row(3), row(1), row(2)]),
{
    lemma_union_two(w, p, at);
    assert(seq![row(1), row(2)] + seq![row(3)] =~= seq![row(1), row(2), row(3)]);
    assert(row(1).row[0].1 != row(3).row[0].1);
    assert(seq![row(1), row(2), row(3)][0] != seq![row(3), row(1), row(2)][0]);
}

/// Where the first input stops, so does the node, whatever the second gives.
proof fn union_of_a_stop(w: World, p: means::Plan, at: Scope)
    requires
        p matches means::Plan::Union { inputs, tag } && tag is None && inputs.len() == 2 && table(
            w,
            inputs[0],
            at.part(0),
        ) == Err::<Table, Stop>(Stop::Run),
    ensures
        table(w, p, at) == Err::<Table, Stop>(Stop::Run),
        table(w, p, at) != Ok::<Table, Stop>(Seq::empty()),
{
    lemma_union_tells(w, p, at);
    if let means::Plan::Union { inputs, tag } = p {
        assert(input_table(w, inputs, at, 0) is Err);
    }
}

    } // verus!
}
