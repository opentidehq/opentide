//! The parts inside a part, each before what is in it, in the query's order.
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
#[cfg(verus_keep_ghost)]
use opentide_yaral::reading::Operator;
use opentide_yaral::reading::{Argument, Kind, Part};
use vstd::prelude::*;

verus! {

/// The values of the arguments that have one, in their order.
pub open spec fn values_of(args: Seq<Argument>) -> Seq<Part>
    decreases args.len(),
{
    if args.len() == 0 {
        Seq::empty()
    } else {
        match args.last().value {
            Some(value) => values_of(args.drop_last()).push(value),
            None => values_of(args.drop_last()),
        }
    }
}

/// Whether a part is a data table's column.
pub open spec fn is_column(part: Part) -> bool {
    part.is is Column
}

/// The parts right under a part, in their order. A column right under `in` is
/// left out.
pub open spec fn children(part: Part) -> Seq<Part> {
    match part.is {
        Kind::And(of) => of@,
        Kind::Or(of) => of@,
        Kind::If(of) => of@,
        Kind::Of(_, of) => of@,
        Kind::Array(of) => of@,
        Kind::Broken(of) => of@,
        Kind::Deep(of, _) => of@,
        Kind::Not(of) => seq![*of],
        Kind::Minus(of) => seq![*of],
        Kind::Each(_, of) => seq![*of],
        Kind::Compare(left, _, right, _) => seq![*left, *right],
        Kind::In(left, _, right, _) => (if is_column(*left) && left.at.start == part.at.start {
            Seq::empty()
        } else {
            seq![*left]
        }) + (if is_column(*right) {
            Seq::empty()
        } else {
            seq![*right]
        }),
        Kind::Math(first, rest) => seq![*first] + rest@.map_values(|one: (Operator, Part)| one.1),
        Kind::Call(call) => values_of(call.args@),
        Kind::Write(write) => values_of(write.args@),
        _ => Seq::empty(),
    }
}

/// A part and the parts in it: each before what is in it.
pub(super) open spec fn preorder(part: Part) -> Seq<Part>
    decreases part, 1nat, 0nat,
{
    seq![part] + preorders_under(part, children(part).len())
}

/// The preorders of the first `n` parts right under a part. Each is smaller
/// than the part ([`lemma_child_below`]).
pub(super) open spec fn preorders_under(part: Part, n: nat) -> Seq<Part>
    decreases part, 0nat, n,
{
    if 0 < n <= children(part).len() {
        preorders_under(part, (n - 1) as nat) + if is_smaller_than(children(part)[n - 1], part) {
            preorder(children(part)[n - 1])
        } else {
            Seq::empty()
        }
    } else {
        Seq::empty()
    }
}

/// The preorder of each of several parts, one after the other.
pub(super) open spec fn preorders(parts: Seq<Part>) -> Seq<Part>
    decreases parts.len(),
{
    if parts.len() == 0 {
        Seq::empty()
    } else {
        preorders(parts.drop_last()) + preorder(parts.last())
    }
}

/// An argument's value is under the arguments.
pub(super) proof fn lemma_value_below(args: Vec<Argument>, i: int)
    requires
        0 <= i < values_of(args@).len(),
    ensures
        is_smaller_than(values_of(args@)[i], args),
{
    lemma_value_of_one(args@, i);
    let k = choose|k: int|
        0 <= k < args@.len() && (#[trigger] args@[k]).value == Some(values_of(args@)[i]);
    assert(is_smaller_than(args@[k], args));
    assert(is_smaller_than(args@[k].value, args@[k]));
    assert(is_smaller_than(args@[k].value->0, args@[k].value));
}

pub(super) proof fn lemma_value_of_one(args: Seq<Argument>, i: int)
    requires
        0 <= i < values_of(args).len(),
    ensures
        exists|k: int|
            0 <= k < args.len() && (#[trigger] args[k]).value == Some(values_of(args)[i]),
    decreases args.len(),
{
    let rest = args.drop_last();
    if i < values_of(rest).len() {
        lemma_value_of_one(rest, i);
        let k = choose|k: int|
            0 <= k < rest.len() && (#[trigger] rest[k]).value == Some(values_of(rest)[i]);
        assert(args[k] == rest[k]);
    } else {
        assert(args[args.len() - 1] == args.last());
    }
}

/// Each part right under a part is smaller than it.
pub(super) proof fn lemma_child_below(part: Part, i: int)
    requires
        0 <= i < children(part).len(),
    ensures
        is_smaller_than(children(part)[i], part),
{
    let c = children(part)[i];
    match part.is {
        Kind::And(of) => assert(is_smaller_than(of@[i], of)),
        Kind::Or(of) => assert(is_smaller_than(of@[i], of)),
        Kind::If(of) => assert(is_smaller_than(of@[i], of)),
        Kind::Of(_, of) => assert(is_smaller_than(of@[i], of)),
        Kind::Array(of) => assert(is_smaller_than(of@[i], of)),
        Kind::Broken(of) => assert(is_smaller_than(of@[i], of)),
        Kind::Deep(of, _) => assert(is_smaller_than(of@[i], of)),
        Kind::Math(first, rest) => {
            if i > 0 {
                assert(c == rest@[i - 1].1);
                assert(is_smaller_than(rest@[i - 1], rest));
                assert(is_smaller_than(rest@[i - 1].1, rest@[i - 1]));
            }
        },
        Kind::Call(call) => lemma_value_below(call.args, i),
        Kind::Write(write) => lemma_value_below(write.args, i),
        _ => {},
    }
}

/// The preorder of a part is the part and then that of each part under it.
pub(super) proof fn lemma_preorder(part: Part)
    ensures
        preorder(part) == seq![part] + preorders(children(part)),
{
    lemma_preorders_under(part, children(part).len());
    assert(children(part).take(children(part).len() as int) =~= children(part));
}

proof fn lemma_preorders_under(part: Part, n: nat)
    requires
        n <= children(part).len(),
    ensures
        preorders_under(part, n) == preorders(children(part).take(n as int)),
    decreases n,
{
    if n == 0 {
        assert(children(part).take(0) =~= Seq::<Part>::empty());
    } else {
        lemma_preorders_under(part, (n - 1) as nat);
        lemma_child_below(part, n - 1);
        assert(children(part).take(n as int).drop_last() =~= children(part).take(n - 1));
    }
}

/// A reference more is its part more.
pub(super) broadcast proof fn lemma_pointed_push(parts: Seq<&Part>, part: &Part)
    ensures
        #[trigger] pointed(parts.push(part)) == pointed(parts).push(*part),
{
    assert(pointed(parts.push(part)) =~= pointed(parts).push(*part));
}

} // verus!
verus! {

/// What each reference of a list points to.
pub(super) open spec fn pointed(parts: Seq<&Part>) -> Seq<Part> {
    parts.map_values(|part: &Part| *part)
}

} // verus!
/// Puts the parts right under a part at the end of `out`, in their order.
#[verus_spec(
    ensures
        pointed(final(out)@) == pointed(old(out)@) + children(*part),
)]
pub(super) fn under<'p>(part: &'p Part, out: &mut Vec<&'p Part>) {
    proof! { broadcast use lemma_pointed_push; }
    proof_decl! { let ghost was = pointed(out@); }
    match &part.is {
        Kind::And(of)
        | Kind::Or(of)
        | Kind::If(of)
        | Kind::Of(_, of)
        | Kind::Array(of)
        | Kind::Broken(of)
        | Kind::Deep(of, _) => {
            let mut i = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    i <= of@.len(),
                    pointed(out@) == was + of@.take(i as int),
                decreases of@.len() - i,
            ))]
            while i < of.len() {
                out.push(&of[i]);
                proof! {
                    broadcast use lemma_pointed_push;
                    assert(of@.take(i + 1) =~= of@.take(i as int).push(of@[i as int]));
                }
                i += 1;
                proof! { assert(pointed(out@) =~= was + of@.take(i as int)); }
            }
            proof! { assert(of@.take(of@.len() as int) =~= of@); }
        }
        Kind::Not(of) | Kind::Minus(of) | Kind::Each(_, of) => {
            out.push(of);
            proof! { assert(pointed(out@) =~= was + children(*part)); }
        }
        Kind::Compare(left, _, right, _) => {
            out.push(left);
            out.push(right);
            proof! { assert(pointed(out@) =~= was + children(*part)); }
        }
        Kind::In(left, _, right, _) => {
            // `(%t.c) in %l`: a column in parentheses is not right under `in`.
            // What is right under it begins where it does.
            if !(matches!(left.is, Kind::Column(..)) && left.at.start == part.at.start) {
                out.push(left);
            }
            // The parser takes no parentheses on the right.
            if !matches!(right.is, Kind::Column(..)) {
                out.push(right);
            }
            proof! { assert(pointed(out@) =~= was + children(*part)); }
        }
        Kind::Math(first, rest) => {
            out.push(first);
            let mut i = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    i <= rest@.len(),
                    pointed(out@) == was + seq![**first] + rest@.map_values(
                        |one: (Operator, Part)| one.1,
                    ).take(i as int),
                decreases rest@.len() - i,
            ))]
            while i < rest.len() {
                out.push(&rest[i].1);
                proof! {
                    broadcast use lemma_pointed_push;
                    let all = rest@.map_values(|one: (Operator, Part)| one.1);
                    assert(all.take(i + 1) =~= all.take(i as int).push(rest@[i as int].1));
                }
                i += 1;
                proof! {
                    assert(pointed(out@) =~= was + seq![**first] + rest@.map_values(
                        |one: (Operator, Part)| one.1,
                    ).take(i as int));
                }
            }
            proof! {
                let all = rest@.map_values(|one: (Operator, Part)| one.1);
                assert(all.take(rest@.len() as int) =~= all);
                assert(pointed(out@) =~= was + children(*part));
            }
        }
        Kind::Call(call) => under_arguments(call.args.as_slice(), out),
        Kind::Write(write) => under_arguments(write.args.as_slice(), out),
        Kind::Field(_)
        | Kind::Column(..)
        | Kind::Variable(_)
        | Kind::Count(_)
        | Kind::Bound(_)
        | Kind::Word(_)
        | Kind::List(_)
        | Kind::Text(_)
        | Kind::Regex(_)
        | Kind::Int(_)
        | Kind::Real(_)
        | Kind::Duration(_)
        | Kind::Bool(_) => {
            proof! { assert(pointed(out@) =~= was + children(*part)); }
        }
    }
}

/// The values of the arguments, at the end of `out`.
#[verus_spec(
    ensures
        pointed(final(out)@) == pointed(old(out)@) + values_of(args@),
)]
fn under_arguments<'p>(args: &'p [Argument], out: &mut Vec<&'p Part>) {
    proof! { broadcast use lemma_pointed_push; }
    proof_decl! { let ghost was = pointed(out@); }
    let mut i = 0;
    proof! { assert(pointed(out@) =~= was + values_of(args@.take(0))); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= args@.len(),
            pointed(out@) == was + values_of(args@.take(i as int)),
        decreases args@.len() - i,
    ))]
    while i < args.len() {
        proof! { assert(args@.take(i + 1).drop_last() =~= args@.take(i as int)); }
        if let Some(value) = &args[i].value {
            out.push(value);
            proof! { broadcast use lemma_pointed_push; }
        }
        i += 1;
        proof! { assert(pointed(out@) =~= was + values_of(args@.take(i as int))); }
    }
    proof! { assert(args@.take(args@.len() as int) =~= args@); }
}

/// Puts a part and the parts in it at the end of `out`, each before what is in
/// it.
#[verus_spec(
    ensures
        pointed(final(out)@) == pointed(old(out)@) + preorder(*part),
    decreases *part,
)]
pub(super) fn parts_of<'p>(part: &'p Part, out: &mut Vec<&'p Part>) {
    proof! { broadcast use lemma_pointed_push; }
    proof_decl! { let ghost was = pointed(out@); }
    out.push(part);
    let mut below = Vec::new();
    under(part, &mut below);
    proof! {
        assert(pointed(below@) =~= children(*part));
        assert(pointed(out@) =~= was + seq![*part]);
        assert(children(*part).take(0) =~= Seq::<Part>::empty());
        assert(was + seq![*part] + preorders(children(*part).take(0)) =~= was + seq![*part]);
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= below@.len(),
            pointed(below@) == children(*part),
            pointed(out@) == was + seq![*part] + preorders(children(*part).take(i as int)),
        decreases below@.len() - i,
    ))]
    while i < below.len() {
        proof! {
            assert(*below@[i as int] == children(*part)[i as int]) by {
                assert(pointed(below@)[i as int] == *below@[i as int]);
            }
            lemma_child_below(*part, i as int);
            assert(children(*part).take(i + 1).drop_last() =~= children(*part).take(i as int));
        }
        parts_of(below[i], out);
        i += 1;
        proof! {
            assert(pointed(out@) =~= was + seq![*part] + preorders(
                children(*part).take(i as int),
            ));
        }
    }
    proof! {
        lemma_preorder(*part);
        assert(children(*part).take(below@.len() as int) =~= children(*part));
        assert(pointed(out@) =~= was + preorder(*part));
    }
}

/// A part and the parts in it: each before what is in it, in the query's order.
///
/// The names of arguments and the variables of fields' paths are no parts of
/// their own, and a column right under `in` is left out: `in` reads the column,
/// not a row of its table. A loop, as a chain of `and` may be of any length.
// unproved(library): an iterator over a closure, which Verus does not read
pub(super) fn walk(part: &Part) -> impl Iterator<Item = &Part> {
    let mut todo = vec![part];
    std::iter::from_fn(move || {
        let one = todo.pop()?;
        let from = todo.len();
        under(one, &mut todo);
        // The first of them is taken next.
        if let Some(new) = todo.get_mut(from..) {
            new.reverse();
        }
        Some(one)
    })
}

/// Whether the first argument of a function is a whole list.
#[verus_spec(r =>
    ensures
        r == takes_list_of(name@),
)]
pub(super) fn takes_list(name: &str) -> bool {
    proof! { reveal_strlit("arrays."); }
    let r = name.unicode_len() >= 7
        && name.get_char(0) == 'a'
        && name.get_char(1) == 'r'
        && name.get_char(2) == 'r'
        && name.get_char(3) == 'a'
        && name.get_char(4) == 'y'
        && name.get_char(5) == 's'
        && name.get_char(6) == '.';
    proof! {
        if r {
            assert("arrays."@ =~= name@.subrange(0, 7));
        } else if "arrays."@.is_prefix_of(name@) {
            let start = name@.subrange(0, 7);
            assert(start[0] == name@[0] && start[1] == name@[1] && start[2] == name@[2]);
            assert(start[3] == name@[3] && start[4] == name@[4] && start[5] == name@[5]);
            assert(start[6] == name@[6]);
        }
    }
    r
}

verus! {

/// Whether a function takes a whole list.
pub(super) open spec fn takes_list_of(name: Text) -> bool {
    "arrays."@.is_prefix_of(name)
}

} // verus!
