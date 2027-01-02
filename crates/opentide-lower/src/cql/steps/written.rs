//! The arguments of a call, read as the readings in `stages::read::columns` read them.
//! Only what a call writes: nothing here is of a flow.
use opentide_cql::reading::{Arg, Call, Given, Kind};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
use vstd::prelude::*;

use super::super::DEPTH;
#[cfg(verus_keep_ghost)]
use super::super::meaning::{args_of, argument, is_array, items_of};
#[cfg(verus_keep_ghost)]
use super::super::names::texts_of;
use super::super::names::{bare, has_char};
#[cfg(verus_keep_ghost)]
use super::super::stages::read::aggregates::unparened;
#[cfg(verus_keep_ghost)]
use super::super::stages::read::columns::*;

/// The field that an argument names; none where it names none, or is a pattern.
#[verus_spec(r =>
    ensures
        r matches Some(name) ==> name_in(*arg) == Some(name@),
)]
pub(in crate::cql) fn field_written(arg: &Arg) -> Option<String> {
    let text = match &arg.is {
        Given::Expr(x) => match &x.is {
            Kind::Text(of) | Kind::Number(of) | Kind::Signed(of) | Kind::Name(of) => of,
            Kind::Bool(_, of) => of,
            _ => return None,
        },
        Given::Word(_, of) => of,
        _ => return None,
    };
    if has_char(text.as_str(), '*') {
        return None;
    }
    Some(bare(text.as_str()))
}

/// The items of an argument where it is `[…]`.
#[verus_spec(r =>
    ensures
        r matches Some(items) ==> items_of(*arg) == items@ && spelled(*arg) is None && is_array(*arg),
        r is None ==> items_of(*arg) == seq![*arg] && !is_array(*arg),
)]
pub(in crate::cql) fn items_in(arg: &Arg) -> Option<&Vec<Arg>> {
    match &arg.is {
        Given::Expr(x) => match &x.is {
            Kind::Array(items) => Some(items),
            _ => None,
        },
        _ => None,
    }
}

/// What stands inside the parentheses around an argument, and the depth it is read at.
#[verus_spec(r =>
    requires
        depth <= DEPTH,
    ensures
        unparened(*arg, depth as nat) == (*r.0, r.1 as nat),
        depth <= r.1 <= DEPTH,
    decreases DEPTH - depth,
)]
pub(in crate::cql) fn without_parens(arg: &Arg, depth: usize) -> (&Arg, usize) {
    let inner = match &arg.is {
        Given::Expr(x) => match &x.is {
            Kind::Paren(inner) => Some(inner),
            _ => None,
        },
        _ => None,
    };
    match inner {
        Some(inner) if depth < DEPTH => without_parens(inner, depth + 1),
        _ => (arg, depth),
    }
}

/// The text an argument writes out.
#[verus_spec(r =>
    ensures
        r matches Some(text) ==> spelled(*arg) == Some(text@),
        r is None ==> spelled(*arg) is None,
)]
pub(in crate::cql) fn text_written(arg: &Arg) -> Option<&String> {
    match &arg.is {
        Given::Expr(x) => match &x.is {
            Kind::Text(of) | Kind::Number(of) | Kind::Signed(of) | Kind::Name(of) => Some(of),
            Kind::Bool(_, of) => Some(of),
            _ => None,
        },
        Given::Word(_, of) => Some(of),
        _ => None,
    }
}

/// The argument of a parameter.
#[verus_spec(r =>
    ensures
        r matches Some(arg) ==> argument(args_of(*call), parameter@) == Some(*arg),
        r is None ==> argument(args_of(*call), parameter@) is None,
)]
pub(in crate::cql) fn given<'a>(call: &'a Call, parameter: &str) -> Option<&'a Arg> {
    proof_decl! { let ghost args = args_of(*call); }
    let mut next = 0;
    proof! { assert(args.skip(0) =~= args); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            next <= call.args@.len(),
            args == args_of(*call),
            argument(args, parameter@) == argument(args.skip(next as int), parameter@),
        decreases call.args@.len() - next,
    ))]
    while next < call.args.len() {
        proof! {
            assert(args.skip(next as int).skip(1) =~= args.skip(next + 1));
            assert(args.skip(next as int)[0] == args[next as int]);
        }
        if call.args[next].0.as_str() == parameter {
            return Some(&call.args[next].1);
        }
        next += 1;
    }
    None
}

/// Whether the arguments are of these parameters, each given once at most.
#[verus_spec(r =>
    ensures
        r ==> of_parameters(args_of(*call), parameters@.map_values(|one: &str| one@))
            && once_each(args_of(*call)),
)]
pub(in crate::cql) fn each_once(call: &Call, parameters: &[&str]) -> bool {
    proof_decl! {
        let ghost args = args_of(*call);
        let ghost of = parameters@.map_values(|one: &str| one@);
    }
    let mut next = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            next <= call.args@.len(),
            args == args_of(*call),
            of == parameters@.map_values(|one: &str| one@),
            forall|i: int| 0 <= i < next ==> of.contains((#[trigger] args[i]).0),
            forall|i: int, j: int| #![trigger args[i], args[j]]
                0 <= i < next && 0 <= j < next && args[i].0 == args[j].0 ==> i == j,
        decreases call.args@.len() - next,
    ))]
    while next < call.args.len() {
        let name = call.args[next].0.as_str();
        let mut known = false;
        let mut at = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                at <= parameters@.len(),
                of == parameters@.map_values(|one: &str| one@),
                known ==> of.contains(name@),
            decreases parameters@.len() - at,
        ))]
        while at < parameters.len() {
            if parameters[at] == name {
                proof! { assert(of[at as int] == name@); }
                known = true;
            }
            at += 1;
        }
        if !known {
            return false;
        }
        let mut before = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                before <= next < call.args@.len(),
                args == args_of(*call),
                name@ == args[next as int].0,
                forall|i: int| 0 <= i < before ==> (#[trigger] args[i]).0 != args[next as int].0,
            decreases next - before,
        ))]
        while before < next {
            if call.args[before].0.as_str() == name {
                return false;
            }
            before += 1;
        }
        next += 1;
    }
    true
}

/// What `true` or `false` turns a parameter to, `left_out` where it is not given;
/// none where something else is written.
#[verus_spec(r =>
    ensures
        r matches Some(on) ==> switch(args_of(*call), parameter@, left_out) == Some(on),
)]
pub(in crate::cql) fn switched(call: &Call, parameter: &str, left_out: bool) -> Option<bool> {
    proof! {
        reveal_strlit("true");
        reveal_strlit("false");
    }
    let Some(arg) = given(call, parameter) else {
        return Some(left_out);
    };
    let text = text_written(arg)?;
    if text.as_str() == "true" {
        Some(true)
    } else if text.as_str() == "false" {
        Some(false)
    } else {
        None
    }
}

/// An old name and a new one.
#[verus_spec(r =>
    ensures
        r matches Some(pair) ==> pair_of(seq![*old, *new]) == Some((pair.0@, pair.1@)),
)]
pub(super) fn pair_written(old: &Arg, new: &Arg) -> Option<(String, String)> {
    let old = text_written(old)?;
    let new = text_written(new)?;
    Some((bare(old.as_str()), bare(new.as_str())))
}

/// The pairs `rename()` is given.
#[verus_spec(r =>
    ensures
        r matches Some(pairs) ==> rename_pairs(args_of(*call)) == Some(pairs_of(pairs@)),
)]
pub(super) fn pairs_written(call: &Call) -> Option<Vec<(String, String)>> {
    proof_decl! { let ghost args = args_of(*call); }
    proof! {
        reveal_strlit("field");
        reveal_strlit("as");
    }
    let parameters = ["field", "as"];
    if !each_once(call, &parameters) {
        return None;
    }
    proof! { assert(parameters@.map_values(|one: &str| one@) =~= seq!["field"@, "as"@]); }
    let field = given(call, "field")?;
    let mut pairs = Vec::new();
    if let Some(new) = given(call, "as") {
        let old = match items_in(field) {
            Some(items) => {
                if items.len() != 1 {
                    return None;
                }
                &items[0]
            }
            None => field,
        };
        let pair = pair_written(old, new)?;
        pairs.push(pair);
        proof! {
            assert(items_of(*field).len() == 1);
            assert(seq![items_of(*field)[0], *new] =~= seq![*old, *new]);
            assert(pairs_of(pairs@) =~= seq![(pair.0@, pair.1@)]);
        }
        return Some(pairs);
    }
    let items = items_in(field)?;
    // One pair, where every item is a text; else each item is a pair.
    let mut next = 0;
    let mut texts = true;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            next <= items@.len(),
            texts == forall|i: int| 0 <= i < next ==> spelled(#[trigger] items@[i]) is Some,
        decreases items@.len() - next,
    ))]
    while next < items.len() {
        if text_written(&items[next]).is_none() {
            texts = false;
        }
        next += 1;
    }
    if texts {
        if items.len() != 2 {
            return None;
        }
        let pair = pair_written(&items[0], &items[1])?;
        pairs.push(pair);
        proof! {
            assert(seq![items@[0], items@[1]] =~= items@);
            assert(pairs_of(pairs@) =~= seq![(pair.0@, pair.1@)]);
        }
        return Some(pairs);
    }
    let mut next = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            next <= items@.len(),
            pairs@.len() == next,
            forall|i: int| 0 <= i < next ==> pair_of(items_of(#[trigger] items@[i]))
                == Some(pairs_of(pairs@)[i]),
        decreases items@.len() - next,
    ))]
    while next < items.len() {
        let two = items_in(&items[next])?;
        if two.len() != 2 {
            return None;
        }
        let pair = pair_written(&two[0], &two[1])?;
        proof_decl! { let ghost was = pairs@; }
        pairs.push(pair);
        proof! {
            assert(seq![two@[0], two@[1]] =~= two@);
            assert(pairs_of(pairs@) =~= pairs_of(was).push((pair.0@, pair.1@)));
        }
        next += 1;
    }
    proof! {
        assert forall|i: int| 0 <= i < items@.len() implies pair_of(items_of(#[trigger] items@[i])) is Some by {}
        assert(pairs_of(pairs@) =~= Seq::new(items@.len(), |i: int| pair_of(items_of(items@[i]))->0));
    }
    Some(pairs)
}

/// The names written for a parameter that takes several; none where one of them is no
/// name, or is a pattern.
#[verus_spec(r =>
    ensures
        r matches Some(names) ==> names_given(args_of(*call), parameter@) == Some(texts_of(names@)),
)]
pub(in crate::cql) fn names_written(call: &Call, parameter: &str) -> Option<Vec<String>> {
    proof_decl! { let ghost args = args_of(*call); }
    let mut names = Vec::new();
    let mut next = 0;
    proof! {
        assert(args.take(0) =~= Seq::empty());
        assert(texts_of(names@) =~= Seq::empty());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            next <= call.args@.len(),
            args == args_of(*call),
            names_of_items(items_given(args.take(next as int), parameter@), texts_of(names@)),
        decreases call.args@.len() - next,
    ))]
    while next < call.args.len() {
        proof_decl! { let ghost less = items_given(args.take(next as int), parameter@); }
        proof! {
            assert(args.take(next + 1).drop_last() =~= args.take(next as int));
            assert(args.take(next + 1).last() == args[next as int]);
        }
        let (of, arg) = &call.args[next];
        if of.as_str() == parameter {
            let items = match &arg.is {
                Given::Expr(x) => match &x.is {
                    Kind::Array(items) => Some(items),
                    _ => None,
                },
                _ => None,
            };
            match items {
                Some(items) => {
                    let mut at = 0;
                    proof! { assert(less + items@.take(0) =~= less); }
                    #[cfg_attr(verus_keep_ghost, verus_spec(
                        invariant
                            at <= items@.len(),
                            names_of_items(less + items@.take(at as int), texts_of(names@)),
                        decreases items@.len() - at,
                    ))]
                    while at < items.len() {
                        let name = field_written(&items[at])?;
                        proof_decl! { let ghost was = names@; }
                        names.push(name);
                        proof! {
                            assert(less + items@.take(at + 1) =~= (less + items@.take(at as int)).push(items@[at as int]));
                            assert(texts_of(names@) =~= texts_of(was).push(name@));
                        }
                        at += 1;
                    }
                    proof! {
                        assert(items@.take(at as int) =~= items@);
                        assert(items_of(args[next as int].1) == items@);
                    }
                }
                None => {
                    let name = field_written(arg)?;
                    proof_decl! { let ghost was = names@; }
                    names.push(name);
                    proof! {
                        assert(items_of(args[next as int].1) =~= seq![*arg]);
                        assert(less + seq![*arg] =~= less.push(*arg));
                        assert(texts_of(names@) =~= texts_of(was).push(name@));
                    }
                }
            }
        }
        next += 1;
    }
    proof! {
        assert(args.take(next as int) =~= args);
        lemma_names_given(args, parameter@, texts_of(names@));
    }
    Some(names)
}

/// Whether every argument of a call is of one parameter.
#[verus_spec(r =>
    ensures
        r ==> forall|i: int| 0 <= i < args_of(*call).len() ==> (#[trigger] args_of(*call)[i]).0 == parameter@,
)]
pub(super) fn all_of(call: &Call, parameter: &str) -> bool {
    let mut next = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            next <= call.args@.len(),
            forall|i: int| 0 <= i < next ==> (#[trigger] args_of(*call)[i]).0 == parameter@,
        decreases call.args@.len() - next,
    ))]
    while next < call.args.len() {
        if call.args[next].0.as_str() != parameter {
            return false;
        }
        next += 1;
    }
    true
}

verus! {

/// The names of the items given, one by one.
spec fn names_of_items(items: Seq<Arg>, names: Seq<Text>) -> bool {
    &&& items.len() == names.len()
    &&& forall|i: int| 0 <= i < items.len() ==> name_in(#[trigger] items[i]) == Some(names[i])
}

proof fn lemma_names_given(args: Seq<(Text, Arg)>, parameter: Text, names: Seq<Text>)
    requires
        names_of_items(items_given(args, parameter), names),
    ensures
        names_given(args, parameter) == Some(names),
{
    let items = items_given(args, parameter);
    assert forall|i: int| 0 <= i < items.len() implies name_in(#[trigger] items[i]) is Some by {}
    assert(Seq::new(items.len(), |i: int| name_in(items[i])->0) =~= names);
}

/// The texts of some pairs.
pub(super) open spec fn pairs_of(all: Seq<(String, String)>) -> Seq<(Text, Text)> {
    all.map_values(|one: (String, String)| (one.0@, one.1@))
}

} // verus!
