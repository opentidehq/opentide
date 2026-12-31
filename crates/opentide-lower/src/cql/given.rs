//! The arguments of a call, as the functions that are proved ask them.
//!
//! What is proved: what is read here is what `meaning` says of the arguments.
use opentide_core::ByteSpan;
use opentide_cql::reading::{Arg, Call, Given, Kind};
#[cfg(verus_keep_ghost)]
use opentide_cql::reading::{all_named, arg_written, first_named, items};
use opentide_mir::spelled::characters;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::meaning::values::{all_items, listed_fields};
#[cfg(verus_keep_ghost)]
use super::meaning::{
    self, Asked, args_of, argument, field, field_named, field_of, literal, other, parameter_of,
    ticked,
};

/// What an argument names a field by.
#[verus_verify]
pub(super) enum Named {
    /// It names none.
    Nothing,
    /// This one.
    Field(String),
    /// The default of a parameter `?p`: a field unless the vendor says `*`.
    Default(String),
}

verus! {

/// The field that it names.
pub(super) open spec fn as_field(q: Asked, of: Named) -> Option<Text> {
    match of {
        Named::Nothing => None,
        Named::Field(s) => Some(s@),
        Named::Default(s) => if other(q, "parameter_default"@) {
            None
        } else {
            Some(s@)
        },
    }
}

/// The first argument of a parameter is the one that `meaning` takes.
pub proof fn lemma_argument(args: Seq<(String, Arg)>, name: Text)
    ensures
        argument(args.map_values(|p: (String, Arg)| (p.0@, p.1)), name) == first_named(args, name),
    decreases args.len(),
{
    let of = args.map_values(|p: (String, Arg)| (p.0@, p.1));
    if args.len() > 0 {
        assert(of.skip(1) =~= args.skip(1).map_values(|p: (String, Arg)| (p.0@, p.1)));
        lemma_argument(args.skip(1), name);
    }
}

/// The items of a list parameter, from the front.
proof fn lemma_named_front(args: Seq<(String, Arg)>, name: Text)
    requires
        args.len() > 0,
    ensures
        all_named(args, name) == (if args[0].0@ == name {
            items(args[0].1)
        } else {
            Seq::empty()
        }) + all_named(args.skip(1), name),
    decreases args.len(),
{
    let head = if args[0].0@ == name {
        items(args[0].1)
    } else {
        Seq::<Arg>::empty()
    };
    let tail = if args.last().0@ == name {
        items(args.last().1)
    } else {
        Seq::<Arg>::empty()
    };
    if args.len() == 1 {
        assert(args.drop_last().len() == 0);
        assert(args.skip(1).len() == 0);
        assert(all_named(args.drop_last(), name) =~= Seq::empty());
        assert(all_named(args.skip(1), name) =~= Seq::empty());
        assert(all_named(args, name) =~= head + all_named(args.skip(1), name));
    } else {
        lemma_named_front(args.drop_last(), name);
        assert(args.drop_last().skip(1) =~= args.skip(1).drop_last());
        assert(args.skip(1).last() == args.last());
        assert(all_named(args, name) =~= head + (all_named(args.skip(1).drop_last(), name) + tail));
    }
}

/// The items of a list parameter are those that `meaning` takes.
pub proof fn lemma_items(args: Seq<(String, Arg)>, name: Text)
    ensures
        all_items(args.map_values(|p: (String, Arg)| (p.0@, p.1)), name) == all_named(args, name),
    decreases args.len(),
{
    let of = args.map_values(|p: (String, Arg)| (p.0@, p.1));
    if args.len() > 0 {
        assert(of.skip(1) =~= args.skip(1).map_values(|p: (String, Arg)| (p.0@, p.1)));
        lemma_items(args.skip(1), name);
        lemma_named_front(args, name);
        assert(meaning::items_of(args[0].1) == items(args[0].1));
    }
}

/// Whether an argument names a field only while the vendor does not say `*`.
spec fn not_hedged(of: Arg) -> bool {
    forall|q: Asked| other(q, "parameter_default"@) ==> #[trigger] field_named(q, of) is None
}

} // verus!

/// Whether a name has a backtick at each end, and something between: no field's.
#[verus_spec(r => ensures r == ticked(name@))]
pub(super) fn is_ticked(name: &str) -> bool {
    let letters = characters(name);
    let many = letters.len();
    many >= 2 && letters[0] == '`' && letters[many - 1] == '`'
}

/// The field that an argument names: a literal's text, or a parameter's default.
#[verus_spec(r =>
    ensures
        forall|q: Asked| #[trigger] field_named(q, *arg) == as_field(q, r),
        r is Field ==> parameter_of(*arg) is None,
        r is Default ==> parameter_of(*arg) is Some,
)]
pub(super) fn field_in(arg: &Arg) -> Named {
    let parameter = match &arg.is {
        Given::Expr(expr) => match &expr.is {
            Kind::Parameter(parameter) => Some(parameter),
            _ => None,
        },
        _ => None,
    };
    if let Some(parameter) = parameter {
        return match &parameter.default {
            Some(of) => {
                if is_ticked(of) {
                    Named::Nothing
                } else {
                    Named::Default(of.clone())
                }
            }
            None => Named::Nothing,
        };
    }
    match arg.literal() {
        Some(written) => {
            if is_ticked(&written) {
                Named::Nothing
            } else {
                Named::Field(written)
            }
        }
        None => Named::Nothing,
    }
}

/// The field that a parameter names; none where it is left out.
#[verus_spec(r =>
    ensures
        forall|q: Asked| #[trigger] field_of(q, args_of(*call), name@) == as_field(q, r),
        r is Field ==> (argument(args_of(*call), name@) matches Some(a) && parameter_of(a) is None),
        r is Default ==> (argument(args_of(*call), name@) matches Some(a) && parameter_of(a) is Some),
)]
pub(super) fn named(call: &Call, name: &str) -> Named {
    proof! { lemma_argument(call.args@, name@); }
    match call.get(name) {
        Some(arg) => field_in(arg),
        None => Named::Nothing,
    }
}

/// The fields that the items of a list parameter name, and whether one of them
/// is the default of a parameter. `None` where it has no item, or one that
/// names no field.
#[verus_spec(r =>
    ensures
        r is None ==> forall|q: Asked| #[trigger] listed_fields(q, args_of(*call), name@) is None,
        r matches Some(of) ==> of.0@.len() > 0 && forall|q: Asked| #[trigger] listed_fields(q, args_of(*call), name@)
            == if of.1 && other(q, "parameter_default"@) {
                None
            } else {
                Some(of.0@.map_values(|n: String| field(q, n@)))
            },
)]
pub(super) fn listed(call: &Call, name: &str) -> Option<(Vec<String>, bool)> {
    let items = call.every(name);
    proof! { lemma_items(call.args@, name@); }
    proof_decl! { let ghost of = all_items(args_of(*call), name@); }
    proof! {
        assert(items@.map_values(|a: &Arg| *a) == of);
        assert(items@.len() == of.len());
    }
    if items.is_empty() {
        return None;
    }
    let mut names: Vec<String> = Vec::new();
    let mut hedged = false;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            of == all_items(args_of(*call), name@),
            items@.map_values(|a: &Arg| *a) == of,
            items@.len() == of.len(),
            i <= of.len(),
            names@.len() == i,
            forall|q: Asked, j: int| !(hedged && other(q, "parameter_default"@)) && 0 <= j < i ==>
                #[trigger] field_named(q, of[j]) == Some(names@[j]@),
            hedged ==> exists|j: int| 0 <= j < i && #[trigger] not_hedged(of[j]),
        decreases of.len() - i,
    ))]
    while i < items.len() {
        proof! { assert(of[i as int] == *items@[i as int]); }
        let found = field_in(items[i]);
        proof_decl! { let ghost (before, was) = (names@, hedged); }
        match found {
            Named::Nothing => {
                proof! {
                    assert forall|q: Asked| #[trigger] listed_fields(q, args_of(*call), name@) is None by {
                        assert(field_named(q, of[i as int]) is None);
                    }
                }
                return None;
            }
            Named::Field(at) => names.push(at),
            Named::Default(at) => {
                names.push(at);
                hedged = true;
                proof! { assert(not_hedged(of[i as int])); }
            }
        }
        proof! {
            assert forall|q: Asked, j: int| !(hedged && other(q, "parameter_default"@)) && 0 <= j < i + 1 implies
                #[trigger] field_named(q, of[j]) == Some(names@[j]@) by {
                if j < i {
                    assert(names@[j] == before[j]);
                }
            }
            if was {
                let j = choose|j: int| 0 <= j < i && #[trigger] not_hedged(of[j]);
                assert(0 <= j < i + 1 && not_hedged(of[j]));
            }
        }
        i += 1;
    }
    proof! {
        assert forall|q: Asked| #[trigger] listed_fields(q, args_of(*call), name@) == if hedged && other(q, "parameter_default"@) {
            None
        } else {
            Some(names@.map_values(|n: String| field(q, n@)))
        } by {
            if hedged && other(q, "parameter_default"@) {
                let j = choose|j: int| 0 <= j < of.len() && #[trigger] not_hedged(of[j]);
                assert(field_named(q, of[j]) is None);
            } else {
                assert(meaning::fields(q, of));
                assert(meaning::values::names_of(q, of).map_values(|at: Text| field(q, at))
                    =~= names@.map_values(|n: String| field(q, n@)));
            }
        }
    }
    Some((names, hedged))
}

/// Where the query writes each item of a list parameter.
#[verus_spec()]
pub(super) fn places(call: &Call, name: &str) -> Vec<ByteSpan> {
    let items = call.every(name);
    let mut places = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= items@.len(),
        decreases items@.len() - i,
    ))]
    while i < items.len() {
        places.push(items[i].at);
        i += 1;
    }
    places
}

/// Whether an argument that names a field does it in backticks, as its text or as
/// the default of a parameter. Backticks quote a name only in an array's name
/// (syntax-array), so no page says what such a field is: the vendor's.
// unproved(pending #5245): `field_in` proves the reading of these names; this asks the same
// of a call that part 7 proves
pub(super) fn in_backticks(arg: &Arg) -> bool {
    let default = match &arg.is {
        Given::Expr(expr) => match &expr.is {
            Kind::Parameter(parameter) => Some(&parameter.default),
            _ => None,
        },
        _ => None,
    };
    match default {
        Some(default) => default.as_deref().is_some_and(is_ticked),
        None => arg.literal().is_some_and(|name| is_ticked(&name)),
    }
}
