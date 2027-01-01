//! What a function of arrays is given: the whole list of a repeated field, from the
//! event itself and not one value in a copy of it.
//!
//! A column with a list of one value is read as that value. The rows of these functions
//! ask for such an argument only where a list is read
//! ([`crate::told::filled::single`]), so their value is the same.
//!
//! What is proved: [`Lowering::listed`] gives the list where the repeated field is the
//! last of the path's steps, and what the part gives by itself where the path has none.
//! For later (#5246): a repeated field with a name, a place or a key below it.

#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::arithmetic;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, listed, one};
#[cfg(verus_keep_ghost)]
use opentide_yaral::reading;
use opentide_yaral::reading::{Kind, Part};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::NEST;
use super::arrays::list_of;
#[cfg(verus_keep_ghost)]
use super::boxes::{
    box_value, lemma_box_value, lemma_grows_on, plain_one, readable, readable_one, simple,
};
#[cfg(verus_keep_ghost)]
use super::columns::{lemma_one_grew, lemma_path_worth, reads_column};
#[cfg(verus_keep_ghost)]
use super::expr::{
    covered as value_covered, gives_value, lemma_placed_worth, lemma_same_ready, lemma_still,
    ready, value_measure,
};
use super::fields::{Source, Step};
#[cfg(verus_keep_ghost)]
use super::fields::{keyed, lists_last};
#[cfg(verus_keep_ghost)]
use super::fits::{
    fits, grows, lemma_fits_fewer, lemma_same_located, listing, proved_in, steps_at,
};
#[cfg(verus_keep_ghost)]
use super::funcs::lemma_same_readable_part;
#[cfg(verus_keep_ghost)]
use super::meaning::asked::Asked;
#[cfg(verus_keep_ghost)]
use super::meaning::fields::{field_value, is_list, whole};
#[cfg(verus_keep_ghost)]
use super::meaning::functions::call_value;
#[cfg(verus_keep_ghost)]
use super::meaning::{
    boxed_as, boxed_as_at, depth_limit, field_here, leaf, towers, value_in as meant,
};
#[cfg(verus_keep_ghost)]
use super::parts::{children, lemma_child_below, takes_list_of};
#[cfg(verus_keep_ghost)]
use super::spelled::{Said, all_said, ends_repeated, said};
use super::{Ctx, Lowering};
#[cfg(verus_keep_ghost)]
use crate::called::all_worth;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Term, Why};
#[cfg(verus_keep_ghost)]
use crate::made::plainly;
#[cfg(verus_keep_ghost)]
use crate::told::filled::single::{all_alike, reads_alike};
#[cfg(verus_keep_ghost)]
use crate::told::worth;

verus! {

/// Whether a function takes a list as its argument at a place: both of `arrays.concat`,
/// of the others the first.
pub(super) open spec fn takes_list_at(name: Text, i: int) -> bool {
    takes_list_of(name) && (i == 0 || name == "arrays.concat"@)
}

/// How many of its arguments a function of arrays reads as lists: no call has more than 32.
pub(super) open spec fn lists_of(name: Text) -> nat {
    if name == "arrays.concat"@ {
        32
    } else {
        1
    }
}

/// Whether a function takes one element of its list by its place.
pub(super) open spec fn picks(name: Text) -> bool {
    "arrays.index_to_"@.is_prefix_of(name)
}

/// The value of an argument: of a repeated field in a function of arrays its whole list.
pub(super) open spec fn told_arg(q: Asked, of: Part, lists: bool, below: nat) -> Value {
    match of.is {
        Kind::Field(path) if lists && is_list(q, path) => Value::List(whole(q, path)),
        _ => meant(q, of, below, None),
    }
}

/// What the term of that argument is worth: a list of one value is that value.
pub(super) open spec fn read_arg(q: Asked, of: Part, lists: bool, below: nat) -> Value {
    match of.is {
        Kind::Field(path) if lists && is_list(q, path) => listing(whole(q, path)),
        _ => meant(q, of, below, None),
    }
}

/// The path of a field.
spec fn path_in(of: Part) -> reading::Path {
    match of.is {
        Kind::Field(path) => path,
        _ => arbitrary(),
    }
}

/// Whether the column of a field that is read as a list has it: the lowering and the
/// meaning find the same repeated field, which is the last step.
pub(super) open spec fn reads_list(l: Lowering, ctx: Ctx, q: Asked, of: Part) -> bool {
    of.is matches Kind::Field(path) ==> {
        &&& !(ctx is Grouped)
        &&& reads_column(l, path, true, ctx, q)
        &&& is_list(q, path) == ends_repeated(steps_at(l, path))
        &&& !keyed(path.steps@)
        &&& lists_last(steps_at(l, path))
    }
}

/// Whether a list of one value is as good as the value: that is no list, is there, and for
/// a function that takes an element by its place is no message.
pub(super) open spec fn is_element(items: Seq<Value>, gets: bool) -> bool {
    items.len() == 1 ==> !(items[0] is List) && !(items[0] is Missing) && (gets ==> !(
    items[0] is Map))
}

/// What a function of arrays needs of an argument that is a field. One that it does not
/// take as a list goes through no repeated field: the meaning has the list there too,
/// where the lowering has one value of a copy. What `arrays.contains` looks for is that value
/// in the meaning too, and is left out here all the same.
pub(super) open spec fn list_ready(l: Lowering, ctx: Ctx, q: Asked, part: Part, i: int) -> bool {
    match part.is {
        Kind::Call(call) if takes_list_of(call.name@) => {
            let of = children(part)[i];
            if takes_list_at(call.name@, i) {
                reads_list(l, ctx, q, of) && (of.is matches Kind::Field(path) ==> is_list(q, path)
                    ==> is_element(whole(q, path), picks(call.name@)))
            } else {
                of.is matches Kind::Field(path) ==> !is_list(q, path)
            }
        },
        _ => true,
    }
}

/// What a call needs of an argument holds of a lowering that has grown.
pub(super) proof fn lemma_same_list(
    was: Lowering,
    is: Lowering,
    ctx: Ctx,
    q: Asked,
    part: Part,
    i: int,
)
    requires
        grows(was, is),
    ensures
        list_ready(is, ctx, q, part, i) == list_ready(was, ctx, q, part, i),
{
    lemma_same_reads(was, is, ctx, q, children(part)[i]);
}

proof fn lemma_same_reads(was: Lowering, is: Lowering, ctx: Ctx, q: Asked, of: Part)
    requires
        grows(was, is),
    ensures
        reads_list(is, ctx, q, of) == reads_list(was, ctx, q, of),
{
    if let Kind::Field(path) = of.is {
        lemma_same_located(was, is, path);
        super::fits::lemma_same_input(was.inputs@, is.inputs@, path.of@, 0);
        assert forall|k: int| 0 <= k < was.inputs@.len() implies (#[trigger] is.inputs@[k]).var
            == was.inputs@[k].var && is.inputs@[k].source == was.inputs@[k].source by {
            assert(super::fits::input_grows(was.inputs@[k], is.inputs@[k]));
        }
    }
}

/// What the terms of some arguments are worth reads as what the arguments give.
pub(super) proof fn lemma_reads_alike(
    l: Lowering,
    ctx: Ctx,
    q: Asked,
    part: Part,
    name: Text,
    below: nat,
    read: Seq<Value>,
    said: Seq<Value>,
)
    requires
        part.is matches Kind::Call(call) && call.name@ == name,
        takes_list_of(name),
        read.len() == children(part).len() <= 32,
        said.len() == read.len(),
        forall|i: int|
            0 <= i < read.len() ==> list_ready(l, ctx, q, part, i) && #[trigger] read[i]
                == read_arg(q, children(part)[i], true, below) && said[i] == told_arg(
                q,
                children(part)[i],
                !(name == "arrays.contains"@ && i > 0),
                below,
            ),
    ensures
        all_alike(lists_of(name), picks(name), read, said),
{
    hide(meant);
    hide(whole);
    assert forall|i: int| 0 <= i < read.len() implies reads_alike(
        picks(name),
        #[trigger] read[i],
        said[i],
    ) && (i >= lists_of(name) ==> read[i] == said[i]) by {
        assert(read[i] == read_arg(q, children(part)[i], true, below));
        assert(list_ready(l, ctx, q, part, i));
        if let Kind::Field(path) = children(part)[i].is {
            if is_list(q, path) {
                let items = whole(q, path);
                assert(takes_list_at(name, i));
                assert("arrays.contains"@ != "arrays.concat"@) by {
                    reveal_strlit("arrays.contains");
                    reveal_strlit("arrays.concat");
                }
                if items.len() == 1 {
                    reveal_with_fuel(one, 2);
                    assert(listed(items[0]) =~= items);
                }
            }
        }
    }
}

/// The most items of an array that is lowered. One of more is a box as a whole, with its
/// text: never a list of the first of them.
pub(super) const ITEMS: usize = 1000;

/// What `[a, b]` needs beside what its items need: each of them has a value, as the
/// meaning keeps the place of one that has none and the module's list does not. One of too
/// many items is a box.
pub(super) open spec fn array_ready(
    l: Lowering,
    ctx: Ctx,
    q: Asked,
    part: Part,
    depth: nat,
) -> bool {
    part.is matches Kind::Array(items) ==> if items@.len() > ITEMS {
        readable(l, ctx, q, part, false)
    } else {
        forall|i: int|
            0 <= i < items@.len() ==> !(meant(
                q,
                #[trigger] children(part)[i],
                depth + 1,
                None,
            ) is Missing)
    }
}

/// It is the same of a lowering that has grown.
pub(super) proof fn lemma_same_array(
    was: Lowering,
    is: Lowering,
    ctx: Ctx,
    q: Asked,
    part: Part,
    depth: nat,
)
    requires
        grows(was, is),
    ensures
        array_ready(is, ctx, q, part, depth) == array_ready(was, ctx, q, part, depth),
{
    hide(meant);
    lemma_same_readable_part(was, is, ctx, part);
    assert(readable(is, ctx, q, part, false) == readable(was, ctx, q, part, false));
}

/// The values of the items of `[a, b]`.
spec fn items_of(q: Asked, part: Part, below: nat) -> Seq<Value> {
    Seq::new(children(part).len(), |i: int| meant(q, children(part)[i], below, None))
}

/// The meaning of `[a, b]`.
#[verifier::spinoff_prover]
proof fn lemma_array_meant(q: Asked, part: Part, depth: nat)
    requires
        part.is is Array,
        depth < depth_limit(),
        !q.totals.dom().contains(part.at),
    ensures
        meant(q, part, depth, None) == if children(part).len() > ITEMS {
            boxed_as(q, "yaral"@, part)
        } else {
            Value::List(items_of(q, part, depth + 1))
        },
{
    hide(call_value);
    hide(field_here);
    hide(arithmetic);
    hide(towers);
    assert(meant(q, part, depth, None) == leaf(q, part, depth, None));
    if let Kind::Array(items) = part.is {
        if items@.len() <= ITEMS {
            let whole = leaf(q, part, depth, None);
            assert(whole is List);
            assert(whole->List_0 =~= items_of(q, part, depth + 1));
        }
    }
}

/// What a field gives by itself, where it is ready.
#[verifier::spinoff_prover]
proof fn lemma_field_meant(
    l: Lowering,
    ctx: Ctx,
    q: Asked,
    of: Part,
    path: reading::Path,
    depth: nat,
)
    requires
        of.is == Kind::Field(path),
        depth < depth_limit(),
        !q.grouped,
        ready(l, ctx, q, of, depth),
    ensures
        meant(q, of, depth, None) == field_value(q, path),
{
    hide(call_value);
    hide(boxed_as_at);
    hide(arithmetic);
    hide(towers);
    assert(plain_one(q, of) && readable_one(l, ctx, q, of));
    assert(meant(q, of, depth, None) == leaf(q, of, depth, None));
}

} // verus!
/// What [`Lowering::whole_column`] finds.
#[verus_verify]
pub(super) enum Whole {
    /// The column of the one repeated field, which is the last step.
    Column(Term),
    /// Several repeated fields.
    Several,
    /// No repeated field at the end, or no list of an event.
    None,
}

#[verus_verify]
impl Lowering<'_, '_> {
    /// An argument that a function of arrays takes as a list: a repeated field as one
    /// value.
    #[verus_spec(r =>
        requires
            depth < NEST,
        ensures
            value_covered(*arg, depth as nat + 1) && depth + 1 < depth_limit() && proved_in(*old(self)) ==> {
                &&& grows(*old(self), *final(self))
                &&& plainly(r.formal())
                &&& forall|q: Asked, w: World, s: Scope|
                    #![trigger fits(*final(self), ctx, q, w, s), read_arg(q, *arg, true, depth as nat + 1)]
                    fits(*final(self), ctx, q, w, s) && ready(*old(self), ctx, q, *arg, depth as nat + 1)
                        && reads_list(*old(self), ctx, q, *arg)
                        ==> worth(w, r, s, read_arg(q, *arg, true, depth as nat + 1))
            },
        decreases *arg, value_measure(*arg) + 1,
    )]
    pub(super) fn listed(&mut self, arg: &Part, ctx: Ctx, depth: u32) -> Term {
        proof_decl! {
            let ghost was = *self;
            let ghost below = depth as nat + 1;
        }
        if !matches!(arg.is, Kind::Field(_)) {
            let r = self.value(arg, ctx, depth + 1);
            proof! {
                if value_covered(*arg, below) && proved_in(was) {
                    assert forall|q: Asked, w: World, s: Scope|
                        #![trigger fits(*self, ctx, q, w, s), read_arg(q, *arg, true, below)]
                        fits(*self, ctx, q, w, s) && ready(was, ctx, q, *arg, below) implies worth(
                        w,
                        r,
                        s,
                        read_arg(q, *arg, true, below),
                    ) by {
                        assert(read_arg(q, *arg, true, below) == meant(q, *arg, below, None));
                    }
                }
            }
            return r;
        }
        let below_one = self.values_below(arg, ctx);
        proof_decl! { let ghost mid = *self; }
        if let Some(values) = below_one {
            return values;
        }
        let r = self.field(arg, ctx, true);
        proof! {
            lemma_grows_on(was, mid, *self);
            assert forall|q: Asked, w: World, s: Scope|
                #![trigger fits(*self, ctx, q, w, s), read_arg(q, *arg, true, below)]
                fits(*self, ctx, q, w, s) && ready(was, ctx, q, *arg, below) && reads_list(was, ctx, q, *arg)
                    && below < depth_limit() implies worth(w, r, s, read_arg(q, *arg, true, below)) by {
                let path = path_in(*arg);
                lemma_same_reads(was, mid, ctx, q, *arg);
                lemma_same_located(was, mid, path);
                lemma_field_meant(was, ctx, q, *arg, path, below);
                let v = field_value(q, path);
                assert(steps_at(mid, path) == steps_at(was, path));
            }
        }
        r
    }

    /// `[a, b]`: the list of its items.
    #[verus_spec(r =>
        requires
            depth < NEST,
            expr.is matches Kind::Array(of) && of@ == items@,
        ensures
            plainly(r.formal()),
            (forall|i: int| 0 <= i < children(*expr).len() ==> value_covered(#[trigger] children(*expr)[i], depth as nat + 1))
                || items@.len() > ITEMS ==> simple(*expr) ==> gives_value(*old(self), *final(self), r, *expr, ctx, depth as nat),
        decreases *expr, 6nat,
    )]
    pub(super) fn array(&mut self, expr: &Part, items: &[Part], ctx: Ctx, depth: u32) -> Term {
        proof_decl! {
            let ghost was = *self;
            let ghost below = depth as nat + 1;
            let ghost of = children(*expr);
            let ghost all = proved_in(was) && (forall|i: int| 0 <= i < of.len() ==> value_covered(#[trigger] of[i], below));
        }
        proof! { lemma_still(was); }
        if items.len() > ITEMS {
            let r = self.boxed_term(expr, "yaral", Why::Unsupported, ctx);
            proof! {
                assert forall|q: Asked, w: World, s: Scope|
                    #![trigger fits(*self, ctx, q, w, s), meant(q, *expr, depth as nat, None)]
                    fits(*self, ctx, q, w, s) && ready(was, ctx, q, *expr, depth as nat) && simple(*expr)
                        implies worth(w, r, s, meant(q, *expr, depth as nat, None)) by {
                    assert(array_ready(was, ctx, q, *expr, depth as nat));
                    lemma_array_meant(q, *expr, depth as nat);
                    lemma_box_value(q, "yaral"@, *expr, false);
                    assert(worth(w, r, s, box_value(q, "yaral"@, *expr, false)));
                }
            }
            return r;
        }
        let mut out: Vec<Term> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                depth < NEST,
                below == depth as nat + 1,
                expr.is matches Kind::Array(of) && of@ == items@,
                of == children(*expr),
                of == items@,
                i <= items@.len(),
                out@.len() == i,
                all ==> proved_in(was) && grows(was, *self) && (forall|k: int| 0 <= k < of.len() ==> value_covered(#[trigger] of[k], below)),
                all ==> forall|q: Asked, w: World, s: Scope, k: int|
                    #![trigger fits(*self, ctx, q, w, s), worth(w, out@[k], s, meant(q, of[k], below, None))]
                    fits(*self, ctx, q, w, s) && 0 <= k < out@.len() && ready(was, ctx, q, of[k], below)
                        ==> worth(w, out@[k], s, meant(q, of[k], below, None)),
            decreases items@.len() - i,
        ))]
        while i < items.len() {
            proof! { lemma_child_below(*expr, i as int); }
            proof_decl! { let ghost (before, had) = (*self, out@); }
            let term = self.value(&items[i], ctx, depth + 1);
            proof_decl! { let ghost one = term; }
            out.push(term);
            proof! {
                if all {
                    assert(value_covered(of[i as int], below));
                    lemma_grows_on(was, before, *self);
                    assert forall|q: Asked, w: World, s: Scope, k: int|
                        #![trigger fits(*self, ctx, q, w, s), worth(w, out@[k], s, meant(q, of[k], below, None))]
                        fits(*self, ctx, q, w, s) && 0 <= k < out@.len() && ready(was, ctx, q, of[k], below)
                            implies worth(w, out@[k], s, meant(q, of[k], below, None)) by {
                        if k == i {
                            lemma_same_ready(was, before, ctx, q, of[k], below);
                            assert(worth(w, one, s, meant(q, of[k], below, None)));
                        } else {
                            assert(out@[k] == had[k]);
                            lemma_fits_fewer(before, *self, ctx, q, w, s);
                            assert(worth(w, had[k], s, meant(q, of[k], below, None)));
                        }
                    }
                }
            }
            i += 1;
        }
        proof_decl! { let ghost terms = out@; }
        let made = list_of(out);
        proof_decl! { let ghost bare = made; }
        let r = made.at(self.session.place(expr.at), self.session.via());
        proof! {
            if all {
                assert forall|q: Asked, w: World, s: Scope|
                    #![trigger fits(*self, ctx, q, w, s), meant(q, *expr, depth as nat, None)]
                    fits(*self, ctx, q, w, s) && ready(was, ctx, q, *expr, depth as nat)
                        implies worth(w, r, s, meant(q, *expr, depth as nat, None)) by {
                    let values = items_of(q, *expr, below);
                    assert(array_ready(was, ctx, q, *expr, depth as nat));
                    lemma_array_meant(q, *expr, depth as nat);
                    assert forall|k: int| 0 <= k < terms.len() implies worth(w, #[trigger] terms[k], s, values[k])
                        && !(values[k] is Missing) by {
                        lemma_child_below(*expr, k);
                        assert(ready(was, ctx, q, of[k], below));
                        assert(worth(w, terms[k], s, meant(q, of[k], below, None)));
                    }
                    assert forall|k: int| 0 <= k < values.len() implies !((#[trigger] values[k]) is Missing) by {
                        assert(worth(w, terms[k], s, values[k]) && !(values[k] is Missing));
                    }
                    assert(all_worth(w, terms, s, values));
                    lemma_placed_worth(w, r, bare, s, Value::List(values));
                }
            }
        }
        r
    }

    /// The column of a repeated field as one value, for its number of elements. Nothing
    /// where it is not the last step, or no such field; `several` where a field of the path
    /// before it is repeated too. `from` is the place of what asks for it.
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(unused_variables, reason = "the proof speaks of the input")
    )]
    #[verus_spec(r =>
        ensures
            grows(*old(self), *final(self)),
            r matches Whole::Column(made) ==> plainly(made.formal()) && (arg.is matches Kind::Field(path) && ends_repeated(
                steps_at(*old(self), path),
            )) && forall|q: Asked, w: World, s: Scope, below: nat|
                #![trigger fits(*final(self), ctx, q, w, s), read_arg(q, *arg, true, below)]
                fits(*final(self), ctx, q, w, s) && reads_list(*old(self), ctx, q, *arg)
                    ==> worth(w, made, s, read_arg(q, *arg, true, below)),
            r is Several ==> (arg.is matches Kind::Field(path) && !lists_last(steps_at(*old(self), path))),
    )]
    pub(super) fn whole_column(
        &mut self,
        arg: &Part,
        from: opentide_core::ByteSpan,
        ctx: Ctx,
    ) -> Whole {
        proof! { lemma_still(*self); }
        if matches!(ctx, Ctx::Grouped) || !matches!(arg.is, Kind::Field(_)) {
            return Whole::None;
        }
        proof_decl! { let ghost was = *self; }
        let Some((input, path)) = self.locate(arg) else {
            return Whole::None;
        };
        if !path.list {
            return Whole::None;
        }
        proof_decl! { let ghost at = path_in(*arg); }
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i < path.steps@.len(),
                *self == was,
                was == *old(self),
                arg.is == Kind::Field(at),
                grows(was, was),
                all_said(path.steps@) == steps_at(was, at),
                forall|k: int| 0 <= k < i ==> !(#[trigger] steps_at(was, at)[k] matches Said::Field(_, true)),
            decreases path.steps@.len() - i,
        ))]
        while i + 1 < path.steps.len() {
            proof! { assert(steps_at(was, at)[i as int] == said(path.steps@[i as int])); }
            if matches!(path.steps[i], Step::Field { repeated: true, .. }) {
                proof! {
                    assert(steps_at(was, at)[i as int] matches Said::Field(_, true));
                    assert(!lists_last(steps_at(was, at)));
                }
                return Whole::Several;
            }
            i += 1;
        }
        let Some(made) = self.outermost_at(arg, from, ctx) else {
            return Whole::Several;
        };
        proof! {
            assert forall|q: Asked, w: World, s: Scope, below: nat|
                #![trigger fits(*self, ctx, q, w, s), read_arg(q, *arg, true, below)]
                fits(*self, ctx, q, w, s) && reads_list(was, ctx, q, *arg)
                    implies worth(w, made, s, read_arg(q, *arg, true, below)) by {
                reveal_strlit("$element.");
                lemma_path_worth(was, *self, at, input as int, all_said(path.steps@), true, ctx, q, w, s, made);
                assert(listing(whole(q, at)) == read_arg(q, *arg, true, below));
            }
        }
        Whole::Column(made)
    }

    /// The whole list of a field below a repeated one, without unnesting. Nothing where
    /// the repeated field is the last step.
    #[verus_spec(r =>
        ensures
            grows(*old(self), *final(self)),
            r matches Some(made) ==> plainly(made.formal()),
            arg.is matches Kind::Field(path) ==> !keyed(path.steps@) && lists_last(steps_at(*old(self), path))
                ==> r is None,
    )]
    fn values_below(&mut self, arg: &Part, ctx: Ctx) -> Option<Term> {
        proof! { lemma_still(*self); }
        if matches!(ctx, Ctx::Grouped) || !matches!(arg.is, Kind::Field(_)) {
            return None;
        }
        let (input, path) = self.locate(arg)?;
        let place = self.session.place(arg.at);
        // A column of a stage or a table is no list of an event.
        if matches!(
            self.inputs[input].source,
            Source::Stage(_) | Source::Table(_)
        ) {
            return None;
        }
        proof_decl! { let ghost was = *self; }
        proof! {
            let at = path_in(*arg);
            if !keyed(at.steps@) && lists_last(steps_at(was, at)) {
                assert forall|i: int| 0 <= i < path.open@.len() && i + 1 < path.steps@.len() implies !#[trigger] path.open@[i] by {
                    assert(!(steps_at(was, at)[i] matches Said::Field(_, true)));
                }
            }
        }
        let column = self.inputs[input].values_below(self.profile, &path, place);
        proof! {
            assert(self.inputs@ =~= was.inputs@.update(input as int, self.inputs@[input as int]));
            lemma_one_grew(was, *self, input as int);
        }
        let column = column?;
        Some(
            self.named(input, column.as_str(), ctx)
                .at(place, self.session.via()),
        )
    }
}
