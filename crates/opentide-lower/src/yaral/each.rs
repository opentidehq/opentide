//! `any` and `all` of a repeated field in a comparison with a literal.
//!
//! What is proved: `any $e.principal.ip = "10.0.0.1"` holds where one of the field's
//! values does, and `all` where each does. It is said of a path whose last field
//! is its one repeated field, and of an empty list where no value stands for it.
//! The other tests of `any` and `all` go to [`super::quantify`].

use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Scope};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Value, listed, one};
#[cfg(verus_keep_ghost)]
use opentide_yaral::reading::Path;
use opentide_yaral::reading::{Kind, Part, Sign};
use vstd::prelude::*;
use vstd::slice::slice_subrange;

#[cfg(verus_keep_ghost)]
use super::NEST;
#[cfg(verus_keep_ghost)]
use super::boxes::lemma_grows_on;
#[cfg(verus_keep_ghost)]
use super::columns::reads_column;
#[cfg(verus_keep_ghost)]
use super::compare::{
    each_ready, each_side, gives_each, is_each, lemma_same_sides, of_each, written,
};
#[cfg(verus_keep_ghost)]
use super::expr::{
    gives_truth, lemma_placed_true, lemma_placed_worth, plain_literal, ready, test_ready,
};
use super::fields::{self, Zero};
#[cfg(verus_keep_ghost)]
use super::fits::{
    fits, grows, has_counted, input_grows, input_of, lemma_fits_elsewhere, lemma_fits_fewer,
    lemma_same_input, lemma_same_located, listing, steps_at, widens,
};
use super::funcs::string_of;
#[cfg(verus_keep_ghost)]
use super::meaning::asked::Asked;
#[cfg(verus_keep_ghost)]
use super::meaning::fields::{field_value, whole};
#[cfg(verus_keep_ghost)]
use super::meaning::{atom, depth_limit, each_list, eaches, eaches_of, holds, nested, tested};
#[cfg(verus_keep_ghost)]
use super::spelled::{Said, all_said, ends_repeated, said};
use super::{Ctx, Lowering};
#[cfg(verus_keep_ghost)]
use crate::called::how_many;
use crate::called::size;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Constant, Predicate, Term};
use crate::lookup::{above_zero, zero};
#[cfg(verus_keep_ghost)]
use crate::made::{says, says_term};
use crate::profile::Profile;
#[cfg(verus_keep_ghost)]
use crate::told::algebra::lemma_choose_gives;
#[cfg(verus_keep_ghost)]
use crate::told::{
    alike, gives, lemma_every_tells, lemma_open_tells, lemma_plain_gives, lemma_some_tells, second,
    tells, true_when, worth,
};

/// Whether a part is `=` or `!=` of the `any` or `all` of a field and a literal
/// ([`of_each`]).
#[verus_spec(r =>
    ensures
        r == of_each(*part),
)]
pub(super) fn is_of_each(part: &Part) -> bool {
    let Kind::Compare(left, sign, right, _) = &part.is else {
        return false;
    };
    let (left, right): (&Part, &Part) = (left, right);
    if !matches!(sign, Sign::Eq | Sign::Ne)
        || left.at.start == right.at.start && left.at.end == right.at.end
    {
        return false;
    }
    path_of(left).is_some() && is_written(right) || path_of(right).is_some() && is_written(left)
}

/// Whether a part is a literal that is compared as a value ([`written`]).
#[verus_spec(r =>
    ensures
        r == written(*part),
)]
fn is_written(part: &Part) -> bool {
    match &part.is {
        Kind::Text(texts) => texts.len() == 1 || texts.len() == 2,
        Kind::Int(_) | Kind::Real(_) | Kind::Bool(_) => true,
        _ => false,
    }
}

/// The field that a part is the `any` or `all` of, and which of the two it is.
#[verus_spec(r =>
    ensures
        match r {
            Some((every, path)) => part.is matches Kind::Each(all, of) && all == every && *of == *path && path.is is Field,
            None => !is_each(*part),
        },
)]
fn path_of(part: &Part) -> Option<(bool, &Part)> {
    match &part.is {
        Kind::Each(every, of) if matches!(of.is, Kind::Field(_)) => Some((*every, of)),
        _ => None,
    }
}

/// Whether an empty list of texts can be left as it is: `any … = "text"` and `all … != "text"`
/// of a text that is not empty, which the empty text of a list without elements does
/// not change.
#[verus_spec]
pub(super) fn asks_for_a_text(expr: &Part, all: bool) -> bool {
    let Kind::Compare(left, sign, right, _) = &expr.is else {
        return false;
    };
    let text = if path_of(left).is_some() {
        string_of(right)
    } else if path_of(right).is_some() {
        string_of(left)
    } else {
        None
    };
    let fits = if all {
        matches!(sign, Sign::Ne)
    } else {
        matches!(sign, Sign::Eq)
    };
    match text {
        Some(text) => fits && !text.is_empty(),
        None => false,
    }
}

/// Whether one field of a path is repeated.
#[verus_spec(r => ensures r == (lists_in(all_said(path.steps@)) == 1))]
fn is_one_list(path: &fields::Path) -> bool {
    let mut i = 0;
    let mut lists: usize = 0;
    proof! { assert(all_said(path.steps@).take(0) =~= Seq::empty()); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= path.steps@.len(),
            lists <= i,
            lists == lists_in(all_said(path.steps@).take(i as int)),
        decreases path.steps@.len() - i,
    ))]
    while i < path.steps.len() {
        proof! {
            let all = all_said(path.steps@);
            assert(all.take(i + 1).drop_last() =~= all.take(i as int));
            assert(all.take(i + 1).last() == said(path.steps@[i as int]));
        }
        if matches!(path.steps[i], fields::Step::Field { repeated: true, .. }) {
            lists += 1;
        }
        i += 1;
    }
    proof! { assert(all_said(path.steps@).take(i as int) =~= all_said(path.steps@)); }
    lists == 1
}

/// The zero value of a type. Which it is is the catalogue's data.
// unproved(vendor): it claims nothing, and the theorem leaves out where it is read
#[verus_verify(external_body)]
fn zero_term(of: &Zero, profile: &Profile) -> Option<Term> {
    of.term(profile)
}

/// What stands for the path where the test is at one element: the element, or what
/// the steps behind the repeated field read in it.
#[verus_spec(r =>
    ensures
        path.list ==> forall|w: World, s: Scope, v: Value|
            s.elements.contains_pair("$m1"@, v) ==> #[trigger] worth(w, r, s, v),
)]
fn element_of(path: &fields::Path, profile: &Profile, at: ByteSpan) -> Term {
    let made = Term::element("$m1");
    proof_decl! { let ghost bare = made; }
    let mut leaf = made.at(at, &[]);
    if path.list {
        proof! {
            assert forall|w: World, s: Scope, v: Value|
                s.elements.contains_pair("$m1"@, v) implies #[trigger] worth(w, leaf, s, v) by {
                lemma_plain_gives(w, means::Term::Element("$m1"@), s, v);
                assert(worth(w, bare, s, v));
                lemma_placed_worth(w, leaf, bare, s, v);
            }
        }
        return leaf;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= path.steps@.len(),
        decreases path.steps@.len() - i,
    ))]
    while i < path.steps.len()
        && !matches!(path.steps[i], fields::Step::Field { repeated: true, .. })
    {
        i += 1;
    }
    i = if i < path.steps.len() { i + 1 } else { i };
    let behind = slice_subrange(path.steps.as_slice(), i, path.steps.len());
    leaf = fields::steps_into(leaf, behind, path.timed, at);
    match zero_term(&path.zero, profile) {
        Some(zero) => Term::call("coalesce", vec![leaf, zero]).at(at, &[]),
        None => leaf,
    }
}

#[verus_verify]
impl Lowering<'_, '_> {
    /// `=` or `!=` of the `any` or `all` of a field and a literal: the test of one
    /// element, over the field's list.
    #[verus_spec(r =>
        requires
            depth + 1 < NEST,
            of_each(*expr),
            old(self).quantified is None,
        ensures
            gives_truth(*old(self), *final(self), r, *expr, ctx, depth as nat),
        decreases *expr, 6nat,
    )]
    pub(super) fn over_each(&mut self, expr: &Part, ctx: Ctx, depth: u32) -> Predicate {
        proof_decl! { let ghost was = *self; }
        let Kind::Compare(left, _, right, _) = &expr.is else {
            return self.boxed_truth(expr, ctx);
        };
        let side: &Part = if path_of(left).is_some() { left } else { right };
        let Some((every, path)) = path_of(side) else {
            return self.boxed_truth(expr, ctx);
        };
        // Groups have no lists of an event, and no page says which list the `any` of
        // a path through two repeated fields goes over.
        let Some((_, typed)) = self.locate(path) else {
            return self.boxed_truth(expr, ctx);
        };
        if !is_one_list(&typed) || matches!(ctx, Ctx::Grouped) {
            return self.boxed_truth(expr, ctx);
        }
        let place = self.session.place(side.at);
        let Some(list) = self.list_of(path, &typed, ctx) else {
            return self.boxed_truth(expr, ctx);
        };
        proof_decl! { let ghost (found, read) = (list, *self); }
        let leaf = element_of(&typed, self.profile, place);
        proof_decl! { let ghost element = leaf; }
        self.quantified = Some((side.at, leaf));
        proof_decl! { let ghost under = *self; }
        let body = self.comparison_of(expr, ctx, depth);
        proof_decl! { let ghost (test, tested) = (body, *self); }
        self.quantified = None;
        let made = self.around(
            list,
            body,
            every,
            matches!(typed.zero, Zero::Text) && asks_for_a_text(expr, every),
            &typed.zero,
            place,
        );
        proof_decl! { let ghost bare = made; }
        let r = made.at(self.session.place(expr.at), &[]);
        proof! {
            assert forall|name: Seq<char>| #[trigger] has_counted(read, name) implies has_counted(*self, name) by {
                assert(has_counted(under, name));
                assert(has_counted(tested, name));
            }
            lemma_grows_on(was, read, *self);
            assert forall|q: Asked, w: World, s: Scope|
                #![trigger fits(*self, ctx, q, w, s), holds(q, *expr, depth as nat)]
                fits(*self, ctx, q, w, s) && test_ready(was, ctx, q, *expr, depth as nat)
                    implies true_when(w, r, s, holds(q, *expr, depth as nat)) by {
                let xs = whole(q, field_of(*expr)->0);
                let hold = at_one(q, *expr, depth as nat);
                assert(list_ready(was, ctx, q, *expr, depth as nat));
                lemma_fits_fewer(read, *self, ctx, q, w, s);
                assert(worth(w, found, s, listing(xs)));
                lemma_each_element(was, under, tested, *self, ctx, q, w, s, *expr, depth as nat, element, test);
                assert(true_when(w, bare, s, over_all(every, xs, hold)));
                lemma_placed_true(w, r, bare, s, over_all(every, xs, hold));
                lemma_each_holds(q, *expr, depth as nat);
            }
        }
        r
    }

    /// The list that `any` or `all` of a path goes over: the field's own, or the
    /// outermost one where fields stand behind it, of which nothing is said.
    #[verus_spec(r =>
        requires
            ctx != Ctx::Grouped,
            path.is is Field,
            path.is matches Kind::Field(of) ==> typed.list == ends_repeated(steps_at(*old(self), of)),
        ensures
            grows(*old(self), *final(self)),
            typed.list ==> r is Some && forall|q: Asked, w: World, s: Scope, of: Path|
                #![trigger fits(*final(self), ctx, q, w, s), whole(q, of)]
                path.is == Kind::Field(of) && fits(*final(self), ctx, q, w, s) && reads_column(*old(self), of, true, ctx, q)
                    ==> worth(w, r->0, s, listing(whole(q, of))),
        decreases *path, 3nat,
    )]
    fn list_of(&mut self, path: &Part, typed: &fields::Path, ctx: Ctx) -> Option<Term> {
        if !typed.list {
            return self.outermost(path, ctx);
        }
        let list = self.field(path, ctx, true);
        proof! {
            assert forall|q: Asked, w: World, s: Scope, of: Path|
                #![trigger fits(*self, ctx, q, w, s), whole(q, of)]
                path.is == Kind::Field(of) && fits(*self, ctx, q, w, s) && reads_column(*old(self), of, true, ctx, q)
                    implies worth(w, list, s, listing(whole(q, of))) by {
                let read = field_value(q, of);
            }
        }
        Some(list)
    }

    /// The test of one element over a list, which is open where the list is empty,
    /// unless that changes nothing (`plain`).
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope, xs: Seq<Value>, hold: spec_fn(Value) -> bool|
                #![trigger at_each(w, body, s, xs, hold), over_all(every, xs, hold)]
                self.profile.says().language == "yaral"@ && worth(w, list, s, listing(xs))
                    && at_each(w, body, s, xs, hold) && known_list(w.env, xs) ==> true_when(w, r, s, over_all(every, xs, hold)),
    )]
    fn around(
        &self,
        list: Term,
        body: Predicate,
        every: bool,
        plain: bool,
        zero: &Zero,
        at: ByteSpan,
    ) -> Predicate {
        proof_decl! { let ghost (found, test) = (list, body); }
        if plain {
            return over(list, body, every);
        }
        let twice = list.again();
        proof_decl! { let ghost same = twice; }
        let padded = self.padded(twice, zero, at);
        let again = body.again();
        let one = over(list, body, every);
        let other = over(padded, again, every);
        proof_decl! { let ghost (a, b) = (one, other); }
        let why = self.profile.unknown("empty_list");
        let r = Predicate::open(&why, one, other);
        proof! {
            reveal_strlit("empty_list");
            reveal_strlit("yaral");
            reveal_strlit("yaral:empty_list");
            assert forall|w: World, s: Scope, xs: Seq<Value>, hold: spec_fn(Value) -> bool|
                #![trigger at_each(w, test, s, xs, hold), over_all(every, xs, hold)]
                self.profile.says().language == "yaral"@ && worth(w, found, s, listing(xs))
                    && at_each(w, test, s, xs, hold) && known_list(w.env, xs) implies true_when(w, r, s, over_all(every, xs, hold)) by {
                assert(why.name() =~= "yaral:empty_list"@);
                let so = over_all(every, xs, hold);
                assert(true_when(w, a, s, so));
                if xs.len() > 0 {
                    assert(worth(w, same, s, listing(xs)));
                    assert(at_each(w, again, s, xs, hold));
                    assert(true_when(w, b, s, so));
                    assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, s, so) by {
                        lemma_open_tells(w, p->Open_0, s, so, so);
                    }
                } else {
                    assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, s, so) by {
                        lemma_first_tells(w, p->Open_0, s, so);
                    }
                }
            }
        }
        r
    }

    /// A list, or the zero value alone where it is empty.
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope, xs: Seq<Value>| #[trigger] worth(w, list, s, listing(xs)) && 0 < xs.len() <= i64::MAX && are_items(xs)
                ==> worth(w, r, s, listing(xs)),
    )]
    fn padded(&self, list: Term, of: &Zero, at: ByteSpan) -> Term {
        proof_decl! { let ghost found = list; }
        let again = list.again();
        proof_decl! { let ghost same = again; }
        let count = size(again);
        proof_decl! { let ghost counted = count; }
        let some = above_zero(&self.session, count, zero(), at);
        proof_decl! { let ghost is_some = some; }
        let zero = match zero_term(of, self.profile) {
            Some(zero) => zero,
            None => Term::constant(Constant::Missing),
        };
        let alone = Term::call("list", vec![zero]);
        let cases = vec![(some, list)];
        proof_decl! { let ghost given = cases@; }
        let r = Term::choose(cases, Some(alone));
        proof! {
            assert forall|w: World, s: Scope, xs: Seq<Value>| #[trigger] worth(w, found, s, listing(xs)) && 0 < xs.len() <= i64::MAX && are_items(xs)
                implies worth(w, r, s, listing(xs)) by {
                let v = listing(xs);
                lemma_items(xs);
                assert(worth(w, same, s, v));
                assert(worth(w, counted, s, how_many(v)));
                assert(how_many(v) == Value::Int(xs.len() as int));
                assert(true_when(w, is_some, s, xs.len() > 0));
                assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(w, x, s, v) by {
                    let ps = x->Choose_0;
                    let other = x->Choose_1;
                    assert(given.len() == 1 && given[0] == (is_some, found));
                    lemma_choose_gives(w, ps, other, s, 0, seq![true], v);
                }
            }
        }
        r
    }
}

/// `some` or `every` of a list.
#[verus_spec(r =>
    ensures
        forall|w: World, s: Scope, xs: Seq<Value>, hold: spec_fn(Value) -> bool|
            #![trigger at_each(w, body, s, xs, hold), over_all(every, xs, hold)]
            are_items(xs) && worth(w, list, s, listing(xs)) && at_each(w, body, s, xs, hold) ==> true_when(w, r, s, over_all(every, xs, hold)),
)]
pub(super) fn over(list: Term, body: Predicate, every: bool) -> Predicate {
    proof_decl! { let ghost (found, test) = (list, body); }
    let r = if every {
        Predicate::every(list, "$m1", body)
    } else {
        Predicate::some(list, "$m1", body)
    };
    proof! {
        assert forall|w: World, s: Scope, xs: Seq<Value>, hold: spec_fn(Value) -> bool|
            #![trigger at_each(w, test, s, xs, hold), over_all(every, xs, hold)]
            are_items(xs) && worth(w, found, s, listing(xs)) && at_each(w, test, s, xs, hold) implies true_when(w, r, s, over_all(every, xs, hold)) by {
            let v = listing(xs);
            lemma_items(xs);
            assert(listed(v) == xs);
            assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, s, over_all(every, xs, hold)) by {
                if every {
                    let (x, t) = (p->Every_0, *p->Every_2);
                    assert forall|i: int, here: Scope| 0 <= i < listed(v).len() && alike(here, s) implies tells(
                        w, t, #[trigger] here.element(i as nat, "$m1"@, listed(v)[i]), hold(listed(v)[i])) by {
                        assert(true_when(w, test, here.element(i as nat, "$m1"@, xs[i]), hold(xs[i])));
                    }
                    lemma_every_tells(w, x, "$m1"@, t, s, v, hold);
                } else {
                    let (x, t) = (p->Some_0, *p->Some_2);
                    assert forall|i: int, here: Scope| 0 <= i < listed(v).len() && alike(here, s) implies tells(
                        w, t, #[trigger] here.element(i as nat, "$m1"@, listed(v)[i]), hold(listed(v)[i])) by {
                        assert(true_when(w, test, here.element(i as nat, "$m1"@, xs[i]), hold(xs[i])));
                    }
                    lemma_some_tells(w, x, "$m1"@, t, s, v, hold);
                }
            }
        }
    }
    r
}

verus! {

/// Whether a test tells of each element of a list, as `$m1`, what `hold` says.
pub(super) open spec fn at_each(
    w: World,
    test: Predicate,
    s: Scope,
    xs: Seq<Value>,
    hold: spec_fn(Value) -> bool,
) -> bool {
    forall|i: int, here: Scope|
        0 <= i < xs.len() && alike(here, s) ==> true_when(
            w,
            test,
            #[trigger] here.element(i as nat, "$m1"@, xs[i]),
            hold(xs[i]),
        )
}

/// How many of a path's fields are repeated.
pub(super) open spec fn lists_in(steps: Seq<Said>) -> nat
    decreases steps.len(),
{
    if steps.len() == 0 {
        0
    } else {
        lists_in(steps.drop_last()) + if steps.last() matches Said::Field(_, true) {
            1nat
        } else {
            0
        }
    }
}

/// Whether all of a list are so, or one is.
pub(super) open spec fn over_all(
    every: bool,
    xs: Seq<Value>,
    hold: spec_fn(Value) -> bool,
) -> bool {
    if every {
        forall|i: int| 0 <= i < xs.len() ==> hold(#[trigger] xs[i])
    } else {
        exists|i: int| 0 <= i < xs.len() && hold(#[trigger] xs[i])
    }
}

/// Whether each element of a list is a value and no list, as those of every repeated field
/// of the schema are.
pub(super) open spec fn are_items(xs: Seq<Value>) -> bool {
    forall|i: int| 0 <= i < xs.len() ==> !((#[trigger] xs[i]) is List) && !(xs[i] is Missing)
}

/// Such a list has its elements in the value that its column is read as, also where it has
/// one and is read as that one.
pub(super) proof fn lemma_items(xs: Seq<Value>)
    requires
        are_items(xs),
    ensures
        listed(listing(xs)) == xs,
        !(listing(xs) is Missing),
{
    if xs.len() == 1 {
        assert(one(xs[0]) == xs[0]);
        assert(listed(listing(xs)) =~= xs);
    }
}

/// Whether nothing stands for the elements of a list: it has some, or an empty one is
/// taken as it is. The other reading puts the zero value of the field's type there, and
/// which that is is the catalogue's data. Nor is it longer than a count can say, and each
/// of its elements is one ([`are_items`]).
pub(super) open spec fn known_list(e: Env, xs: Seq<Value>) -> bool {
    are_items(xs) && xs.len() <= i64::MAX && (xs.len() > 0 || !second(e, "yaral:empty_list"@))
}

/// The field of the `any` or `all` of a comparison.
pub(super) open spec fn field_of(part: Part) -> Option<Path> {
    match each_side(part).is {
        Kind::Each(_, of) => match of.is {
            Kind::Field(path) => Some(path),
            _ => None,
        },
        _ => None,
    }
}

/// What `any` and `all` of a field in a comparison need: no groups; a path that the
/// lowering reads as a whole, whose last field is its one repeated one; a list that is
/// known ([`known_list`]); and at each element what a comparison needs of its sides.
pub(super) open spec fn list_ready(
    l: Lowering,
    ctx: Ctx,
    q: Asked,
    part: Part,
    depth: nat,
) -> bool {
    field_of(part) matches Some(path) && {
        &&& !(ctx is Grouped)
        &&& reads_column(l, path, true, ctx, q)
        &&& ends_repeated(steps_at(l, path))
        &&& lists_in(steps_at(l, path)) == 1
        &&& !nested(q, path)
        &&& known_list(q.env, whole(q, path))
        &&& forall|i: int|
            0 <= i < whole(q, path).len() ==> each_ready(
                l,
                ctx,
                q,
                part,
                depth,
                #[trigger] whole(q, path)[i],
            )
    }
}

/// What a lowering that has grown needs of the list is what it needed.
pub(super) proof fn lemma_same_list(
    was: Lowering,
    is: Lowering,
    ctx: Ctx,
    q: Asked,
    part: Part,
    depth: nat,
)
    requires
        widens(was, is),
    ensures
        list_ready(is, ctx, q, part, depth) == list_ready(was, ctx, q, part, depth),
        forall|v: Value| #[trigger]
            each_ready(is, ctx, q, part, depth, v) == each_ready(was, ctx, q, part, depth, v),
{
    lemma_same_sides(was, is, ctx, q, part, depth);
    if let Some(path) = field_of(part) {
        assert forall|i: int| 0 <= i < was.inputs@.len() implies (#[trigger] is.inputs@[i]).var
            == was.inputs@[i].var by {
            assert(input_grows(was.inputs@[i], is.inputs@[i]));
        }
        lemma_same_located(was, is, path);
        lemma_same_input(was.inputs@, is.inputs@, path.of@, 0);
        if let Some(i) = input_of(was, path.of@) {
            assert(input_grows(was.inputs@[i], is.inputs@[i]));
        }
    }
}

/// Of two predicates, the first is taken where the environment does not take the second.
pub(super) proof fn lemma_first_tells(
    w: World,
    open: means::Open<means::Predicate>,
    at: Scope,
    one: bool,
)
    requires
        open.candidates matches Some(of) && of.len() == 2 && tells(w, of[0], at, one),
        !second(w.env, open.id),
    ensures
        tells(w, means::Predicate::Open(open), at, one),
{
    reveal(tells);
    broadcast use opentide_semantics::spelled::lemma_open_pred;

}

/// What a comparison says of each value that its `any` or `all` takes.
pub(super) open spec fn at_one(q: Asked, part: Part, depth: nat) -> spec_fn(Value) -> bool {
    |v: Value| atom(q, part, depth, Some(v))
}

/// What the test that is made with an element says where a value is that element.
#[verifier::spinoff_prover]
proof fn lemma_one_element(
    under: Lowering,
    tested: Lowering,
    ctx: Ctx,
    q: Asked,
    w: World,
    there: Scope,
    part: Part,
    depth: nat,
    element: Term,
    test: Predicate,
    v: Value,
)
    requires
        fits(tested, ctx, q, w, there),
        of_each(part),
        depth + 1 < depth_limit(),
        under.quantified == Some((each_side(part).at, element)),
        gives_each(under, tested, test, part, ctx, depth),
        worth(w, element, there, v),
        each_ready(under, ctx, q, part, depth, v),
    ensures
        true_when(w, test, there, at_one(q, part, depth)(v)),
{
    hide(fits);
    hide(grows);
    hide(atom);
    hide(each_ready);
    if let Some((at, own)) = under.quantified {
        assert(at == each_side(part).at);
        assert(own == element);
        assert(worth(w, own, there, v));
        assert(true_when(w, test, there, atom(q, part, depth, Some(v))));
    }
    assert(at_one(q, part, depth)(v) == atom(q, part, depth, Some(v)));
}

/// The test that is made with an element says at each element what the meaning does.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_each_element(
    was: Lowering,
    under: Lowering,
    tested: Lowering,
    is: Lowering,
    ctx: Ctx,
    q: Asked,
    w: World,
    s: Scope,
    part: Part,
    depth: nat,
    element: Term,
    test: Predicate,
)
    requires
        widens(was, under),
        widens(tested, is),
        fits(is, ctx, q, w, s),
        of_each(part),
        depth + 1 < depth_limit(),
        list_ready(was, ctx, q, part, depth),
        under.quantified == Some((each_side(part).at, element)),
        gives_each(under, tested, test, part, ctx, depth),
        forall|w: World, s: Scope, v: Value|
            s.elements.contains_pair("$m1"@, v) ==> #[trigger] worth(w, element, s, v),
    ensures
        at_each(w, test, s, whole(q, field_of(part)->0), at_one(q, part, depth)),
{
    hide(fits);
    hide(widens);
    hide(atom);
    hide(gives_each);
    hide(each_ready);
    let xs = whole(q, field_of(part)->0);
    let hold = at_one(q, part, depth);
    lemma_same_list(was, under, ctx, q, part, depth);
    assert forall|i: int, here: Scope| 0 <= i < xs.len() && alike(here, s) implies true_when(
        w,
        test,
        #[trigger] here.element(i as nat, "$m1"@, xs[i]),
        hold(xs[i]),
    ) by {
        let there = here.element(i as nat, "$m1"@, xs[i]);
        assert(there.elements.contains_pair("$m1"@, xs[i]));
        lemma_fits_elsewhere(is, ctx, q, w, s, there);
        lemma_fits_fewer(tested, is, ctx, q, w, there);
        assert(worth(w, element, there, xs[i]));
        assert(each_ready(was, ctx, q, part, depth, xs[i]));
        assert(each_ready(under, ctx, q, part, depth, xs[i]));
        lemma_one_element(under, tested, ctx, q, w, there, part, depth, element, test, xs[i]);
    }
}

/// The meaning of `any` or `all` of a field in a comparison: that of each element.
pub(super) proof fn lemma_each_holds(q: Asked, part: Part, depth: nat)
    requires
        of_each(part),
        depth < depth_limit(),
        field_of(part) matches Some(path) && !nested(q, path) && known_list(q.env, whole(q, path)),
    ensures
        each_side(part).is matches Kind::Each(every, _) && holds(q, part, depth) == over_all(
            every,
            whole(q, field_of(part)->0),
            at_one(q, part, depth),
        ),
{
    let hold = at_one(q, part, depth);
    let xs = whole(q, field_of(part)->0);
    let each = each_side(part);
    if let Kind::Compare(left, _, right, _) = part.is {
        assert(eaches(*left) + eaches(*right) =~= seq![each]);
        assert(eaches_of(part) =~= seq![each]);
        assert(each_list(q, field_of(part)->0) == xs);
        assert(holds(q, part, depth) == tested(q, part, depth));
        assert forall|i: int| 0 <= i < xs.len() implies hold(#[trigger] xs[i]) == atom(
            q,
            part,
            depth,
            Some(xs[i]),
        ) by {}
    }
}

} // verus!
