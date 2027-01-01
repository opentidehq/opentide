//! `any` and `all` of a path: the test that reads it, around every repeated
//! level of the path.
//!
//! Verus: proved here. What `any` and `all` of a field in `=` or `!=` with a
//! literal give is said by the meaning; of another test they are said to be
//! `some` or `every` element of the list, as what makes that test says nothing of
//! it at one element.
#[cfg(verus_keep_ghost)]
#[cfg(verus_keep_ghost)]
use crate::kuery::meaning::under_keys;
use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_semantics::algebra::values::lemma_two_to;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::decimal as decimal_text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Key, Text, Value, key, one, two_to};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::Case;
use opentide_yaral::reading::{Kind, Part, Sign};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::NEST;
#[cfg(verus_keep_ghost)]
use super::boxes::{box_value, eachless, lemma_eachless_all, lemma_grows_on, readable, simple};
#[cfg(verus_keep_ghost)]
use super::columns::{
    lemma_one_grew, lemma_path_worth, lemma_placed, reads_column, reads_column_of,
};
use super::compare::{Compare, test_of as test_sides};
#[cfg(verus_keep_ghost)]
use super::compare::{
    compared, each_side, gives_each, is_each, lemma_compared_tells, made_as, of_each, written,
};
#[cfg(verus_keep_ghost)]
use super::each::{
    are_items, at_each, at_one, field_of, known_list, lemma_each_element, lemma_each_holds,
    lemma_first_tells, lemma_items, list_ready, lists_in, over_all,
};
use super::each::{asks_for_a_text, over};
use super::expr::itself;
#[cfg(verus_keep_ghost)]
use super::expr::{
    covered, gives_truth, lemma_placed_true, lemma_placed_worth, lemma_still, test_ready,
};
use super::fields::{self, Zero};
#[cfg(verus_keep_ghost)]
use super::fields::{element_name, is_a_list, lemma_level_parts, level_parts, since_list};
#[cfg(verus_keep_ghost)]
use super::fits::{
    fits, grows, has_counted, input_grows, lemma_fits_fewer, listing, located, proved_in, read_term,
};
#[cfg(verus_keep_ghost)]
use super::funcs;
use super::kinds::aggregates;
#[cfg(verus_keep_ghost)]
use super::kinds::is_aggregate;
#[cfg(verus_keep_ghost)]
use super::meaning::asked::Asked;
#[cfg(verus_keep_ghost)]
use super::meaning::fields::whole as whole_list;
#[cfg(verus_keep_ghost)]
use super::meaning::{atom, depth_limit, holds};
#[cfg(verus_keep_ghost)]
use super::nested::names_typed;
#[cfg(verus_keep_ghost)]
use super::own::{all_fields, or_none};
use super::parts::parts_of;
#[cfg(verus_keep_ghost)]
use super::parts::{children, lemma_preorder, pointed, preorder, preorders};
#[cfg(verus_keep_ghost)]
use super::spelled::{all_said, ends_repeated, said, written_as};
use super::{Ctx, Lowering};
#[cfg(verus_keep_ghost)]
use crate::called::how_many;
use crate::called::size;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Constant, Predicate, Term};
#[cfg(verus_keep_ghost)]
use crate::made::{plainly, says, says_term};
use crate::profile::Lowers;
#[cfg(verus_keep_ghost)]
use crate::profile::Profile;
#[cfg(verus_keep_ghost)]
use crate::told::algebra::lemma_choose_gives;
#[cfg(verus_keep_ghost)]
use crate::told::{gives, lemma_constant_worth, lemma_open_tells, tells, true_when, worth};
#[cfg(verus_keep_ghost)]
use crate::words::Truth;

#[verus_verify]
impl Lowering<'_, '_> {
    /// Whether an `any` or `all` is in a part.
    #[verus_spec(r =>
        ensures
            r == has_each(*expr),
            eachless(*expr) ==> !r,
    )]
    pub(super) fn has_quantifier(expr: &Part) -> bool {
        let mut parts = Vec::new();
        parts_of(expr, &mut parts);
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= parts@.len(),
                pointed(parts@) =~= preorder(*expr),
                forall|m: int| 0 <= m < i ==> !((#[trigger] preorder(*expr)[m]).is is Each),
            decreases parts@.len() - i,
        ))]
        while i < parts.len() {
            if matches!(parts[i].is, Kind::Each(..)) {
                proof! {
                    if eachless(*expr) {
                        lemma_eachless_all(*expr);
                        assert(!(pointed(parts@)[i as int].is is Each));
                    }
                }
                proof! { assert(preorder(*expr)[i as int] == *parts@[i as int]); }
                return true;
            }
            proof! { assert(preorder(*expr)[i as int] == *parts@[i as int]) by { assert(pointed(parts@)[i as int] == *parts@[i as int]); } }
            i += 1;
        }
        false
    }
}

#[verus_verify]
impl Lowering<'_, '_> {
    /// `any` or `all` of a path around the test that reads it, over its repeated
    /// level. Nothing where the path has several, where there are groups, or
    /// where the quantifier is not one that the test reads
    /// ([`Self::quantified_inside`]).
    #[verus_spec(r =>
        requires
            depth < NEST,
        ensures
            quantifies_inside(*old(self).profile, *expr) ==> r is None && *final(self) == *old(self),
            of_each(*expr) && depth + 1 < depth_limit() ==> match r {
                Some(made) => gives_truth(*old(self), *final(self), made, *expr, ctx, depth as nat),
                None => ctx is Grouped || (field_of(*expr) matches Some(path) ==> !(located(*old(self), path) matches Some((i, steps))
                    && ends_repeated(steps) && lists_in(steps) == 1)),
            },
        decreases *expr, 6nat, 2nat,
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(clippy::too_many_lines, reason = "one walk, with its proof")
    )]
    pub(super) fn quantify(&mut self, expr: &Part, ctx: Ctx, depth: u32) -> Option<Predicate> {
        proof_decl! { let ghost was = *self; }
        proof! { lemma_still(was); }
        if self.quantified_inside(expr) {
            proof! {
                if of_each(*expr) {
                    lemma_each_not_inside(*was.profile, *expr);
                }
            }
            return None;
        }
        proof! {
            if of_each(*expr) {
                lemma_each_first(*expr);
            }
        }
        let (at, all, path) = first_each(expr)?;
        proof! {
            if of_each(*expr) {
                lemma_each_first(*expr);
            }
        }
        let path = itself(path);
        if !matches!(path.is, Kind::Field(_)) {
            return None;
        }
        let (input, typed) = self.locate(path)?;
        let place = self.session.place(at);
        proof_decl! { let ghost steps = typed.steps@; }
        proof! { lemma_level_parts(steps); }
        let mut made = self.levels(input, &typed, place, ctx)?;
        proof_decl! { let ghost read = *self; }
        // No page says which list the `any` of a path through two repeated fields goes over.
        if made.levels.len() > 1 {
            return None;
        }
        // Its element is `$m1`.
        let (list, _) = made.levels.pop()?;
        proof_decl! { let ghost (found, leaf) = (list, made.leaf); }
        let saved = self.quantified.take();
        self.quantified = Some((at, made.leaf));
        proof_decl! { let ghost under = *self; }
        let body = self.test_of(expr, ctx, depth);
        proof_decl! { let ghost (test, tested) = (body, *self); }
        self.quantified = saved;
        // Where the path itself is beside a text, an empty one that is not that
        // text changes neither: `any` finds nothing in it, and `all` nothing
        // against it.
        let plain = matches!(made.zero, Zero::Text) && asks_for_a_text(expr, all);
        // The outermost level is the test as the query writes it.
        let whole = self.session.place(expr.at);
        let r = self.around_level(list, body, all, plain, &made.zero, place, whole);
        proof! {
            if of_each(*expr) && depth + 1 < depth_limit() && proved_in(was) {
                assert(saved == was.quantified);
                assert forall|name: Seq<char>| #[trigger] has_counted(read, name) implies has_counted(*self, name) by {
                    assert(has_counted(under, name));
                    assert(has_counted(tested, name));
                }
                lemma_grows_on(was, read, *self);
                assert forall|q: Asked, w: World, s: Scope|
                    #![trigger fits(*self, ctx, q, w, s), holds(q, *expr, depth as nat)]
                    fits(*self, ctx, q, w, s) && test_ready(was, ctx, q, *expr, depth as nat)
                        implies true_when(w, r, s, holds(q, *expr, depth as nat)) by {
                    let of = field_of(*expr)->0;
                    let xs = whole_list(q, of);
                    let hold = at_one(q, *expr, depth as nat);
                    assert(list_ready(was, ctx, q, *expr, depth as nat));
                    assert(located(was, of) == Some((input as int, all_said(steps))));
                    assert(level_parts(steps).len() == 1);
                    lemma_fits_fewer(read, *self, ctx, q, w, s);
                    assert(reads_column(was, of, true, ctx, q));
                    lemma_path_worth(was, read, of, input as int, all_said(steps), true, ctx, q, w, s, found);
                    assert(worth(w, found, s, listing(xs)));
                    assert(since_list(steps) =~= Seq::<fields::Step>::empty()) by {
                        assert(steps.len() > 0 && is_a_list(steps.last())) by {
                            assert(all_said(steps).last() == said(steps.last()));
                        }
                    }
                    assert forall|w: World, s: Scope, v: Value|
                        s.elements.contains_pair("$m1"@, v) implies #[trigger] worth(w, leaf, s, v) by {
                        assert(element_name(0) =~= "$m1"@) by {
                            reveal_strlit("$m1");
                            reveal_strlit("$m");
                            lemma_one_digit();
                        }
                    }
                    lemma_each_element(was, under, tested, *self, ctx, q, w, s, *expr, depth as nat, leaf, test);
                    assert(true_when(w, r, s, over_all(all, xs, hold)));
                    lemma_each_holds(q, *expr, depth as nat);
                }
            }
        }
        Some(r)
    }

    /// Some or every element of a list, as `$m1`, meets a test. An
    /// empty list is open: it is one zero value alone, unless that changes nothing
    /// (`plain`).
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope, xs: Seq<Value>, hold: spec_fn(Value) -> bool|
                #![trigger at_each(w, body, s, xs, hold), over_all(all, xs, hold)]
                self.profile.says().language == "yaral"@ && worth(w, list, s, listing(xs))
                    && at_each(w, body, s, xs, hold) && known_list(w.env, xs) ==> true_when(w, r, s, over_all(all, xs, hold)),
    )]
    #[expect(clippy::too_many_arguments, reason = "the parts of one test")]
    fn around_level(
        &self,
        list: Term,
        body: Predicate,
        all: bool,
        plain: bool,
        zero: &Zero,
        place: ByteSpan,
        whole: ByteSpan,
    ) -> Predicate {
        proof_decl! { let ghost (found, test) = (list, body); }
        if plain {
            return over_at(list, body, all, whole);
        }
        let twice = list.again();
        proof_decl! { let ghost same = twice; }
        let again = body.again();
        let one = over_at(list, body, all, whole);
        let padded = self.padded_level(&twice, zero, place);
        let other = over_at(padded, again, all, whole);
        proof_decl! { let ghost (a, b) = (one, other); }
        let why = self.profile.unknown("empty_list");
        let r = Predicate::open(&why, one, other);
        proof! {
            reveal_strlit("empty_list");
            reveal_strlit("yaral");
            reveal_strlit("yaral:empty_list");
            assert forall|w: World, s: Scope, xs: Seq<Value>, hold: spec_fn(Value) -> bool|
                    #![trigger at_each(w, test, s, xs, hold), over_all(all, xs, hold)]
                    self.profile.says().language == "yaral"@ && worth(w, found, s, listing(xs))
                        && at_each(w, test, s, xs, hold) && known_list(w.env, xs) implies true_when(w, r, s, over_all(all, xs, hold)) by {
                    assert(why.name() =~= "yaral:empty_list"@);
                    let so = over_all(all, xs, hold);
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

    /// A list, or the zero value of the field's type alone where it is empty.
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope, xs: Seq<Value>| #[trigger] worth(w, *list, s, listing(xs)) && 0 < xs.len() <= i64::MAX && are_items(xs)
                ==> worth(w, r, s, listing(xs)),
    )]
    fn padded_level(&self, list: &Term, zero: &Zero, place: ByteSpan) -> Term {
        let value = match zero.term(self.profile) {
            Some(value) => value,
            None => Term::constant(Constant::Missing),
        };
        let first = list.again();
        proof_decl! { let ghost same = first; }
        let count = size(first);
        proof_decl! { let ghost counted = count; }
        let count = count.at(place, &[]);
        proof_decl! { let ghost placed = count; }
        let none = Term::constant(Constant::Int(0));
        proof_decl! { let ghost bare_none = none; }
        let none = none.at(place, &[]);
        proof_decl! { let ghost nothing = none; }
        let made = test_sides(count, Compare::Eq, none, None, false, false);
        proof_decl! { let ghost bare = made; }
        let empty = made.at(place, &[]);
        proof_decl! { let ghost is_empty = empty; }
        let alone = Term::call("list", vec![value.at(place, &[])]);
        let alone = alone.at(place, &[]);
        let otherwise = list.again();
        proof_decl! { let ghost rest = otherwise; }
        let cases = vec![(empty, alone)];
        proof_decl! { let ghost given = cases@; }
        let chosen = Term::choose(cases, Some(otherwise));
        proof_decl! { let ghost unplaced = chosen; }
        let r = chosen.at(place, &[]);
        proof! {
            assert forall|w: World, s: Scope, xs: Seq<Value>| #[trigger] worth(w, *list, s, listing(xs)) && 0 < xs.len() <= i64::MAX && are_items(xs)
                implies worth(w, r, s, listing(xs)) by {
                let v = listing(xs);
                lemma_items(xs);
                let n = Value::Int(xs.len() as int);
                let zero = Value::Int(0);
                assert(worth(w, same, s, v));
                assert(worth(w, counted, s, how_many(v)));
                assert(how_many(v) == n);
                lemma_placed_worth(w, placed, counted, s, n);
                lemma_constant_worth(w, Constant::Int(0), bare_none, s);
                lemma_placed_worth(w, nothing, bare_none, s, zero);
                assert(one(n) == n && one(zero) == zero);
                assert forall|p: means::Predicate| #[trigger] says(bare.formal(), p) implies tells(w, p, s, false) by {
                    let parts = choose|parts: Seq<formal::Json>| #[trigger] made_as(parts, placed, nothing, Sign::Eq, None, false)
                        && parts.len() == 3 && parts[2] == bare.formal();
                    lemma_compared_tells(w, parts, placed, nothing, Sign::Eq, None, false, p, s, n, zero);
                    assert(!compared(false, n, zero, Sign::Eq, Case::Exact)) by {
                        lemma_two_to(1074, 0);
                        let unit = two_to(1074) as int;
                        assert(xs.len() * unit != 0) by (nonlinear_arith)
                            requires
                                xs.len() > 0,
                                unit >= 1,
                        ;
                        assert(key(n) == Key::Number(xs.len() * unit));
                        assert(key(zero) == Key::Number(0 * unit));
                    }
                }
                assert(true_when(w, bare, s, false));
                lemma_placed_true(w, is_empty, bare, s, false);
                assert(worth(w, rest, s, v));
                assert forall|x: means::Term| #[trigger] says_term(unplaced.formal(), x) implies gives(w, x, s, v) by {
                    let ps = x->Choose_0;
                    let other = x->Choose_1;
                    assert(given.len() == 1 && given[0].0 == is_empty);
                    lemma_choose_gives(w, ps, other, s, 1, seq![false], v);
                }
                lemma_placed_worth(w, r, unplaced, s, v);
            }
        }
        r
    }

    /// The repeated levels of a path, as [`fields::Input::quantified`] gives them,
    /// with the outermost list read where `ctx` reads the input. Nothing where the
    /// path has none, or there are groups, which have no lists of an event.
    #[verus_spec(r =>
        ensures
            grows(*old(self), *final(self)),
            ctx != Ctx::Grouped && input < old(self).inputs@.len() ==> (r is Some <==> level_parts(path.steps@).len() > 0),
            ctx == Ctx::Grouped || input >= old(self).inputs@.len() ==> r is None,
            r matches Some(made) ==> {
                let parts = level_parts(path.steps@);
                &&& made.levels@.len() == parts.len()
                &&& forall|n: int| 0 <= n < made.levels@.len() ==> (#[trigger] made.levels@[n]).1@ == element_name(n)
                &&& reads_column_of(*old(self), *final(self), made.levels@[0].0, input as int, written_as(all_said(parts[0])), ctx)
                &&& plainly(made.levels@[0].0.formal())
                &&& forall|n: int| 0 < n < made.levels@.len() && all_fields(parts[n]) ==> forall|w: World, s: Scope, v: Value|
                    s.elements.contains_pair(element_name(n - 1), v) ==> #[trigger] worth(
                        w,
                        (#[trigger] made.levels@[n]).0,
                        s,
                        or_none(under_keys(v, names_typed(parts[n]))),
                    )
                &&& since_list(path.steps@).len() == 0 ==> forall|w: World, s: Scope, v: Value|
                    s.elements.contains_pair(element_name(made.levels@.len() - 1), v) ==> #[trigger] worth(w, made.leaf, s, v)
            },
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    pub(super) fn levels(
        &mut self,
        input: usize,
        path: &fields::Path,
        place: ByteSpan,
        ctx: Ctx,
    ) -> Option<fields::Quantified> {
        proof_decl! { let ghost was = *self; }
        proof! { lemma_still(was); }
        if matches!(ctx, Ctx::Grouped) || input >= self.inputs.len() {
            return None;
        }
        let mut made = self.inputs[input].quantified(self.profile, path, place);
        proof! {
            assert(self.inputs@ =~= was.inputs@.update(input as int, self.inputs@[input as int]));
            lemma_one_grew(was, *self, input as int);
        }
        if made.levels.is_empty() {
            return None;
        }
        // The column of the outermost list is where the join reads it.
        if let Some(column) = &made.column {
            proof_decl! { let ghost had = made.levels@; }
            let (_, element) = made.levels.remove(0);
            let named = self.named(input, column.as_str(), ctx);
            proof_decl! { let ghost bare = named; }
            let list = named.at(place, self.session.via());
            proof_decl! { let ghost read = list; }
            made.levels.insert(0, (list, element));
            proof! {
                lemma_placed(read, bare, read_term(*self, input as int, column@, ctx));
                assert(read_term(*self, input as int, column@, ctx) == read_term(was, input as int, column@, ctx)) by {
                    assert(input_grows(was.inputs@[input as int], self.inputs@[input as int]));
                }
                assert(made.levels@.len() == had.len());
                assert forall|n: int| 0 < n < had.len() implies #[trigger] made.levels@[n] == had[n] by {}
                assert(made.levels@[0].0 == read && made.levels@[0].1 == had[0].1);
            }
        }
        Some(made)
    }

    /// The test a comparison, a list test or a call makes, with the quantified
    /// path standing for one element.
    #[verus_spec(r =>
        requires
            depth < NEST,
        ensures
            expr.is is Compare ==> {
                &&& covered(*expr, depth as nat) && !of_each(*expr) ==> gives_truth(*old(self), *final(self), r, *expr, ctx, depth as nat)
                &&& gives_each(*old(self), *final(self), r, *expr, ctx, depth as nat)
            },
            expr.is is In && covered(*expr, depth as nat) ==> gives_truth(*old(self), *final(self), r, *expr, ctx, depth as nat),
            expr.is is Call && funcs::covered(*expr, depth as nat) && simple(*expr) ==> gives_truth(
                *old(self),
                *final(self),
                r,
                *expr,
                ctx,
                depth as nat,
            ),
            !(expr.is is Compare || expr.is is In || expr.is is Call) ==> {
                &&& grows(*old(self), *final(self))
                &&& forall|q: Asked, w: World, s: Scope|
                    #![trigger fits(*final(self), ctx, q, w, s), box_value(q, "yaral"@, *expr, false)]
                    fits(*final(self), ctx, q, w, s) && simple(*expr) && readable(
                        *old(self),
                        ctx,
                        q,
                        *expr,
                        false,
                    ) ==> true_when(w, r, s, one(box_value(q, "yaral"@, *expr, false)) == Value::Bool(true))
            },
        decreases *expr, 6nat, 1nat,
    )]
    pub(super) fn test_of(&mut self, expr: &Part, ctx: Ctx, depth: u32) -> Predicate {
        match &expr.is {
            Kind::Compare(..) => self.comparison_of(expr, ctx, depth),
            Kind::In(..) => self.within_of(expr, ctx, depth),
            Kind::Call(call) => self.call_truth_of(expr, call, ctx, depth),
            _ => self.boxed_truth(expr, ctx),
        }
    }

    /// Whether an `any` or `all` in a test is not one the test itself reads: it
    /// is of a test inside it, which what is around can turn round, or of what
    /// an aggregate reads, over the rows of a group where no element stands.
    /// A quantifier around this test would then say something else.
    #[verus_spec(r =>
        ensures
            r == quantifies_inside(*self.profile, *expr),
    )]
    fn quantified_inside(&self, expr: &Part) -> bool {
        let mut parts: Vec<&Part> = Vec::new();
        parts_of(expr, &mut parts);
        proof! { assert(pointed(parts@) =~= preorder(*expr)); }
        let mut n = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n <= parts@.len(),
                pointed(parts@) == preorder(*expr),
                forall|m: int| 0 <= m < n ==> !#[trigger] quantified_at(*self.profile, *expr, m),
            decreases parts@.len() - n,
        ))]
        while n < parts.len() {
            let part: &Part = parts[n];
            proof! { assert(preorder(*expr)[n as int] == *part) by { assert(pointed(parts@)[n as int] == *parts@[n as int]); } }
            let found = match &part.is {
                Kind::Call(call) if aggregates(call.name.as_str()) => Self::has_quantifier(part),
                // The first part is the test itself.
                Kind::Call(call) => {
                    let row = self.profile.row("function", call.name.as_str());
                    let test = match row {
                        Some(row) => matches!(row.lowers, Lowers::Test(_)),
                        None => false,
                    };
                    n > 0 && test && Self::has_quantifier(part) && !only_asks_whether(expr, part)
                }
                Kind::Compare(..) | Kind::In(..) => {
                    n > 0 && Self::has_quantifier(part) && !only_asks_whether(expr, part)
                }
                // The test itself is none of these.
                Kind::And(_) | Kind::Or(_) | Kind::Not(_) | Kind::Of(..) => {
                    Self::has_quantifier(part)
                }
                Kind::If(of) => !of.is_empty() && Self::has_quantifier(&of[0]),
                _ => false,
            };
            if found {
                proof! { assert(quantified_at(*self.profile, *expr, n as int)); }
                return true;
            }
            n += 1;
        }
        false
    }
}

/// `some` or `every` element of a list, as `$m1`, placed.
#[verus_spec(r =>
    ensures
        forall|w: World, s: Scope, xs: Seq<Value>, hold: spec_fn(Value) -> bool|
            #![trigger at_each(w, body, s, xs, hold), over_all(all, xs, hold)]
            are_items(xs) && worth(w, list, s, listing(xs)) && at_each(w, body, s, xs, hold) ==> true_when(w, r, s, over_all(all, xs, hold)),
)]
fn over_at(list: Term, body: Predicate, all: bool, at: ByteSpan) -> Predicate {
    proof_decl! { let ghost (found, test) = (list, body); }
    let made = over(list, body, all);
    proof_decl! { let ghost bare = made; }
    let r = made.at(at, &[]);
    proof! {
        assert forall|w: World, s: Scope, xs: Seq<Value>, hold: spec_fn(Value) -> bool|
            #![trigger at_each(w, test, s, xs, hold), over_all(all, xs, hold)]
            are_items(xs) && worth(w, found, s, listing(xs)) && at_each(w, test, s, xs, hold) implies true_when(w, r, s, over_all(all, xs, hold)) by {
            assert(true_when(w, bare, s, over_all(all, xs, hold)));
            lemma_placed_true(w, r, bare, s, over_all(all, xs, hold));
        }
    }
    r
}

/// The first `any` or `all` in a part: where it is, which of the two it is, and
/// what it is of.
#[verus_spec(r =>
    ensures
        match r {
            Some((at, all, of)) => exists|n: int| #[trigger] is_first_each(*expr, n) && preorder(*expr)[n].at == at
                && (preorder(*expr)[n].is matches Kind::Each(every, path) && every == all && *path == *of),
            None => !has_each(*expr),
        },
)]
fn first_each(expr: &Part) -> Option<(ByteSpan, bool, &Part)> {
    let mut parts: Vec<&Part> = Vec::new();
    parts_of(expr, &mut parts);
    proof! { assert(pointed(parts@) =~= preorder(*expr)); }
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= parts@.len(),
            pointed(parts@) == preorder(*expr),
            forall|m: int| 0 <= m < n ==> !((#[trigger] preorder(*expr)[m]).is is Each),
        decreases parts@.len() - n,
    ))]
    while n < parts.len() {
        let part: &Part = parts[n];
        proof! { assert(preorder(*expr)[n as int] == *part) by { assert(pointed(parts@)[n as int] == *parts@[n as int]); } }
        if let Kind::Each(all, of) = &part.is {
            proof! { assert(is_first_each(*expr, n as int)); }
            return Some((part.at, *all, of));
        }
        n += 1;
    }
    None
}

/// Whether a test is `inside = true` or `inside != false`, which says what
/// `inside` alone does.
#[verus_spec(r =>
    ensures
        r == asks_whether(*test, *inside),
)]
fn only_asks_whether(test: &Part, inside: &Part) -> bool {
    let Kind::Compare(left, sign, right, _) = &test.is else {
        return false;
    };
    let same = match sign {
        Sign::Eq => true,
        Sign::Ne => false,
        _ => return false,
    };
    // A part that is another's own is where that one is ([`super::expr::itself`]).
    matches!(right.is, Kind::Bool(truth) if truth == same)
        && left.at.start == inside.at.start
        && left.at.end == inside.at.end
        || matches!(left.is, Kind::Bool(truth) if truth == same)
            && right.at.start == inside.at.start
            && right.at.end == inside.at.end
}

verus! {

/// Whether `inside` is what `test` asks to be true: `inside = true`, `inside !=
/// false`, either side first.
pub(super) open spec fn asks_whether(test: Part, inside: Part) -> bool {
    test.is matches Kind::Compare(left, sign, right, _) && (sign is Eq || sign is Ne) && {
        ||| right.is == Kind::Bool(sign is Eq) && left.at == inside.at
        ||| left.is == Kind::Bool(sign is Eq) && right.at == inside.at
    }
}

/// Whether an `any` or `all` is in a part.
pub(super) open spec fn has_each(part: Part) -> bool {
    exists|k: int| 0 <= k < preorder(part).len() && (#[trigger] preorder(part)[k]).is is Each
}

/// Whether the profile's row of a function lowers it to a test.
pub(super) open spec fn lowers_test(profile: Profile, name: Text) -> bool {
    profile.says().rows.contains_key(("function"@, name)) && profile.says().rows[(
        "function"@,
        name,
    )].lowers is Test
}

/// Whether the part at `n` of a test has an `any` or `all` that the test does not
/// read itself: it is in what an aggregate reads, in a test inside the test (that
/// is not only asked to be true), under `and`, `or`, `not` and `of`, or in the
/// condition of an `if`.
pub(super) open spec fn quantified_at(profile: Profile, test: Part, n: int) -> bool {
    let part = preorder(test)[n];
    0 <= n < preorder(test).len() && match part.is {
        Kind::Call(call) => has_each(part) && (is_aggregate(call.name@) || n > 0 && lowers_test(
            profile,
            call.name@,
        ) && !asks_whether(test, part)),
        Kind::Compare(..) | Kind::In(..) => n > 0 && has_each(part) && !asks_whether(test, part),
        Kind::And(_) | Kind::Or(_) | Kind::Not(_) | Kind::Of(..) => has_each(part),
        Kind::If(of) => of@.len() > 0 && has_each(of@[0]),
        _ => false,
    }
}

/// Whether some part of a test is so ([`quantified_at`]).
pub(super) open spec fn quantifies_inside(profile: Profile, test: Part) -> bool {
    exists|n: int| #[trigger] quantified_at(profile, test, n)
}

/// Whether the first `any` or `all` of a part is at `n` of its parts.
pub(super) open spec fn is_first_each(part: Part, n: int) -> bool {
    &&& 0 <= n < preorder(part).len()
    &&& preorder(part)[n].is is Each
    &&& forall|m: int| 0 <= m < n ==> !((#[trigger] preorder(part)[m]).is is Each)
}

/// What an `any` or `all` is of.
pub(super) open spec fn under_each(part: Part) -> Part {
    match part.is {
        Kind::Each(_, of) => *of,
        _ => part,
    }
}

/// The parts of a comparison of the `any` or `all` of a field and a literal: the
/// comparison, the two of its quantifier side, and the literal, in the order of
/// its sides.
proof fn lemma_each_parts(part: Part)
    requires
        of_each(part),
    ensures
        part.is matches Kind::Compare(left, _, right, _) && ({
            let each = each_side(part);
            let field = under_each(each);
            if is_each(*left) {
                preorder(part) == seq![part, each, field, *right]
            } else {
                preorder(part) == seq![part, *left, each, field]
            }
        }),
{
    if let Kind::Compare(left, _, right, _) = part.is {
        let each = each_side(part);
        let field = under_each(each);
        let other = if is_each(*left) {
            *right
        } else {
            *left
        };
        assert(written(other));
        assert(children(other) =~= Seq::<Part>::empty());
        assert(children(field) =~= Seq::<Part>::empty());
        lemma_preorder(other);
        lemma_preorder(field);
        assert(preorders(Seq::<Part>::empty()) =~= Seq::<Part>::empty());
        assert(preorder(other) =~= seq![other]);
        assert(preorder(field) =~= seq![field]);
        assert(children(each) =~= seq![field]);
        lemma_preorder(each);
        assert(seq![field].drop_last() =~= Seq::<Part>::empty());
        assert(preorders(seq![field]) =~= seq![field]);
        assert(preorder(each) =~= seq![each, field]);
        assert(children(part) =~= seq![*left, *right]);
        lemma_preorder(part);
        assert(seq![*left, *right].drop_last() =~= seq![*left]);
        assert(seq![*left].drop_last() =~= Seq::<Part>::empty());
        assert(preorders(seq![*left]) =~= preorder(*left));
        assert(preorders(seq![*left, *right]) =~= preorder(*left) + preorder(*right));
        if is_each(*left) {
            assert(preorder(part) =~= seq![part, each, field, *right]);
        } else {
            assert(preorder(part) =~= seq![part, *left, each, field]);
        }
    }
}

/// The quantifier of such a comparison is the test's own.
proof fn lemma_each_not_inside(profile: Profile, part: Part)
    requires
        of_each(part),
    ensures
        !quantifies_inside(profile, part),
{
    lemma_each_parts(part);
    if let Kind::Compare(left, _, right, _) = part.is {
        assert forall|n: int| !#[trigger] quantified_at(profile, part, n) by {
            if 0 <= n < preorder(part).len() {
                let one = preorder(part)[n];
                if n == 0 {
                    assert(one == part);
                } else {
                    let each = each_side(part);
                    let field = under_each(each);
                    let other = if is_each(*left) {
                        *right
                    } else {
                        *left
                    };
                    assert(one == each || one == field || one == other);
                    assert(written(other));
                }
            }
        }
    }
}

/// It is the first of the comparison's parts.
proof fn lemma_each_first(part: Part)
    requires
        of_each(part),
    ensures
        has_each(part),
        forall|n: int| #[trigger] is_first_each(part, n) ==> preorder(part)[n] == each_side(part),
{
    lemma_each_parts(part);
    if let Kind::Compare(left, _, right, _) = part.is {
        let at: int = if is_each(*left) {
            1
        } else {
            2
        };
        assert(preorder(part)[at] == each_side(part) && preorder(part)[at].is is Each);
        assert forall|n: int| #[trigger] is_first_each(part, n) implies preorder(part)[n]
            == each_side(part) by {
            assert(preorder(part)[at] == each_side(part));
            assert(preorder(part)[at].is is Each);
            if !is_each(*left) {
                assert(written(*left));
                assert(preorder(part)[1] == *left);
                assert(preorder(part)[0] == part);
            } else {
                assert(preorder(part)[0] == part);
            }
        }
    }
}

/// The number 1 is written as its digit.
proof fn lemma_one_digit()
    ensures
        decimal_text(1) == seq!['1'],
{
    reveal_with_fuel(decimal_text, 2);
    assert(decimal_text(1) =~= seq!['1']);
}

} // verus!
