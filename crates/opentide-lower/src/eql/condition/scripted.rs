//! A function as a condition that a script computes.

#[cfg(verus_keep_ghost)]
use super::chain;
#[cfg(verus_keep_ghost)]
use super::connected::{answers, lemma_is};
#[cfg(verus_keep_ghost)]
use super::nulls::{constant_answer, lacking, one_names, some_lack};
#[cfg(verus_keep_ghost)]
use super::script::{
    all_optional, each_worth, lemma_all_worked_step, lemma_fields_add, lemma_no_reads,
    lemma_plain_with, lemma_two_values, lemma_values_ran, some_sure, terms_of, values_read, views, went_on,
    with_field,
};
#[cfg(verus_keep_ghost)]
use super::shape::{any_mapped, lemma_names, lemma_some_names};
use super::{Cond, Lower, reads_a_field};
#[cfg(verus_keep_ghost)]
use crate::eql::meaning::conditions::{
    anywhere, bare, call, constant, is_predicate, later_named, mapped_in, none_mapped,
    odd_network as odd_in, runs_and_holds, runs_with_values, script_call as in_script,
    script_runs, script_says, text_of_call, texts_after, texts_follow,
};
#[cfg(verus_keep_ghost)]
use crate::eql::meaning::values::{
    all_reads, all_worked, are_picks, boxed_name, compared_in_script, index_holds as index_says,
    is_field as field_in, literal_in, names_a_field, reads, some_argument_stops, some_names, stops,
    test_says, type_in, wildcard_shape, worked,
};
#[cfg(verus_keep_ghost)]
use crate::eql::meaning::{self, Asked, asked, is_mapped, read_as, value_of};


#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Op, Predicate, Term};

#[cfg(verus_keep_ghost)]
use crate::glob::{Part, is_like, parts};
#[cfg(verus_keep_ghost)]
use crate::called::{lemma_call_worth, lemma_called, lemma_calls, lemma_option, made_call};
use crate::index::{any_of, in_networks, negated, test};
#[cfg(verus_keep_ghost)]
use crate::indexed::{Written, beside, is_address, is_literal, is_one, itself, own_address};
#[cfg(verus_keep_ghost)]
use crate::made::{
    Reads as _, call_json, case_says, each, op_says, plainly, put_in, says, says_function,
    says_term, terms_say,
};

#[cfg(verus_keep_ghost)]
use crate::told::{
    lemma_test_holds, meets,
    self, alike, gives, lemma_all_tells, lemma_compared, lemma_each, lemma_literal_tells,
    lemma_not_tells, lemma_present_tells, lemma_tests_tell, lemma_text_worth, one_meets, plain,
    tells, tests, there, true_when, worth,
};
use crate::words::{Case, Truth};
#[cfg(verus_keep_ghost)]
use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_semantics::alike::lemma_word;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Fate, Scope, Stop, taken};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form::{function_form, lower_form};
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{some_list, some_missing};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::as_text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::pred;
#[cfg(verus_keep_ghost)]
use opentide_semantics::spelled::{lemma_pred, nth_term};
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::{compare, compared_with, on_texts, test as tested_by};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, lemma_one_is_settled, listed, one};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::Case as Folding;
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::Elements;
use opentide_eql::reading::{Expr, Says};
#[cfg(verus_keep_ghost)]
use opentide_eql::reading::{lemma_parts_smaller, parts_of};

#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{Piece, ends, fold, glob, starts};
use vstd::prelude::*;

#[verus_verify]
impl Lower<'_> {
    /// A condition that a script computes.
    #[verus_spec(r =>
        ensures
            final(self).goes_on(*old(self)),
            final(self).merged == old(self).merged,
            forall|node: Expr, q: Asked, w: World, at: Scope|
                #![trigger answers(w, r, at, meaning::conditions::script_call(q, node))]
                (node.says matches Says::Call { name: n, folded: f, args: a } && n@ == name@
                    && f == folded && a@ == args@)
                    && node.at == old(self).asking && old(self).fits(q, w, at)
                    ==> answers(w, r, at, meaning::conditions::script_call(q, node)),
    )]
    pub(super) fn script_call(
        &mut self,
        name: &str,
        folded: bool,
        args: &[Expr],
        texts: Option<Vec<String>>,
    ) -> Cond {
        self.start(true);
        proof_decl! { let ghost a = *self; }
        let holds = self.script_holds(name, folded, args, texts.as_ref());
        proof_decl! { let ghost (b, said) = (*self, holds); }
        let of = self.answered(holds, true);
        proof_decl! { let ghost (c, answered) = (*self, of); }
        let parts = references(args);
        let of = self.of_constants(of, parts.as_slice(), false);
        proof_decl! { let ghost (d, settled) = (*self, of); }
        // A script also answers where no index has what it reads, if every
        // argument has a value nonetheless: `substring("abc", ?gone)` is `abc`.
        let computes = computes_from_a_field(args);
        let r = match of.has {
            Some(has) if computes => {
                let there = self.computed_anyway(args);
                Cond {
                    holds: of.holds,
                    has: Some(any_of(vec![has, there])),
                    safe: false,
                }
            }
            has => Cond { has, ..of },
        };
        proof! {
            assert forall|node: Expr, q: Asked, w: World, at: Scope|
                #![trigger answers(w, r, at, meaning::conditions::script_call(q, node))]
                (node.says matches Says::Call { name: n, folded: f, args: x } && n@ == name@
                    && f == folded && x@ == args@)
                    && node.at == old(self).asking && old(self).fits(q, w, at)
                    implies answers(w, r, at, meaning::conditions::script_call(q, node)) by {
                assert(a.fits(q, w, at) && b.fits(q, w, at) && c.fits(q, w, at) && d.fits(q, w, at));
                let read = all_reads(args@);
                let holds = exists|picks: Seq<Value>| #[trigger]
                    runs_and_holds(q, node.at, name@, folded, args@, picks);
                let hold = held_by(q, node.at, name@, folded, args@);
                let bounds = b.reads.script->0@;
                assert(chain::answers(q, w, at, bounds, read, said, hold));
                assert(true_when(w, answered.holds, at, exists|picks: Seq<Value>| #[trigger]
                    are_picks(q, read, picks) && hold(picks)));
                assert((exists|picks: Seq<Value>| #[trigger]
                    are_picks(q, read, picks) && hold(picks)) == holds) by {
                    if holds {
                        let picks = choose|picks: Seq<Value>| #[trigger]
                            runs_and_holds(q, node.at, name@, folded, args@, picks);
                        assert(are_picks(q, read, picks) && hold(picks));
                    }
                    if exists|picks: Seq<Value>| #[trigger] are_picks(q, read, picks) && hold(picks) {
                        let picks = choose|picks: Seq<Value>| #[trigger]
                            are_picks(q, read, picks) && hold(picks);
                        assert(runs_and_holds(q, node.at, name@, folded, args@, picks));
                    }
                }
                let of = parts@;
                lemma_some_names(args@);
                assert(one_names(of) <==> some_names(args@)) by {
                    if one_names(of) {
                        let i = choose|i: int| 0 <= i < of.len() && names_a_field(*#[trigger] of[i]);
                        assert(names_a_field(args@[i]));
                    }
                    if some_names(args@) {
                        let i = choose|i: int| 0 <= i < args@.len() && names_a_field(#[trigger] args@[i]);
                        assert(*of[i] == args@[i]);
                    }
                }
                let answer = meaning::conditions::script_call(q, node);
                if !some_names(args@) {
                    assert(!computes) by {
                        if computes {
                            let i = choose|i: int| 0 <= i < args@.len() && !((#[trigger] args@[i]).says is Field) && names_a_field(args@[i]);
                        }
                    }
                    assert(some_lack(q, of) <==> exists|i: int| 0 <= i < args@.len() && !there(#[trigger] constant(q, args@[i]))) by {
                        if some_lack(q, of) {
                            let i = choose|i: int| 0 <= i < of.len() && #[trigger] lacking(q, of, i);
                            assert(!there(constant(q, args@[i])));
                        }
                        if exists|i: int| 0 <= i < args@.len() && !there(#[trigger] constant(q, args@[i])) {
                            let i = choose|i: int| 0 <= i < args@.len() && !there(#[trigger] constant(q, args@[i]));
                            assert(lacking(q, of, i));
                        }
                    }
                    assert(answer == constant_answer(q, of, false, holds));
                } else {
                    assert(settled == answered);
                    assert(views(a.reads.optional@) =~= Seq::<Text>::empty());
                    let optional = b.reads.optional@;
                    assert(views(optional).len() == optional.len());
                    lemma_unmapped_reads(q, read, optional);
                    let exists_values = exists|picks: Seq<Value>| #[trigger]
                        runs_with_values(q, args@, picks);
                    let unmapped = none_mapped(q, read);
                    assert(answer == if unmapped && !exists_values { None } else { Some(holds) });
                    if !computes && unmapped {
                        assert(!exists_values && !holds) by {
                            assert forall|picks: Seq<Value>| !#[trigger] script_runs(q, args@, picks) by {
                                lemma_bare_fields(q, args@, picks, args@.len());
                            }
                            if exists_values {
                                let picks = choose|picks: Seq<Value>| #[trigger]
                                    runs_with_values(q, args@, picks);
                                assert(script_runs(q, args@, picks));
                            }
                            if holds {
                                let picks = choose|picks: Seq<Value>| #[trigger]
                                    runs_and_holds(q, node.at, name@, folded, args@, picks);
                                assert(script_runs(q, args@, picks));
                            }
                        }
                    }
                }
            }
        }
        r
    }

    /// Whether a script computes a value of every argument.
    #[verus_spec(r =>
        requires
            args@.len() >= 1,
        ensures
            final(self).goes_on(*old(self)),
            final(self).asking == old(self).asking,
            final(self).merged == old(self).merged,
            forall|q: Asked, w: World, at: Scope|
                #![trigger old(self).fits(q, w, at)]
                old(self).fits(q, w, at) ==> true_when(
                    w,
                    r,
                    at,
                    exists|picks: Seq<Value>| #[trigger] runs_with_values(q, args@, picks),
                ),
    )]
    fn computed_anyway(&mut self, args: &[Expr]) -> Predicate {
        self.start(true);
        proof_decl! { let ghost a = *self; }
        let values = self.values(args);
        proof_decl! { let ghost b = *self; }
        let mut there_are: Vec<Predicate> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= values@.len(),
                there_are@.len() == i,
                forall|k: int, p: means::Predicate|
                    #![trigger says(there_are@[k].formal(), p)]
                    0 <= k < i && says(there_are@[k].formal(), p) ==> (p matches means::Predicate::Present(x, empty)
                        && says_term(values@[k].term.formal(), x) && empty == means::Choice::Set(false)),
            decreases values@.len() - i,
        ))]
        while i < values.len() {
            there_are.push(Predicate::present(values[i].term.again()));
            i += 1;
        }
        proof_decl! { let ghost each = there_are@; }
        let holds = Predicate::all(there_are);
        proof_decl! { let ghost all = holds; }
        let r = self.answered(holds, false);
        proof! {
            assert forall|q: Asked, w: World, at: Scope| #![trigger old(self).fits(q, w, at)]
                old(self).fits(q, w, at) implies true_when(w, r.holds, at, exists|picks: Seq<Value>| #[trigger]
                    runs_with_values(q, args@, picks)) by {
                assert(a.fits(q, w, at) && b.fits(q, w, at));
                let terms = terms_of(values@);
                let read = all_reads(args@);
                let hold = |picks: Seq<Value>| {
                    &&& !some_argument_stops(q, args@, picks, false, args@.len())
                    &&& forall|k: int| 0 <= k < args@.len() ==> there(#[trigger] all_worked(q, args@, picks)[k])
                };
                assert forall|here: Scope, picks: Seq<Value>|
                    #![trigger each_worth(w, terms, here, all_worked(q, args@, picks))]
                    here.row == at.row && each_worth(w, terms, here, all_worked(q, args@, picks))
                        && !some_argument_stops(q, args@, picks, false, args@.len())
                    implies true_when(w, all, here, hold(picks)) by {
                    let found = all_worked(q, args@, picks);
                    assert forall|p: means::Predicate| #[trigger] says(all.formal(), p) implies tells(w, p, here, hold(picks)) by {
                        let ps = p->All_0;
                        let each_one = Seq::new(found.len(), |k: int| there(found[k]));
                        assert forall|k: int| 0 <= k < ps.len() implies tells(w, #[trigger] ps[k], here, each_one[k]) by {
                            assert(says(each[k].formal(), ps[k]));
                            assert(terms[k] == values@[k].term);
                            assert(worth(w, terms[k], here, found[k]));
                            lemma_present_value(w, ps[k], values@[k].term, here, found[k]);
                        }
                        lemma_all_tells(w, ps, here, each_one);
                        assert((forall|k: int| 0 <= k < each_one.len() ==> each_one[k]) == hold(picks)) by {
                            if forall|k: int| 0 <= k < each_one.len() ==> each_one[k] {
                                assert forall|k: int| 0 <= k < args@.len() implies there(#[trigger] found[k]) by {
                                    assert(each_one[k]);
                                }
                            }
                        }
                    }
                }
                lemma_values_ran(a, b, args@, values@, q, w, at, all, hold);
                assert((exists|picks: Seq<Value>| #[trigger] are_picks(q, read, picks) && hold(picks))
                    == (exists|picks: Seq<Value>| #[trigger] runs_with_values(q, args@, picks))) by {
                    if exists|picks: Seq<Value>| #[trigger] are_picks(q, read, picks) && hold(picks) {
                        let picks = choose|picks: Seq<Value>| #[trigger]
                            are_picks(q, read, picks) && hold(picks);
                        assert(runs_with_values(q, args@, picks));
                    }
                    if exists|picks: Seq<Value>| #[trigger] runs_with_values(q, args@, picks) {
                        let picks = choose|picks: Seq<Value>| #[trigger]
                            runs_with_values(q, args@, picks);
                        assert(are_picks(q, read, picks) && hold(picks));
                    }
                }
            }
        }
        r.holds
    }

    /// Whether what a script asks of the values of a call holds.
    #[verus_spec(r =>
        requires
            is_predicate(name@),
            args@.len() >= 2,
            name@ != "cidrMatch"@ ==> args@.len() == 2,
            texts is Some <==> texts_follow(args@),
            texts matches Some(all) ==> views(all@) == texts_after(args@),
            old(self).reads.script matches Some(before) && before@.len() == 0,
            !old(self).reads.places,
            !old(self).reads.sure,
            old(self).reads.optional@.len() == 0,
        ensures
            final(self).goes_on(*old(self)),
            final(self).asking == old(self).asking,
            final(self).merged == old(self).merged,
            final(self).reads.sure == some_sure(all_reads(args@)),
            views(final(self).reads.optional@) == all_optional(Seq::empty(), all_reads(args@)),
            final(self).reads.script is Some,
            forall|q: Asked, w: World, at: Scope|
                #![trigger old(self).fits(q, w, at)]
                old(self).fits(q, w, at) ==> chain::of_fields(q, at, final(self).reads.script->0@, all_reads(args@))
                    && chain::answers(q, w, at, final(self).reads.script->0@, all_reads(args@), r,
                        held_by(q, old(self).asking, name@, folded, args@)),
    )]
    fn script_holds(
        &mut self,
        name: &str,
        folded: bool,
        args: &[Expr],
        texts: Option<&Vec<String>>,
    ) -> Predicate {
        proof! {
            reveal_strlit("startsWith");
            reveal_strlit("endsWith");
            reveal_strlit("stringContains");
            reveal_strlit("cidrMatch");
            assert("startsWith"@.len() == 10 && "endsWith"@.len() == 8 && "stringContains"@.len() == 14
                && "cidrMatch"@.len() == 9);
            assert(views(old(self).reads.optional@) =~= Seq::<Text>::empty());
        }
        proof_decl! { let ghost a = *self; }
        let values = self.values(args);
        proof_decl! { let ghost (b, given) = (*self, values@); }
        proof! {
            assert forall|q: Asked, w: World, at: Scope| #[trigger] a.fits(q, w, at) implies b.fits(q, w, at) by {}
        }
        // A script finds an empty text in none.
        let contains = name == "stringContains";
        proof! {
            if texts is Some {
                assert(views(texts->0@).len() == texts->0@.len());
                assert(texts_after(args@).len() == args@.len() - 1);
            }
        }
        let none_sought = match texts {
            Some(texts) => texts[0].as_str() == "",
            None => false,
        };
        if contains && none_sought {
            self.s
                .leave_out(args[0].at, "a script finds an empty text in none");
            let r = Predicate::literal(Truth::False);
            proof! {
                assert forall|q: Asked, w: World, at: Scope| #![trigger a.fits(q, w, at)]
                    a.fits(q, w, at) implies chain::of_fields(q, at, self.reads.script->0@, all_reads(args@))
                        && chain::answers(q, w, at, self.reads.script->0@, all_reads(args@), r,
                            held_by(q, a.asking, name@, folded, args@)) by {
                    let hold = held_by(q, a.asking, name@, folded, args@);
                    let all = texts->0@;
                    assert(views(all)[0] == all[0]@);
                    assert(args@.drop_first()[0] == args@[1]);
                    reveal_strlit("");
                    assert(all[0]@ =~= Seq::empty());
                    assert forall|picks: Seq<Value>| !#[trigger] hold(picks) by {
                        let found = all_worked(q, args@, picks);
                        lemma_two_values(q, args@, picks);
                        assert(found[1] == Value::Str(Seq::empty()));
                        lemma_empty_is_empty(q);
                    }
                    assert forall|here: Scope, picks: Seq<Value>|
                        #![trigger each_worth(w, terms_of(given), here, all_worked(q, args@, picks))]
                        here.row == at.row && each_worth(w, terms_of(given), here, all_worked(q, args@, picks))
                        implies true_when(w, r, here, hold(picks)) by {
                        assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, here, hold(picks)) by {
                            lemma_literal_tells(w, Truth::False, here);
                        }
                    }
                    lemma_values_ran(a, b, args@, given, q, w, at, r, hold);
                }
            }
            return r;
        }
        if name == "cidrMatch" {
            let Some(networks) = texts else {
                let mut full = name.to_owned();
                if folded {
                    full.push('~');
                }
                proof! {
                    reveal_strlit("~");
                    assert(full@ =~= boxed_name(name@, folded));
                }
                let r = self.boxed_part(&full);
                proof! {
                    assert forall|q: Asked, w: World, at: Scope| #![trigger a.fits(q, w, at)]
                        a.fits(q, w, at) implies chain::of_fields(q, at, self.reads.script->0@, all_reads(args@))
                            && chain::answers(q, w, at, self.reads.script->0@, all_reads(args@), r,
                                held_by(q, a.asking, name@, folded, args@)) by {
                        let hold = held_by(q, a.asking, name@, folded, args@);
                        assert forall|here: Scope, picks: Seq<Value>|
                            #![trigger each_worth(w, terms_of(given), here, all_worked(q, args@, picks))]
                            here.row == at.row && each_worth(w, terms_of(given), here, all_worked(q, args@, picks))
                                && !some_argument_stops(q, args@, picks, false, args@.len())
                            implies true_when(w, r, here, hold(picks)) by {
                            assert(b.fits(q, w, here));
                        }
                        lemma_values_ran(a, b, args@, given, q, w, at, r, hold);
                    }
                }
                return r;
            };
            let mut asked_for: Vec<String> = Vec::new();
            let mut i = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    i <= networks@.len(),
                    asked_for@.len() == i,
                    forall|k: int| 0 <= k < i ==> (#[trigger] asked_for@[k])@ == networks@[k]@,
                decreases networks@.len() - i,
            ))]
            while i < networks.len() {
                asked_for.push(networks[i].clone());
                i += 1;
            }
            proof_decl! { let ghost words = asked_for@; }
            let r = in_networks(&values[0].term, asked_for, true);
            proof! {
                assert(views(words) =~= views(networks@));
                assert forall|q: Asked, w: World, at: Scope| #![trigger a.fits(q, w, at)]
                    a.fits(q, w, at) implies chain::of_fields(q, at, self.reads.script->0@, all_reads(args@))
                        && chain::answers(q, w, at, self.reads.script->0@, all_reads(args@), r,
                            held_by(q, a.asking, name@, folded, args@)) by {
                    let hold = held_by(q, a.asking, name@, folded, args@);
                    assert forall|here: Scope, picks: Seq<Value>|
                        #![trigger each_worth(w, terms_of(given), here, all_worked(q, args@, picks))]
                        here.row == at.row && each_worth(w, terms_of(given), here, all_worked(q, args@, picks))
                            && !some_argument_stops(q, args@, picks, false, args@.len())
                        implies true_when(w, r, here, hold(picks)) by {
                        let found = all_worked(q, args@, picks);
                        lemma_worked_texts(q, args@, picks);
                        assert(views(networks@) =~= found.skip(1).map_values(|v: Value| as_text(v)->0)) by {
                            assert(views(networks@).len() == args@.len() - 1);
                            assert forall|k: int| 0 <= k < args@.len() - 1 implies #[trigger] views(networks@)[k]
                                == as_text(found[k + 1])->0 by {
                                assert(args@.drop_first()[k] == args@[k + 1]);
                                lemma_as_text(said_text(args@[k + 1]));
                            }
                        }
                        assert(terms_of(given)[0] == values@[0].term);
                        assert(worth(w, values@[0].term, here, found[0]));
                    }
                    lemma_values_ran(a, b, args@, given, q, w, at, r, hold);
                }
            }
            return r;
        }
        let mut of = values[0].term.again();
        let mut what = values[1].term.again();
        proof_decl! { let ghost (source, sought) = (of, what); }
        // With `~` a script writes both in lower case, as Java does.
        if folded {
            of = in_lower_case(of);
            what = in_lower_case(what);
        }
        let op = if name == "startsWith" {
            Op::Prefix(Case::Exact.into())
        } else if name == "endsWith" {
            Op::Suffix(Case::Exact.into())
        } else {
            Op::Contains(Case::Exact.into())
        };
        proof_decl! { let ghost (of_is, what_is, op_is) = (of, what, op); }
        let found = test(of, op, vec![what]);
        proof_decl! { let ghost first = found; }
        // A script finds an empty text in none, also one that it computed.
        proof_decl! { let ghost mut empty: Option<(Predicate, Term)> = None; }
        let r = if contains && texts.is_none() {
            let nothing = Term::text("");
            proof_decl! { let ghost written_empty = nothing; }
            let none = test(values[1].term.again(), Op::Eq(None), vec![nothing]);
            proof! { empty = Some((none, written_empty)); }
            let both = vec![found, negated(none)];
            Predicate::all(both)
        } else {
            found
        };
        proof! {
            assert forall|q: Asked, w: World, at: Scope| #![trigger a.fits(q, w, at)]
                a.fits(q, w, at) implies chain::of_fields(q, at, self.reads.script->0@, all_reads(args@))
                    && chain::answers(q, w, at, self.reads.script->0@, all_reads(args@), r,
                        held_by(q, a.asking, name@, folded, args@)) by {
                let hold = held_by(q, a.asking, name@, folded, args@);
                assert forall|here: Scope, picks: Seq<Value>|
                    #![trigger each_worth(w, terms_of(given), here, all_worked(q, args@, picks))]
                    here.row == at.row && each_worth(w, terms_of(given), here, all_worked(q, args@, picks))
                        && !some_argument_stops(q, args@, picks, false, args@.len())
                    implies true_when(w, r, here, hold(picks)) by {
                    let found_of = all_worked(q, args@, picks);
                    assert(terms_of(given)[0] == source && terms_of(given)[1] == sought);
                    assert(worth(w, source, here, found_of[0]) && worth(w, sought, here, found_of[1]));
                    assert(plainly(source.formal()) && plainly(sought.formal()));
                    let s = compared_in_script(folded, found_of[0]);
                    let t = compared_in_script(folded, found_of[1]);
                    if folded {
                        lemma_lowered_worth(w, source, of_is, here, found_of[0]);
                        lemma_lowered_worth(w, sought, what_is, here, found_of[1]);
                    }
                    assert(worth(w, of_is, here, s) && worth(w, what_is, here, t));
                    let asks = if name@ == "startsWith"@ {
                        means::Op::Prefix
                    } else if name@ == "endsWith"@ {
                        means::Op::Suffix
                    } else {
                        means::Op::Contains
                    };
                    lemma_test_says(q, w, first, of_is, op_is, what_is, here, s, t, asks);
                    if name@ == "stringContains"@ {
                        if texts is None {
                            let (none, nothing) = empty->0;
                            let unsought = Value::Str(Seq::empty());
                            reveal_strlit("");
                            assert(""@ =~= Seq::<char>::empty());
                            let is = test_says(q, means::Op::Eq, found_of[1], unsought);
                            assert(worth(w, nothing, here, unsought)) by {
                                lemma_text_worth(w, nothing, here, ""@);
                            }
                            lemma_test_says(q, w, none, sought, Op::Eq(None), nothing, here, found_of[1], unsought, means::Op::Eq);
                            assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, here, hold(picks)) by {
                                let ps = p->All_0;
                                let both = seq![test_says(q, means::Op::Contains, s, t), !is];
                                assert(says(first.formal(), ps[0]));
                                let inner = *(*ps[1]->Not_0)->Settle_0;
                                assert(says(none.formal(), inner));
                                lemma_not_tells(w, inner, here, is);
                                assert forall|k: int| 0 <= k < ps.len() implies tells(w, #[trigger] ps[k], here, both[k]) by {}
                                lemma_all_tells(w, ps, here, both);
                                assert((forall|k: int| 0 <= k < both.len() ==> both[k]) == (both[0] && both[1]));
                            }
                        } else {
                            assert(args@.drop_first()[0] == args@[1]);
                            assert(views(texts->0@)[0] == texts->0@[0]@);
                            reveal_strlit("");
                            assert(texts->0@[0]@ != ""@);
                            assert(texts->0@[0]@.len() > 0);
                            assert(found_of[1] == Value::Str(said_text(args@[1]))) by {
                                lemma_two_values(q, args@, picks);
                            }
                            lemma_not_empty(q, said_text(args@[1]));
                        }
                    }
                }
                lemma_values_ran(a, b, args@, given, q, w, at, r, hold);
            }
        }
        r
    }
}

/// Each argument by itself, as `of_constants` takes them.
#[verus_spec(r =>
    ensures
        r@.len() == args@.len(),
        forall|i: int| 0 <= i < args@.len() ==> *#[trigger] r@[i] == args@[i],
)]
fn references(args: &[Expr]) -> Vec<&Expr> {
    let mut all: Vec<&Expr> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= args@.len(),
            all@.len() == i,
            forall|k: int| 0 <= k < i ==> *#[trigger] all@[k] == args@[k],
        decreases args@.len() - i,
    ))]
    while i < args.len() {
        all.push(&args[i]);
        i += 1;
    }
    all
}

/// Whether an argument computes something from a field: it is no field itself.
#[verus_spec(r =>
    ensures
        r <==> exists|i: int|
            0 <= i < args@.len() && !((#[trigger] args@[i]).says is Field) && names_a_field(args@[i]),
)]
fn computes_from_a_field(args: &[Expr]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= args@.len(),
            forall|k: int|
                0 <= k < i ==> (#[trigger] args@[k]).says is Field || !names_a_field(args@[k]),
        decreases args@.len() - i,
    ))]
    while i < args.len() {
        if !matches!(args[i].says, Says::Field { .. }) && reads_a_field(&args[i]) {
            return true;
        }
        i += 1;
    }
    false
}

/// A text in lower case as Java writes it, every letter of it.
#[verus_spec(r =>
    ensures
        made_call(r, lower_full(), seq![of]),
        plainly(r.formal()),
)]
fn in_lower_case(of: Term) -> Term {
    proof_decl! { let ghost given = seq![of]; }
    let args = vec![of];
    proof! { assert(args@ =~= given); }
    let call = Term::call("lower", args);
    proof_decl! { let ghost first = call; }
    let r = call.with("case", Case::Full);
    proof! { lemma_lower_made(first, r, given); }
    r
}

verus! {

spec fn lower_full() -> means::Function {
    means::Function::Lower { case: means::Choice::Set(Folding::Full) }
}

proof fn lemma_lower_made(first: Term, r: Term, args: Seq<Term>)
    requires
        first.formal() == call_json("lower"@, each(args)),
        put_in(first.formal(), "case"@, formal::Json::Str("full"@), r.formal()),
    ensures
        made_call(r, lower_full(), args),
        plainly(r.formal()),
{
    reveal_strlit("case");
    reveal_strlit("full");
    reveal_strlit("field");
    reveal_strlit("const");
    reveal_strlit("call");
    reveal_strlit("args");
    reveal_strlit("lists");
    reveal_strlit("row");
    reveal_strlit("lower");
    let v = formal::Json::Str("full"@);
    lemma_calls("lower"@, each(args));
    lemma_option(first.formal(), "lower"@, each(args), "case"@, v, r.formal());
    lemma_plain_with(first.formal(), "lower"@, each(args), "case"@, v, r.formal());
    lemma_word(Folding::Full, v);
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (
    x matches means::Term::Call(g, xs, false) && g == lower_full() && terms_say(each(args), xs)) by {
        let deep = lemma_called(r.formal(), "lower"@, each(args), x);
        reveal(function_form);
        reveal(lower_form);
    }
}

/// The lower case of a value is that of its text.
proof fn lemma_lowered_worth(w: World, of: Term, r: Term, at: Scope, v: Value)
    requires
        made_call(r, lower_full(), seq![of]),
        worth(w, of, at, v),
    ensures
        worth(w, r, at, compared_in_script(true, v)),
{
    let out = compared_in_script(true, v);
    lemma_one_is_settled(v);
    let given = seq![v];
    let args = given.map_values(|v: Value| one(v));
    assert(args =~= seq![one(v)]);
    assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
        opentide_semantics::function::call(w.env, lower_full(), given, false, inner) == Ok::<
            Value,
            Stop,
        >(out) by {
        reveal(opentide_semantics::function::call);
        reveal(opentide_semantics::function::function);
        if some_missing(args) {
            let i = choose|i: int| 0 <= i < args.len() && (#[trigger] args[i]) is Missing;
            assert(i == 0);
        } else if some_list(args, 0) {
            let i = choose|i: int| 0 <= i < args.len() && (#[trigger] args[i]) is List;
            assert(i == 0);
        } else {
            assert(!(args[0] is Missing) && !(args[0] is List));
        }
    }
    lemma_call_worth(w, r, lower_full(), seq![of], at, given, out);
}

/// A test is true of two values exactly where the semantics of a test says so.
proof fn lemma_test_gives(w: World, p: means::Test, at: Scope, v: Value, other: Value)
    requires
        gives(w, p.test, at, v),
        p.values.len() == 1,
        gives(w, p.values[0], at, other),
    ensures
        tells(
            w,
            means::Predicate::Test(p),
            at,
            tested_by(w.env, w.module.tokenizers, p, v, seq![other]) is True,
        ),
{
    reveal(tells);
    reveal(gives);
    let values = seq![other];
    let holds = tested_by(w.env, w.module.tokenizers, p, v, values) is True;
    assert forall|here: Scope| #[trigger] alike(here, at) implies (pred(
        w,
        means::Predicate::Test(p),
        here,
    ) matches Ok(t) && (t is True <==> holds)) by {
        lemma_pred(w, means::Predicate::Test(p), here);
        assert(alike(here.part(0), at));
        assert(alike(here.part(1), at));
        let f = nth_term(w, p.values, here.part(1));
        lemma_each(values.len(), f);
        assert forall|i: int| 0 <= i < values.len() implies (#[trigger] f(i)) is Ok by {
            assert(alike(here.part(1).part(i as nat), at));
            assert(gives(w, p.values[i], at, values[i]));
        }
        if let Ok(of) = opentide_semantics::env::each(values.len(), f) {
            assert forall|i: int| 0 <= i < of.len() implies of[i] == values[i] by {
                assert(f(i) == Ok::<Value, Stop>(of[i]));
                assert(alike(here.part(1).part(i as nat), at));
                assert(gives(w, p.values[i], at, values[i]));
            }
            assert(of =~= values);
        }
    }
}

/// A test made of an operator on two terms says what [`test_says`] does.
proof fn lemma_test_says(
    q: Asked,
    w: World,
    r: Predicate,
    of: Term,
    op: Op,
    value: Term,
    at: Scope,
    a: Value,
    b: Value,
    asks: means::Op,
)
    requires
        w.env == q.env,
        w.module.tokenizers == q.own,
        forall|p: means::Predicate| #[trigger] says(r.formal(), p) ==> tests(p, of, op, seq![value]),
        worth(w, of, at, a),
        worth(w, value, at, b),
        forall|o: means::Op| #[trigger] op_says(op, o) ==> o == asks,
        forall|c: means::Choice<Folding>| #[trigger] case_says(op, c) ==> c == means::Choice::Set(Folding::Exact),
    ensures
        true_when(w, r, at, test_says(q, asks, a, b)),
{
    assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(
        w,
        p,
        at,
        test_says(q, asks, a, b),
    ) by {
        let t = p->Test_0;
        assert(tests(p, of, op, seq![value]));
        assert(says_term(value.formal(), t.values[0])) by {
            assert(seq![value][0] == value);
        }
        assert(gives(w, t.test, at, a));
        assert(gives(w, t.values[0], at, b));
        lemma_test_gives(w, t, at, a, b);
        assert(op_says(op, t.op));
        assert(case_says(op, t.case));
        lemma_test_holds(w, t, a, seq![b]);
        let same = plain(asks, Folding::Exact);
        let all = listed(one(a));
        let against = compared_with(seq![b], Elements::Any);
        assert forall|i: int, j: int|
            0 <= i < all.len() && 0 <= j < against.len() implies #[trigger] meets(w, t, all[i], against[j])
            == (compare(q.env, q.own, same, all[i], against[j]) is True) by {
            assert(compare(q.env, q.own, t, all[i], against[j]) == compare(q.env, q.own, same, all[i], against[j]));
        }
        if test_says(q, asks, a, b) {
            let (i, j) = choose|i: int, j: int|
                0 <= i < all.len() && 0 <= j < against.len() && #[trigger] compare(q.env, q.own, same, all[i], against[j]) is True;
            assert(meets(w, t, all[i], against[j]));
        }
        if exists|i: int, j: int| 0 <= i < all.len() && 0 <= j < against.len() && #[trigger] meets(w, t, all[i], against[j]) {
            let (i, j) = choose|i: int, j: int|
                0 <= i < all.len() && 0 <= j < against.len() && #[trigger] meets(w, t, all[i], against[j]);
            assert(compare(q.env, q.own, same, all[i], against[j]) is True);
        }
    }
}

/// `present` of what a term gives tells whether that is a value.
proof fn lemma_present_value(w: World, p: means::Predicate, of: Term, at: Scope, v: Value)
    requires
        p matches means::Predicate::Present(x, empty) && says_term(of.formal(), x) && empty
            == means::Choice::Set(false),
        worth(w, of, at, v),
    ensures
        tells(w, p, at, there(v)),
{
    lemma_present_tells(w, p->Present_0, at, v);
}

/// An empty text is the empty text.
proof fn lemma_empty_is_empty(q: Asked)
    ensures
        test_says(q, means::Op::Eq, Value::Str(Seq::empty()), Value::Str(Seq::empty())),
{
    let v = Value::Str(Seq::<char>::empty());
    lemma_compared(seq![v]);
    let p = plain(means::Op::Eq, Folding::Exact);
    assert(listed(one(v)) =~= seq![v]);
    assert(compare(q.env, q.own, p, listed(one(v))[0], seq![v][0]) is True);
}

/// A text with a letter in it is not the empty one.
proof fn lemma_not_empty(q: Asked, text: Text)
    requires
        text.len() > 0,
    ensures
        !test_says(q, means::Op::Eq, Value::Str(text), Value::Str(Seq::empty())),
{
    let v = Value::Str(text);
    let empty = Value::Str(Seq::<char>::empty());
    lemma_compared(seq![empty]);
    let p = plain(means::Op::Eq, Folding::Exact);
    assert(listed(one(v)) =~= seq![v]);
    assert(compare(q.env, q.own, p, v, empty) is False);
}

/// The text an argument writes.
spec fn said_text(of: Expr) -> Text {
    match of.says {
        Says::Text(text) => text@,
        _ => Seq::empty(),
    }
}

/// The texts written after the first argument are their own values.
proof fn lemma_worked_texts(q: Asked, args: Seq<Expr>, picks: Seq<Value>)
    requires
        texts_follow(args),
    ensures
        all_worked(q, args, picks).len() == args.len(),
        forall|i: int|
            1 <= i < args.len() ==> #[trigger] all_worked(q, args, picks)[i] == Value::Str(
                said_text(args[i]),
            ),
    decreases args.len(),
{
    if args.len() > 0 {
        let less = args.drop_last();
        let n = all_reads(less).len() as int;
        assert forall|i: int| 1 <= i < less.len() implies (#[trigger] less[i]).says is Text by {
            assert(less[i] == args[i]);
        }
        lemma_worked_texts(q, less, picks.take(n));
        lemma_all_worked_step(q, args, picks);
        let all = all_worked(q, args, picks);
        assert forall|i: int| 1 <= i < args.len() implies #[trigger] all[i] == Value::Str(said_text(args[i])) by {
            if i < less.len() {
                assert(less[i] == args[i]);
                assert(all[i] == all_worked(q, less, picks.take(n))[i]);
            } else {
                let last = args.last();
                assert(last == args[i] && last.says is Text);
                assert(literal_in(last) == Some(Written::Text(said_text(last))));
                assert(worked(q, last, picks.skip(n)) == itself(literal_in(last)->0));
            }
        }
    }
}

proof fn lemma_as_text(text: Text)
    ensures
        opentide_semantics::json::as_text(Value::Str(text)) == Some(text),
{
}

/// What a script asks of the values of a call, for picks it runs for.
spec fn held_by(
    q: Asked,
    at: ByteSpan,
    name: Text,
    folded: bool,
    args: Seq<Expr>,
) -> spec_fn(Seq<Value>) -> bool {
    |picks: Seq<Value>|
        {
            &&& !some_argument_stops(q, args, picks, false, args.len())
            &&& script_says(q, at, name, folded, args, all_worked(q, args, picks))
        }
}

/// The fields that are optional are those read with `?`.
proof fn lemma_optional_has(read: Seq<(Text, bool)>, name: Text)
    ensures
        all_optional(Seq::empty(), read).contains(name) <==> exists|i: int|
            0 <= i < read.len() && (#[trigger] read[i]).0 == name && read[i].1,
    decreases read.len(),
{
    if read.len() > 0 {
        let less = read.drop_last();
        lemma_optional_has(less, name);
        let before = all_optional(Seq::empty(), less);
        let after = all_optional(Seq::empty(), read);
        let last = read.last();
        assert(after == with_field(before, last.0, last.1));
        if after != before {
            assert(after == before.push(last.0));
            assert(after[before.len() as int] == last.0);
            assert forall|x: Text| before.contains(x) implies #[trigger] after.contains(x) by {
                let k = choose|k: int| 0 <= k < before.len() && before[k] == x;
                assert(after[k] == x);
            }
        }
        if after.contains(name) {
            if before.contains(name) {
                let i = choose|i: int| 0 <= i < less.len() && (#[trigger] less[i]).0 == name && less[i].1;
                assert(read[i] == less[i]);
            } else {
                assert(read[read.len() - 1].0 == name && read[read.len() - 1].1);
            }
        }
        if exists|i: int| 0 <= i < read.len() && (#[trigger] read[i]).0 == name && read[i].1 {
            let i = choose|i: int| 0 <= i < read.len() && (#[trigger] read[i]).0 == name && read[i].1;
            if i < less.len() {
                assert(less[i] == read[i]);
            }
        }
    }
}

/// Every field read is optional and unmapped exactly where the optional ones are
/// all there is and no index has one.
proof fn lemma_unmapped_reads(q: Asked, read: Seq<(Text, bool)>, optional: Seq<String>)
    requires
        views(optional) == all_optional(Seq::empty(), read),
        views(optional).len() == optional.len(),
    ensures
        none_mapped(q, read) <==> !some_sure(read) && optional.len() > 0 && !any_mapped(q, optional),
{
    let all = all_optional(Seq::empty(), read);
    if none_mapped(q, read) {
        assert(!some_sure(read));
        lemma_optional_has(read, read[0].0);
        assert(all.contains(read[0].0));
        if any_mapped(q, optional) {
            let k = choose|k: int| 0 <= k < optional.len() && is_mapped(q, #[trigger] optional[k]@);
            assert(views(optional)[k] == optional[k]@);
            assert(all.contains(all[k]));
            lemma_optional_has(read, all[k]);
        }
    }
    if !some_sure(read) && optional.len() > 0 && !any_mapped(q, optional) {
        if read.len() == 0 {
            assert(all =~= Seq::<Text>::empty());
        }
        assert forall|i: int| 0 <= i < read.len() implies (#[trigger] read[i]).1 && !is_mapped(q, read[i].0) by {
            assert(read[i].1);
            lemma_optional_has(read, read[i].0);
            assert(all.contains(read[i].0));
            let k = choose|k: int| 0 <= k < all.len() && all[k] == read[i].0;
            assert(views(optional)[k] == optional[k]@);
        }
    }
}

/// A script does not run where the only fields it reads are arguments themselves
/// and none has a value.
proof fn lemma_bare_fields(q: Asked, args: Seq<Expr>, picks: Seq<Value>, from: nat)
    requires
        from >= args.len(),
        forall|i: int|
            0 <= i < args.len() ==> (#[trigger] args[i]).says is Field || !names_a_field(args[i]),
        all_reads(args).len() > 0,
        forall|j: int|
            0 <= j < all_reads(args).len() ==> !there(value_of(q, (#[trigger] all_reads(args)[j]).0)),
    ensures
        some_argument_stops(q, args, picks, false, from),
    decreases args.len(),
{
    let less = args.drop_last();
    let last = args.last();
    let n = all_reads(less).len() as int;
    assert(all_reads(args) == all_reads(less) + reads(last));
    if let Says::Field { name, optional } = last.says {
        assert(reads(last) == seq![(name@, optional)]);
        assert(all_reads(args)[n] == (name@, optional));
        assert(literal_in(last) is None);
        assert(stops(q, last, picks.skip(n), false));
    } else {
        assert(last == args[args.len() - 1]);
        lemma_no_reads(last);
        assert(all_reads(args) =~= all_reads(less));
        assert forall|i: int| 0 <= i < less.len() implies (#[trigger] less[i]).says is Field || !names_a_field(less[i]) by {
            assert(less[i] == args[i]);
        }
        lemma_bare_fields(q, less, picks.take(n), from);
    }
}

} // verus!
