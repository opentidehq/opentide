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
    lemma_plain_with, lemma_read_plainly, lemma_two_values, lemma_values_ran, some_sure, terms_of,
    values_read, views, went_on, with_field,
};
#[cfg(verus_keep_ghost)]
use super::shape::{any_mapped, lemma_names, lemma_some_names};
use super::{Cond, Lower, reads_a_field};
#[cfg(verus_keep_ghost)]
use crate::eql::meaning::conditions::{
    anywhere, bare, call, constant, is_predicate, later_named, mapped_in, none_mapped,
    odd_network as odd_in, runs_and_holds, runs_with_values, script_call as in_script, script_runs,
    script_says, text_of_call, texts_after, texts_follow,
};
#[cfg(verus_keep_ghost)]
use crate::eql::meaning::values::{
    all_reads, all_worked, are_picks, boxed_name, compared_in_script, index_holds as index_says,
    is_field as field_in, literal_in, names_a_field, reads, script_holds, some_argument_stops,
    some_names, stops, test_says, type_in, wildcard_shape, worked,
};
#[cfg(verus_keep_ghost)]
use crate::eql::meaning::{self, Asked, asked, is_mapped, read_as, value_of};

#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Choice, Op, Predicate, Term};

#[cfg(verus_keep_ghost)]
use crate::called::{lemma_call_worth, lemma_called, lemma_calls, lemma_option, made_call};
#[cfg(verus_keep_ghost)]
use crate::glob::{Part, is_like, parts};
use crate::index::Val;
use crate::index::{any_of, in_networks, negated, test};
#[cfg(verus_keep_ghost)]
use crate::indexed::in_one_of;
#[cfg(verus_keep_ghost)]
use crate::indexed::{Written, beside, is_address, is_literal, is_one, itself, own_address};
#[cfg(verus_keep_ghost)]
use crate::made::{
    Reads as _, call_json, case_says, each, op_says, plainly, put_in, says, says_function,
    says_term, terms_say,
};
#[cfg(verus_keep_ghost)]
use crate::told::{lemma_one_of_tells, one_of};

#[cfg(verus_keep_ghost)]
use crate::told::{
    self, alike, gives, lemma_all_tells, lemma_compared, lemma_each, lemma_literal_tells,
    lemma_not_tells, lemma_present_tells, lemma_test_holds, lemma_tests_tell, lemma_text_worth,
    meets, one_meets, plain, tells, tests, there, true_when, worth,
};
use crate::words::{Case, Truth};
#[cfg(verus_keep_ghost)]
use opentide_core::ByteSpan;
use opentide_eql::reading::{Expr, Says};
#[cfg(verus_keep_ghost)]
use opentide_eql::reading::{lemma_parts_smaller, parts_of};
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
        requires
            is_predicate(name@),
            args@.len() >= 2,
            name@ != "cidrMatch"@ ==> args@.len() == 2,
            texts is Some <==> texts_follow(args@),
            texts matches Some(all) ==> views(all@) == texts_after(args@),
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
        proof_decl! { let ghost mut more: Option<Predicate> = None; }
        let r = match of.has {
            Some(has) if computes => {
                let there = self.computed_anyway(args);
                proof! { more = Some(there); }
                Cond {
                    holds: of.holds,
                    has: Some(either(has, there)),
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
                lemma_held(q, node.at, name@, folded, args@);
                assert(views(a.reads.optional@) =~= Seq::<Text>::empty());
                assert(views(b.reads.optional@).len() == b.reads.optional@.len());
                if settled.has is Some && computes {
                    assert(one_names(parts@)) by {
                        let i = choose|i: int| 0 <= i < args@.len() && !((#[trigger] args@[i]).says is Field) && names_a_field(args@[i]);
                        assert(*parts@[i] == args@[i]);
                    }
                    assert(r.has is Some);
                    lemma_either(w, r.has->0, settled.has->0, more->0, at,
                        any_mapped(q, b.reads.optional@),
                        exists|picks: Seq<Value>| #[trigger] runs_with_values(q, args@, picks));
                }
                lemma_script_call(q, node, name@, folded, args@, parts@, w, at, b.reads.optional@,
                    answered, settled, r, computes);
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
            if texts is Some {
                assert(views(texts->0@).len() == texts->0@.len());
                assert(texts_after(args@).len() == args@.len() - 1);
            }
        }
        proof_decl! { let ghost a = *self; }
        let values = self.values(args);
        proof_decl! { let ghost (b, given) = (*self, values@); }
        proof! {
            assert forall|q: Asked, w: World, at: Scope| #[trigger] a.fits(q, w, at) implies b.fits(q, w, at) by {}
            lemma_read_plainly(a, b, args@, given);
        }
        let network = name == "cidrMatch";
        let contains = name == "stringContains";
        let none_sought = match texts {
            Some(texts) => texts[0].as_str() == "",
            None => false,
        };
        // A script finds an empty text in none.
        let r = if contains && none_sought {
            self.s
                .leave_out(args[0].at, "a script finds an empty text in none");
            Predicate::literal(Truth::False)
        } else if network {
            match texts {
                Some(networks) => among_networks(&values, networks),
                None => {
                    let mut full = name.to_owned();
                    if folded {
                        full.push('~');
                    }
                    proof! {
                        reveal_strlit("~");
                        assert(full@ =~= boxed_name(name@, folded));
                    }
                    self.boxed_part(&full)
                }
            }
        } else {
            let computed = contains && texts.is_none();
            compared_texts(name, folded, &values[0].term, &values[1].term, computed)
        };
        proof! {
            assert forall|q: Asked, w: World, at: Scope| #![trigger a.fits(q, w, at)]
                a.fits(q, w, at) implies chain::of_fields(q, at, self.reads.script->0@, all_reads(args@))
                    && chain::answers(q, w, at, self.reads.script->0@, all_reads(args@), r,
                        held_by(q, a.asking, name@, folded, args@)) by {
                reveal_strlit("");
                assert(""@ =~= Seq::<char>::empty());
                if texts is Some {
                    let all = texts->0@;
                    assert(args@.drop_first()[0] == args@[1]);
                    assert(views(all)[0] == all[0]@ && args@[1].says is Text);
                }
                if name@ == "stringContains"@ && texts is Some && texts->0@[0]@ == Seq::<char>::empty() {
                    lemma_says_nothing(q, w, at.row, r, a.asking, name@, folded, args@, given);
                } else if name@ == "cidrMatch"@ && texts is Some {
                    lemma_says_networks(q, w, at.row, r, a.asking, name@, folded, args@, given, texts->0@);
                } else if name@ == "cidrMatch"@ {
                    assert forall|here: Scope| here.row == at.row implies #[trigger] true_when(w, r, here,
                        asked(q, boxed_name(name@, folded), a.asking)) by {
                        assert(b.fits(q, w, here));
                    }
                    lemma_says_box(q, w, at.row, r, a.asking, name@, folded, args@, given);
                } else {
                    if name@ == "stringContains"@ && texts is Some {
                        let first = texts->0@[0]@;
                        assert(first.len() == 0 ==> first =~= Seq::<char>::empty());
                    }
                    lemma_says_texts(q, w, at.row, r, a.asking, name@, folded, args@, given,
                        name@ == "stringContains"@ && texts is None);
                }
                lemma_asked(a, b, q, w, at, r, name@, folded, args@, given);
            }
        }
        r
    }
}

/// One of two.
#[verus_spec(r =>
    ensures
        forall|p: means::Predicate| #[trigger] says(r.formal(), p) ==> one_of(p, seq![a, b]),
)]
fn either(a: Predicate, b: Predicate) -> Predicate {
    proof_decl! { let ghost given = seq![a, b]; }
    let both = vec![a, b];
    proof! { assert(both@ =~= given); }
    any_of(both)
}

/// Whether the address a script computed is in one of the networks written.
#[verus_spec(r =>
    requires
        values@.len() >= 1,
    ensures
        forall|w: World, at: Scope, v: Value| #[trigger]
            worth(w, values@[0].term, at, v) ==> true_when(
                w,
                r,
                at,
                in_one_of(w.env, w.module.tokenizers, v, views(networks@), true),
            ),
)]
#[expect(clippy::ptr_arg, reason = "the proof names the vector")]
fn among_networks(values: &[Val], networks: &Vec<String>) -> Predicate {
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
    proof! { assert(views(asked_for@) =~= views(networks@)); }
    in_networks(&values[0].term, asked_for, true)
}

/// What a script asks of a text and what it looks for in it. `computed` says
/// that `stringContains` looks for what it computed, which may be empty.
#[verus_spec(r =>
    requires
        plainly(source.formal()),
        plainly(sought.formal()),
    ensures
        forall|q: Asked, w: World, at: Scope, s: Value, t: Value|
            #![trigger worth(w, *source, at, s), worth(w, *sought, at, t), q.env]
            w.env == q.env && w.module.tokenizers == q.own && worth(w, *source, at, s) && worth(
                w,
                *sought,
                at,
                t,
            ) ==> true_when(w, r, at, texts_hold(q, name@, folded, computed, s, t)),
)]
fn compared_texts(
    name: &str,
    folded: bool,
    source: &Term,
    sought: &Term,
    computed: bool,
) -> Predicate {
    let mut of = source.again();
    let mut what = sought.again();
    proof_decl! { let ghost (of_was, what_was) = (of, what); }
    // With `~` a script writes both in lower case, as Java does.
    if folded {
        of = in_lower_case(of);
        what = in_lower_case(what);
    }
    let op = if name == "startsWith" {
        Op::Prefix(Choice::of(Case::Exact))
    } else if name == "endsWith" {
        Op::Suffix(Choice::of(Case::Exact))
    } else {
        Op::Contains(Choice::of(Case::Exact))
    };
    proof_decl! { let ghost (of_is, what_is, op_is) = (of, what, op); }
    let found = test(of, op, vec![what]);
    // A script finds an empty text in none, also one that it computed.
    let nothing = Term::text("");
    proof_decl! { let ghost written_empty = nothing; }
    let none = test(sought.again(), Op::Eq(None), vec![nothing]);
    proof_decl! { let ghost (first, empty) = (found, none); }
    let r = if computed {
        Predicate::all(vec![found, negated(none)])
    } else {
        found
    };
    proof! {
        reveal_strlit("startsWith");
        reveal_strlit("endsWith");
        reveal_strlit("stringContains");
        assert("startsWith"@.len() == 10 && "endsWith"@.len() == 8 && "stringContains"@.len() == 14);
        assert forall|q: Asked, w: World, at: Scope, s: Value, t: Value|
            #![trigger worth(w, *source, at, s), worth(w, *sought, at, t), q.env]
            w.env == q.env && w.module.tokenizers == q.own && worth(w, *source, at, s) && worth(w, *sought, at, t)
            implies true_when(w, r, at, texts_hold(q, name@, folded, computed, s, t)) by {
            let a = compared_in_script(folded, s);
            let b = compared_in_script(folded, t);
            assert(worth(w, of_was, at, s) && worth(w, what_was, at, t));
            if folded {
                lemma_lowered_worth(w, of_was, of_is, at, s);
                lemma_lowered_worth(w, what_was, what_is, at, t);
            }
            assert(worth(w, of_is, at, a) && worth(w, what_is, at, b));
            let asks = if name@ == "startsWith"@ {
                means::Op::Prefix
            } else if name@ == "endsWith"@ {
                means::Op::Suffix
            } else {
                means::Op::Contains
            };
            Case::Exact.lemma_reads();
            lemma_test_says(q, w, first, of_is, op_is, what_is, at, a, b, asks);
            if computed {
                let unsought = Value::Str(Seq::empty());
                reveal_strlit("");
                assert(""@ =~= Seq::<char>::empty());
                let is = test_says(q, means::Op::Eq, t, unsought);
                assert(worth(w, written_empty, at, unsought)) by {
                    lemma_text_worth(w, written_empty, at, ""@);
                }
                lemma_test_says(q, w, empty, *sought, Op::Eq(None), written_empty, at, t, unsought, means::Op::Eq);
                lemma_both(w, r, first, empty, at, test_says(q, asks, a, b), is);
            }
        }
    }
    r
}

verus! {

/// Whether a predicate says what a script asks, wherever its names stand for
/// the values of the arguments.
spec fn says_held(
    q: Asked,
    w: World,
    row: Seq<(Text, Value)>,
    r: Predicate,
    asked_at: ByteSpan,
    name: Text,
    folded: bool,
    args: Seq<Expr>,
    given: Seq<Val>,
) -> bool {
    forall|here: Scope, picks: Seq<Value>|
        #![trigger each_worth(w, terms_of(given), here, all_worked(q, args, picks))]
        here.row == row && each_worth(w, terms_of(given), here, all_worked(q, args, picks))
            && !some_argument_stops(q, args, picks, false, args.len()) ==> true_when(
            w,
            r,
            here,
            held_by(q, asked_at, name, folded, args)(picks),
        )
}

/// What says it so answers over the names of the script.
proof fn lemma_asked(
    old: Lower,
    new: Lower,
    q: Asked,
    w: World,
    at: Scope,
    r: Predicate,
    name: Text,
    folded: bool,
    args: Seq<Expr>,
    given: Seq<Val>,
)
    requires
        values_read(old, new, args, given),
        old.reads.script matches Some(before) && before@.len() == 0,
        !old.reads.places,
        old.fits(q, w, at),
        says_held(q, w, at.row, r, old.asking, name, folded, args, given),
    ensures
        new.reads.script matches Some(after) && chain::of_fields(q, at, after@, all_reads(args))
            && chain::answers(
            q,
            w,
            at,
            after@,
            all_reads(args),
            r,
            held_by(q, old.asking, name, folded, args),
        ),
{
    let hold = held_by(q, old.asking, name, folded, args);
    lemma_values_ran(old, new, args, given, q, w, at, r, hold);
}

/// Nothing, where the empty text written is what is looked for.
proof fn lemma_says_nothing(
    q: Asked,
    w: World,
    row: Seq<(Text, Value)>,
    r: Predicate,
    asked_at: ByteSpan,
    name: Text,
    folded: bool,
    args: Seq<Expr>,
    given: Seq<Val>,
)
    requires
        name == "stringContains"@,
        args.len() == 2,
        args[1].says matches Says::Text(t) && t@ == Seq::<char>::empty(),
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> p == means::Predicate::Lit(Truth::False),
    ensures
        says_held(q, w, row, r, asked_at, name, folded, args, given),
{
    lemma_nothing_sought(q, asked_at, name, folded, args);
    let hold = held_by(q, asked_at, name, folded, args);
    assert forall|here: Scope, picks: Seq<Value>|
        #![trigger each_worth(w, terms_of(given), here, all_worked(q, args, picks))]
        here.row == row implies true_when(w, r, here, hold(picks)) by {
        assert(!hold(picks));
        assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(
            w,
            p,
            here,
            hold(picks),
        ) by {
            lemma_literal_tells(w, Truth::False, here);
        }
    }
}

/// Whether the address is in a network, beside networks written as texts.
proof fn lemma_says_networks(
    q: Asked,
    w: World,
    row: Seq<(Text, Value)>,
    r: Predicate,
    asked_at: ByteSpan,
    name: Text,
    folded: bool,
    args: Seq<Expr>,
    given: Seq<Val>,
    networks: Seq<String>,
)
    requires
        name == "cidrMatch"@,
        args.len() >= 2,
        given.len() == args.len(),
        texts_follow(args),
        views(networks) == texts_after(args),
        w.env == q.env,
        w.module.tokenizers == q.own,
        forall|at: Scope, v: Value| #[trigger]
            worth(w, given[0].term, at, v) ==> true_when(
                w,
                r,
                at,
                in_one_of(w.env, w.module.tokenizers, v, views(networks), true),
            ),
    ensures
        says_held(q, w, row, r, asked_at, name, folded, args, given),
{
    let hold = held_by(q, asked_at, name, folded, args);
    assert forall|here: Scope, picks: Seq<Value>|
        #![trigger each_worth(w, terms_of(given), here, all_worked(q, args, picks))]
        here.row == row && each_worth(w, terms_of(given), here, all_worked(q, args, picks))
            && !some_argument_stops(q, args, picks, false, args.len()) implies true_when(
        w,
        r,
        here,
        hold(picks),
    ) by {
        let found = all_worked(q, args, picks);
        lemma_in_networks(q, asked_at, name, folded, args, networks, picks);
        assert(terms_of(given)[0] == given[0].term);
        assert(worth(w, given[0].term, here, found[0]));
    }
}

/// Networks that are not written as texts are a box.
proof fn lemma_says_box(
    q: Asked,
    w: World,
    row: Seq<(Text, Value)>,
    r: Predicate,
    asked_at: ByteSpan,
    name: Text,
    folded: bool,
    args: Seq<Expr>,
    given: Seq<Val>,
)
    requires
        name == "cidrMatch"@,
        !texts_follow(args),
        forall|here: Scope|
            here.row == row ==> #[trigger] true_when(
                w,
                r,
                here,
                asked(q, boxed_name(name, folded), asked_at),
            ),
    ensures
        says_held(q, w, row, r, asked_at, name, folded, args, given),
{
    let hold = held_by(q, asked_at, name, folded, args);
    assert forall|here: Scope, picks: Seq<Value>|
        #![trigger each_worth(w, terms_of(given), here, all_worked(q, args, picks))]
        here.row == row && !some_argument_stops(
            q,
            args,
            picks,
            false,
            args.len(),
        ) implies true_when(w, r, here, hold(picks)) by {
        assert(text_of_call(name, folded) == boxed_name(name, folded));
        assert(hold(picks) == asked(q, boxed_name(name, folded), asked_at));
    }
}

/// The test of a text and what is looked for in it.
proof fn lemma_says_texts(
    q: Asked,
    w: World,
    row: Seq<(Text, Value)>,
    r: Predicate,
    asked_at: ByteSpan,
    name: Text,
    folded: bool,
    args: Seq<Expr>,
    given: Seq<Val>,
    computed: bool,
)
    requires
        name == "startsWith"@ || name == "endsWith"@ || name == "stringContains"@,
        args.len() == 2,
        given.len() == 2,
        w.env == q.env,
        w.module.tokenizers == q.own,
        computed ==> name == "stringContains"@,
        name == "stringContains"@ && !computed ==> (args[1].says matches Says::Text(t) && t@.len()
            > 0),
        forall|at: Scope, s: Value, t: Value|
            #![trigger worth(w, given[0].term, at, s), worth(w, given[1].term, at, t)]
            worth(w, given[0].term, at, s) && worth(w, given[1].term, at, t) ==> true_when(
                w,
                r,
                at,
                texts_hold(q, name, folded, computed, s, t),
            ),
    ensures
        says_held(q, w, row, r, asked_at, name, folded, args, given),
{
    reveal_strlit("startsWith");
    reveal_strlit("endsWith");
    reveal_strlit("stringContains");
    reveal_strlit("cidrMatch");
    assert("startsWith"@.len() == 10 && "endsWith"@.len() == 8 && "stringContains"@.len() == 14
        && "cidrMatch"@.len() == 9);
    let hold = held_by(q, asked_at, name, folded, args);
    assert forall|here: Scope, picks: Seq<Value>|
        #![trigger each_worth(w, terms_of(given), here, all_worked(q, args, picks))]
        here.row == row && each_worth(w, terms_of(given), here, all_worked(q, args, picks))
            && !some_argument_stops(q, args, picks, false, args.len()) implies true_when(
        w,
        r,
        here,
        hold(picks),
    ) by {
        let found = all_worked(q, args, picks);
        assert(terms_of(given)[0] == given[0].term && terms_of(given)[1] == given[1].term);
        assert(worth(w, given[0].term, here, found[0]) && worth(w, given[1].term, here, found[1]));
        lemma_two_values(q, args, picks);
        assert(found.len() == 2);
        if name == "stringContains"@ && !computed {
            assert(found[1] == Value::Str(said_text(args[1])));
            lemma_not_empty(q, said_text(args[1]));
        }
        assert(hold(picks) == script_holds(q, name, folded, found));
    }
}

/// What [`compared_texts`] says.
spec fn texts_hold(q: Asked, name: Text, folded: bool, computed: bool, s: Value, t: Value) -> bool {
    let a = compared_in_script(folded, s);
    let b = compared_in_script(folded, t);
    let asks = if name == "startsWith"@ {
        means::Op::Prefix
    } else if name == "endsWith"@ {
        means::Op::Suffix
    } else {
        means::Op::Contains
    };
    test_says(q, asks, a, b) && (computed ==> !test_says(
        q,
        means::Op::Eq,
        t,
        Value::Str(Seq::empty()),
    ))
}

/// Both, where the second is said not to hold.
proof fn lemma_both(
    w: World,
    r: Predicate,
    first: Predicate,
    none: Predicate,
    at: Scope,
    a: bool,
    b: bool,
)
    requires
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> (p matches means::Predicate::All(ps) && ps.len() == 2 && says(
                first.formal(),
                ps[0],
            ) && (ps[1] matches means::Predicate::Not(s) && *s matches means::Predicate::Settle(x)
                && says(none.formal(), *x))),
        true_when(w, first, at, a),
        true_when(w, none, at, b),
    ensures
        true_when(w, r, at, a && !b),
{
    assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(
        w,
        p,
        at,
        a && !b,
    ) by {
        let ps = p->All_0;
        let inner = *(*ps[1]->Not_0)->Settle_0;
        lemma_not_tells(w, inner, at, b);
        let both = seq![a, !b];
        assert forall|k: int| 0 <= k < ps.len() implies tells(
            w,
            #[trigger] ps[k],
            at,
            both[k],
        ) by {}
        lemma_all_tells(w, ps, at, both);
        assert((forall|k: int| 0 <= k < both.len() ==> both[k]) == (both[0] && both[1]));
    }
}

/// One of two predicates holds where one of what they say does.
proof fn lemma_either(
    w: World,
    r: Predicate,
    a: Predicate,
    b: Predicate,
    at: Scope,
    x: bool,
    y: bool,
)
    requires
        forall|p: means::Predicate| #[trigger] says(r.formal(), p) ==> one_of(p, seq![a, b]),
        true_when(w, a, at, x),
        true_when(w, b, at, y),
    ensures
        true_when(w, r, at, x || y),
{
    assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(
        w,
        p,
        at,
        x || y,
    ) by {
        let hold = seq![x, y];
        lemma_one_of_tells(w, p, seq![a, b], at, hold);
        assert((exists|i: int| 0 <= i < hold.len() && hold[i]) == (x || y)) by {
            if x {
                assert(hold[0]);
            }
            if y {
                assert(hold[1]);
            }
        }
    }
}

/// A script's picks that hold are those of [`runs_and_holds`].
proof fn lemma_held(q: Asked, at: ByteSpan, name: Text, folded: bool, args: Seq<Expr>)
    ensures
        (exists|picks: Seq<Value>| #[trigger]
            are_picks(q, all_reads(args), picks) && held_by(q, at, name, folded, args)(picks)) == (
        exists|picks: Seq<Value>| #[trigger] runs_and_holds(q, at, name, folded, args, picks)),
{
    let read = all_reads(args);
    let hold = held_by(q, at, name, folded, args);
    if exists|picks: Seq<Value>| #[trigger] runs_and_holds(q, at, name, folded, args, picks) {
        let picks = choose|picks: Seq<Value>| #[trigger]
            runs_and_holds(q, at, name, folded, args, picks);
        assert(are_picks(q, read, picks) && hold(picks));
    }
    if exists|picks: Seq<Value>| #[trigger] are_picks(q, read, picks) && hold(picks) {
        let picks = choose|picks: Seq<Value>| #[trigger] are_picks(q, read, picks) && hold(picks);
        assert(runs_and_holds(q, at, name, folded, args, picks));
    }
}

/// What a script answers of a call, from what it computed and what is known of
/// the fields.
proof fn lemma_script_call(
    q: Asked,
    node: Expr,
    name: Text,
    folded: bool,
    args: Seq<Expr>,
    of: Seq<&Expr>,
    w: World,
    at: Scope,
    optional: Seq<String>,
    answered: Cond,
    settled: Cond,
    r: Cond,
    computes: bool,
)
    requires
        node.says matches Says::Call { name: n, folded: f, args: x } && n@ == name && f == folded
            && x@ == args,
        of.len() == args.len(),
        forall|i: int| 0 <= i < args.len() ==> *#[trigger] of[i] == args[i],
        computes <==> exists|i: int|
            0 <= i < args.len() && !((#[trigger] args[i]).says is Field) && names_a_field(args[i]),
        views(optional) == all_optional(Seq::empty(), all_reads(args)),
        views(optional).len() == optional.len(),
        true_when(
            w,
            answered.holds,
            at,
            exists|picks: Seq<Value>| #[trigger]
                runs_and_holds(q, node.at, name, folded, args, picks),
        ),
        answered.safe,
        answered.has is Some <==> !some_sure(all_reads(args)) && optional.len() > 0,
        answered.has matches Some(has) ==> true_when(w, has, at, any_mapped(q, optional)),
        one_names(of) ==> settled == answered,
        !one_names(of) ==> answers(
            w,
            settled,
            at,
            constant_answer(
                q,
                of,
                false,
                exists|picks: Seq<Value>| #[trigger]
                    runs_and_holds(q, node.at, name, folded, args, picks),
            ),
        ),
        settled.has is Some && computes ==> {
            &&& r.holds == settled.holds
            &&& !r.safe
            &&& r.has matches Some(has) && true_when(
                w,
                has,
                at,
                any_mapped(q, optional) || exists|picks: Seq<Value>| #[trigger]
                    runs_with_values(q, args, picks),
            )
        },
        !(settled.has is Some && computes) ==> r == settled,
    ensures
        answers(w, r, at, meaning::conditions::script_call(q, node)),
{
    let read = all_reads(args);
    let holds = exists|picks: Seq<Value>| #[trigger]
        runs_and_holds(q, node.at, name, folded, args, picks);
    let answer = meaning::conditions::script_call(q, node);
    lemma_some_names(args);
    assert(one_names(of) <==> some_names(args)) by {
        if one_names(of) {
            let i = choose|i: int| 0 <= i < of.len() && names_a_field(*#[trigger] of[i]);
            assert(names_a_field(args[i]));
        }
        if some_names(args) {
            let i = choose|i: int| 0 <= i < args.len() && names_a_field(#[trigger] args[i]);
            assert(*of[i] == args[i]);
        }
    }
    if !some_names(args) {
        assert(!computes);
        assert(some_lack(q, of) <==> exists|i: int|
            0 <= i < args.len() && !there(#[trigger] constant(q, args[i]))) by {
            if some_lack(q, of) {
                let i = choose|i: int| 0 <= i < of.len() && #[trigger] lacking(q, of, i);
                assert(!there(constant(q, args[i])));
            }
            if exists|i: int| 0 <= i < args.len() && !there(#[trigger] constant(q, args[i])) {
                let i = choose|i: int|
                    0 <= i < args.len() && !there(#[trigger] constant(q, args[i]));
                assert(lacking(q, of, i));
            }
        }
        assert(answer == constant_answer(q, of, false, holds));
    } else {
        lemma_unmapped_reads(q, read, optional);
        let exists_values = exists|picks: Seq<Value>| #[trigger] runs_with_values(q, args, picks);
        let unmapped = none_mapped(q, read);
        assert(answer == if unmapped && !exists_values {
            None
        } else {
            Some(holds)
        });
        if !computes && unmapped {
            assert forall|picks: Seq<Value>| !#[trigger] script_runs(q, args, picks) by {
                lemma_bare_fields(q, args, picks, args.len());
            }
            assert(!exists_values) by {
                if exists_values {
                    let picks = choose|picks: Seq<Value>| #[trigger]
                        runs_with_values(q, args, picks);
                    assert(script_runs(q, args, picks));
                }
            }
            assert(!holds) by {
                if holds {
                    let picks = choose|picks: Seq<Value>| #[trigger]
                        runs_and_holds(q, node.at, name, folded, args, picks);
                    assert(script_runs(q, args, picks));
                }
            }
        }
    }
}

/// An empty text written as what `stringContains` looks for is found nowhere.
#[verifier::spinoff_prover]
#[verifier::rlimit(20)]
proof fn lemma_nothing_sought(q: Asked, at: ByteSpan, name: Text, folded: bool, args: Seq<Expr>)
    requires
        name == "stringContains"@,
        args.len() == 2,
        args[1].says matches Says::Text(t) && t@ == Seq::<char>::empty(),
    ensures
        forall|picks: Seq<Value>| !#[trigger] held_by(q, at, name, folded, args)(picks),
{
    assert forall|picks: Seq<Value>| !#[trigger] held_by(q, at, name, folded, args)(picks) by {
        lemma_nothing_sought_by(q, at, name, folded, args, picks);
    }
}

/// The same of one choice of values.
#[verifier::spinoff_prover]
proof fn lemma_nothing_sought_by(
    q: Asked,
    at: ByteSpan,
    name: Text,
    folded: bool,
    args: Seq<Expr>,
    picks: Seq<Value>,
)
    requires
        name == "stringContains"@,
        args.len() == 2,
        args[1].says matches Says::Text(t) && t@ == Seq::<char>::empty(),
    ensures
        !held_by(q, at, name, folded, args)(picks),
{
    reveal_strlit("stringContains");
    reveal_strlit("cidrMatch");
    reveal_strlit("startsWith");
    reveal_strlit("endsWith");
    assert("startsWith"@.len() == 10 && "endsWith"@.len() == 8 && "stringContains"@.len() == 14
        && "cidrMatch"@.len() == 9);
    let found = all_worked(q, args, picks);
    lemma_two_values(q, args, picks);
    assert(literal_in(args[1]) == Some(Written::Text(Seq::empty())));
    assert(found[1] == Value::Str(Seq::empty()));
    lemma_empty_is_empty(q);
}

/// What a script asks of `cidrMatch` beside networks written as texts.
proof fn lemma_in_networks(
    q: Asked,
    at: ByteSpan,
    name: Text,
    folded: bool,
    args: Seq<Expr>,
    networks: Seq<String>,
    picks: Seq<Value>,
)
    requires
        name == "cidrMatch"@,
        args.len() >= 2,
        texts_follow(args),
        views(networks) == texts_after(args),
    ensures
        all_worked(q, args, picks).len() == args.len(),
        held_by(q, at, name, folded, args)(picks) == (!some_argument_stops(
            q,
            args,
            picks,
            false,
            args.len(),
        ) && in_one_of(q.env, q.own, all_worked(q, args, picks)[0], views(networks), true)),
{
    let found = all_worked(q, args, picks);
    lemma_worked_texts(q, args, picks);
    assert(views(networks) =~= found.skip(1).map_values(|v: Value| as_text(v)->0)) by {
        assert(views(networks).len() == args.len() - 1);
        assert forall|k: int| 0 <= k < args.len() - 1 implies #[trigger] views(networks)[k]
            == as_text(found[k + 1])->0 by {
            assert(args.drop_first()[k] == args[k + 1]);
            lemma_as_text(said_text(args[k + 1]));
        }
    }
}

} // verus!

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
pub(super) fn in_lower_case(of: Term) -> Term {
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

pub(super) open(super) spec fn lower_full() -> means::Function {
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
    x matches means::Term::Call(g, xs, false) && g == lower_full() && terms_say(
        each(args),
        xs,
    )) by {
        let deep = lemma_called(r.formal(), "lower"@, each(args), x);
        reveal(function_form);
        reveal(lower_form);
    }
}

/// The lower case of a value is that of its text.
pub(super) proof fn lemma_lowered_worth(w: World, of: Term, r: Term, at: Scope, v: Value)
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
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> tests(p, of, op, seq![value]),
        worth(w, of, at, a),
        worth(w, value, at, b),
        forall|o: means::Op| #[trigger] op_says(op, o) ==> o == asks,
        forall|c: means::Choice<Folding>| #[trigger]
            case_says(op, c) ==> c == means::Choice::Set(Folding::Exact),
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
            0 <= i < all.len() && 0 <= j < against.len() implies #[trigger] meets(
            w,
            t,
            all[i],
            against[j],
        ) == (compare(q.env, q.own, same, all[i], against[j]) is True) by {
            assert(compare(q.env, q.own, t, all[i], against[j]) == compare(
                q.env,
                q.own,
                same,
                all[i],
                against[j],
            ));
        }
        if test_says(q, asks, a, b) {
            let (i, j) = choose|i: int, j: int|
                0 <= i < all.len() && 0 <= j < against.len() && #[trigger] compare(
                    q.env,
                    q.own,
                    same,
                    all[i],
                    against[j],
                ) is True;
            assert(meets(w, t, all[i], against[j]));
        }
        if exists|i: int, j: int|
            0 <= i < all.len() && 0 <= j < against.len() && #[trigger] meets(
                w,
                t,
                all[i],
                against[j],
            ) {
            let (i, j) = choose|i: int, j: int|
                0 <= i < all.len() && 0 <= j < against.len() && #[trigger] meets(
                    w,
                    t,
                    all[i],
                    against[j],
                );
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
        assert forall|i: int| 1 <= i < args.len() implies #[trigger] all[i] == Value::Str(
            said_text(args[i]),
        ) by {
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
spec fn held_by(q: Asked, at: ByteSpan, name: Text, folded: bool, args: Seq<Expr>) -> spec_fn(
    Seq<Value>,
) -> bool {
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
                let i = choose|i: int|
                    0 <= i < less.len() && (#[trigger] less[i]).0 == name && less[i].1;
                assert(read[i] == less[i]);
            } else {
                assert(read[read.len() - 1].0 == name && read[read.len() - 1].1);
            }
        }
        if exists|i: int| 0 <= i < read.len() && (#[trigger] read[i]).0 == name && read[i].1 {
            let i = choose|i: int|
                0 <= i < read.len() && (#[trigger] read[i]).0 == name && read[i].1;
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
        none_mapped(q, read) <==> !some_sure(read) && optional.len() > 0 && !any_mapped(
            q,
            optional,
        ),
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
        assert forall|i: int| 0 <= i < read.len() implies (#[trigger] read[i]).1 && !is_mapped(
            q,
            read[i].0,
        ) by {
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
            0 <= j < all_reads(args).len() ==> !there(
                value_of(q, (#[trigger] all_reads(args)[j]).0),
            ),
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
        assert forall|i: int| 0 <= i < less.len() implies (#[trigger] less[i]).says is Field
            || !names_a_field(less[i]) by {
            assert(less[i] == args[i]);
        }
        lemma_bare_fields(q, less, picks.take(n), from);
    }
}

} // verus!
