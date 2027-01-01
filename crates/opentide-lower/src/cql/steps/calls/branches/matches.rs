//! `match { }` in its usual form: each branch has a guard, then the filters and assignments of
//! a branch of `case`'s usual form.
//!
//! LogScale "will apply each clause from top to bottom until one returns a value (matches the
//! input)" (syntax-conditional). Such a statement is the filter and the `map` that the usual
//! form of `case` is, where a branch takes an event that meets its guard and that its
//! filters keep. An event whose guard is met and whose filters refuse it goes on to the next
//! branch, which is one of the two readings that `match_means` allows.
//!
//! What is proved: the events behind the two nodes are those that `match_means` says, for the
//! guards `*`, a pattern, a regular expression, `?name`, and a filter function that adds no
//! field, negated or not. A statement of any other form goes to `match_step`, which is not
//! proved yet.
// A glob: the imports of `branches` are those of the ghost build too, which clippy does not see.
#[allow(clippy::wildcard_imports)]
use super::*;
use opentide_cql::reading::{Guard, Sign};

#[cfg(verus_keep_ghost)]
use super::super::super::super::flow::bridge::lemma_true_there;
#[cfg(verus_keep_ghost)]
use super::super::super::super::lemma_plans_vendors;
#[cfg(verus_keep_ghost)]
use super::super::super::super::meaning::{found, parameter_text, text_filter};
use super::super::super::super::patterns::{literal_regexp, may_name_a_group};
#[cfg(verus_keep_ghost)]
use super::super::super::super::seen::{Place, lemma_field_seen, lemma_seen};
#[cfg(verus_keep_ghost)]
use super::super::super::super::stages::read::branches::{guard_test, match_guards};
#[cfg(verus_keep_ghost)]
use super::super::super::super::stages::read::columns::name_in;

/// What a guard asks of an event.
#[verus_verify]
pub(super) enum Met {
    /// Every event meets it.
    All,
    /// The events that pass a test.
    Where(Predicate),
}

verus! {

/// Whether a guard is what `guard_test` says: a test of every row, or none where the guard
/// is met by all.
pub(super) open spec fn guard_is(
    names: Names,
    query: Text,
    cols: Layout,
    made: Met,
    test: Test,
) -> bool {
    match made {
        Met::Where(p) => true_there(names, query, cols, p, test),
        Met::All => forall|q: Asked| #[trigger] test(q),
    }
}

/// A guard of its own leaves what the pipeline of a branch does as it was.
proof fn lemma_own_guard(query: Text, cols: Layout, kept: Arm, said: Test)
    requires
        arm_reads(query, cols, kept),
    ensures
        arm_reads(query, cols, Arm { guard: said, ..kept }),
{
    let new = Arm { guard: said, ..kept };
    assert forall|g: Ground, e: Event| #[trigger]
        genuine(g, query, cols, e) && settling(query, cols, new.to)(g) implies {
        let q = of_event(g, query, cols, e);
        let may = one_after_another(starts(g, seq![e]), new.stages);
        &&& (new.test)(q) ==> may(g, seq![arm_after(new, q, e)])
        &&& !(new.test)(q) ==> may(g, Seq::<Event>::empty())
    } by {
        let q = of_event(g, query, cols, e);
        assert(settling(query, cols, kept.to)(g));
        assert(arm_after(new, q, e) == arm_after(kept, q, e));
    }
}

} // verus!

#[verus_verify]
impl Lowerer<'_> {
    /// `match { }`: the usual form as one filter and one `map`, any other as yet unproved.
    #[verus_spec(
        requires
            crate::cql::steps::pending_holds(),
            old(flow).told(old(self).query@, old(self).plans()),
            staged(*old(flow)),
        ensures
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            has_all(final(self).plans(), old(self).plans()),
            final(flow).told(final(self).query@, final(self).plans()),
            staged(*final(flow)),
            exists|s: Stage|
                (match_means(old(self).query@, old(flow).cols.layout(), *field, branches@, old(self).depth as nat, s, final(flow).cols.layout()) || is_box(s))
                    && final(flow).may() == #[trigger] behind(old(flow).may(), s),
    )]
    pub(in crate::cql) fn match_entry(
        &mut self,
        field: &Arg,
        branches: &[Matched],
        flow: &mut Flow,
        at: ByteSpan,
    ) {
        if !self.match_usual(field, branches, flow, at)
            && !self.match_chain(field, branches, flow, at)
        {
            self.match_rest(field, branches, flow, at);
        }
    }

    /// What a guard asks, the field being given to it; `None` for one that is not of the usual
    /// form.
    #[verus_spec(r =>
        requires
            crate::cql::steps::pending_holds(),
        ensures
            final(self).plans() == old(self).plans(),
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            r matches Some(test) ==> (guard_test(old(self).query@, name@, *field, *guard, at, old(self).depth as nat) matches Some(said)
                && guard_is(old(self).plans(), old(self).query@, cols.layout(), test, said)),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    pub(super) fn usual_guard(
        &mut self,
        guard: &Guard,
        name: &str,
        field: &Arg,
        cols: &Columns,
        at: ByteSpan,
    ) -> Option<Met> {
        proof_decl! {
            let ghost (plans, query, depth) = (self.plans(), self.query@, self.depth as nat);
            let ghost layout = cols.layout();
        }
        proof! {
            lemma_plans_vendors(*self);
        }
        match guard {
            Guard::Rest => Some(Met::All),
            Guard::Pattern(value) => {
                let test = self.compare(name, Sign::Eq, value.as_str(), cols, (at, field.at, at));
                proof! {
                    let said = |q: Asked| text_filter(q, name@, Sign::Eq, value@);
                    assert(self.place(*cols) == Place { query, cols: layout });
                    lemma_true_there(plans, query, layout, test, said);
                }
                Some(Met::Where(test))
            }
            Guard::Regex(regex) => {
                if may_name_a_group(regex.pattern.as_str()) {
                    return None;
                }
                let re = literal_regexp(regex)?;
                let read = self.read(name, cols, field.at).0;
                proof_decl! { let ghost tested_term = read; }
                let test = self.regex_test(read, &re, false);
                proof! {
                    let said = |q: Asked| meaning::regex_filter(q, name@, Sign::Eq, *regex, at);
                    assert(self.place(*cols) == Place { query, cols: layout });
                    assert forall|q: Asked, w: World, s: Scope| #[trigger] self.place(*cols).sees(q, w, s)
                        implies true_when(w, test, s, said(q)) by {
                        lemma_seen(self.place(*cols), q, w, s);
                        lemma_field_seen(self.place(*cols), q, w, s, name@);
                        let v = meaning::field(q, name@);
                        assert(worth(w, tested_term, s, v));
                        assert(true_when(w, test, s, found(q, v, regex.pattern@, regex.flags@) != false));
                    }
                    lemma_true_there(plans, query, layout, test, said);
                }
                Some(Met::Where(test))
            }
            Guard::Parameter(parameter) => {
                // "`*` where a filter or a function takes it": the field has to be there.
                let test = self.parameter_filter(name, Sign::Eq, parameter, cols, at);
                proof! {
                    let said = |q: Asked| text_filter(q, name@, Sign::Eq, parameter_text(q, *parameter));
                    assert(self.place(*cols) == Place { query, cols: layout });
                    lemma_true_there(plans, query, layout, test, said);
                }
                Some(Met::Where(test))
            }
            Guard::Call(Called::Plain(call)) => {
                if call.negated || !matches!(family_of(call), Family::Other) {
                    return None;
                }
                let mut bound = cloned_call(call);
                bind_field(&mut bound, cloned_arg(field), self.query);
                let test = self.usual_call(&bound, cols)?;
                proof! {
                    assert(binds_field(query, *call, *field, bound));
                    let chosen = choose|b: Call| binds_field(query, *call, *field, b);
                    assert(binds_field(query, *call, *field, chosen));
                    assert(call_captures(query, chosen, depth) == call_captures(query, bound, depth));
                    let said = guard_test(query, name@, *field, *guard, at, depth)->0;
                    assert(said =~= says_call(bound, false, depth));
                }
                Some(Met::Where(test))
            }
            Guard::Call(Called::Not(_, call)) => {
                // "No page says what `!` makes of" a `regex()` that keeps every event.
                if call.name.as_str() == "regex" || !matches!(family_of(call), Family::Other) {
                    return None;
                }
                let mut bound = cloned_call(call);
                bind_field(&mut bound, cloned_arg(field), self.query);
                let inner = self.usual_call(&bound, cols)?;
                proof! { lemma_turned(bound, depth); }
                let test = self.not_at(inner, call.at, at);
                proof! {
                    assert(binds_field(query, *call, *field, bound));
                    let chosen = choose|b: Call| binds_field(query, *call, *field, b);
                    assert(binds_field(query, *call, *field, chosen));
                    assert(call_captures(query, chosen, depth) == call_captures(query, bound, depth));
                    let said = guard_test(query, name@, *field, *guard, at, depth)->0;
                    assert(said =~= says_call(bound, true, depth));
                    assert forall|w: World, here: Scope|
                        has_plans(w, plans) && #[trigger] sound(ground(w), query, layout, here.row)
                        implies #[trigger] true_when(w, test, here, said(asked(ground(w), query, layout, here.row))) by {
                        let q = asked(ground(w), query, layout, here.row);
                        assert(true_when(w, inner, here, says_call(bound, false, depth)(q)));
                        assert(said(q) == !says_call(bound, false, depth)(q));
                    }
                }
                Some(Met::Where(test))
            }
            Guard::Call(Called::Broken) | Guard::Broken => None,
        }
    }

    /// One branch of the usual form; `None` for any other. Its guard is asked at the depth of
    /// the statement, and its pipeline one level deeper.
    #[verus_spec(r =>
        requires
            crate::cql::steps::pending_holds(),
            old(self).depth < DEPTH / 4,
        ensures
            final(self).plans() == old(self).plans(),
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            r matches Some(one) ==> {
                &&& picked_ok(old(self).plans(), old(self).query@, cols.layout(), one)
                &&& guard_test(old(self).query@, name@, *field, branch.guard, branch.at, old(self).depth as nat) == Some(one.arm@.guard)
                &&& reads_chain(step_means(old(self).query@, old(self).depth as nat + 1), cols.layout(), branch.body.steps@, one.arm@.stages, cols.layout())
                &&& all_per_event(branch.body)
            },
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    fn usual_matched(
        &mut self,
        branch: &Matched,
        name: &str,
        field: &Arg,
        cols: &Columns,
    ) -> Option<Picked> {
        proof_decl! {
            let ghost (plans, query, depth) = (self.plans(), self.query@, self.depth as nat);
            let ghost layout = cols.layout();
        }
        if !is_usual_branch(&branch.body) {
            return None;
        }
        let guard = self.usual_guard(&branch.guard, name, field, cols, branch.at)?;
        self.depth += 1;
        let body = self.usual_branch(&branch.body, cols);
        self.depth -= 1;
        let Picked {
            test,
            set,
            #[cfg(verus_keep_ghost_body)]
            arm,
        } = body?;
        proof_decl! {
            let ghost said = guard_test(query, name@, *field, branch.guard, branch.at, depth)->0;
            let ghost kept = arm@;
            let ghost under = test;
            let ghost new = Arm { guard: said, ..kept };
        }
        proof! { lemma_own_guard(query, layout, kept, said); }
        proof_with! { Ghost(layout), Ghost(said), Ghost(kept) }
        let test = self.branch_test(guard, test, branch.at);
        proof_with! { arm: Ghost(new) }
        let picked = Picked { test, set };
        Some(picked)
    }

    /// The test of a branch: its guard, where it has one, and the test of its pipeline.
    #[verus_spec(r =>
        with Ghost(cols): Ghost<Layout>, Ghost(said): Ghost<Test>, Ghost(kept): Ghost<Arm>
        requires
            guard_is(self.plans(), self.query@, cols, guard, said),
            true_there(self.plans(), self.query@, cols, test, whole(kept)),
            kept.guard == everything(),
        ensures
            true_there(self.plans(), self.query@, cols, r, whole(Arm { guard: said, ..kept })),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    pub(super) fn branch_test(&self, guard: Met, test: Predicate, at: ByteSpan) -> Predicate {
        proof_decl! {
            let ghost (plans, query) = (self.plans(), self.query@);
            let ghost new = Arm { guard: said, ..kept };
            let ghost under = test;
        }
        match guard {
            Met::Where(guard) => {
                proof_decl! { let ghost first = guard; }
                let of = vec![guard, test];
                proof_decl! { let ghost each = of@; }
                let both = placed::all(&self.s, of, at);
                proof! {
                    assert forall|w: World, here: Scope|
                        has_plans(w, plans) && #[trigger] sound(ground(w), query, cols, here.row)
                        implies #[trigger] true_when(w, both, here, whole(new)(asked(ground(w), query, cols, here.row))) by {
                        let q = asked(ground(w), query, cols, here.row);
                        let hold = seq![said(q), (kept.test)(q)];
                        assert(true_when(w, first, here, said(q)));
                        assert(true_when(w, under, here, whole(kept)(q)));
                        assert(whole(kept)(q) == (kept.test)(q));
                        assert(each.len() == 2 && each[0] == first && each[1] == under);
                        assert(each_when(w, each, here, hold));
                        assert((forall|k: int| 0 <= k < hold.len() ==> hold[k]) == whole(new)(q)) by {
                            assert(hold[0] == said(q) && hold[1] == (kept.test)(q));
                        }
                    }
                }
                both
            }
            Met::All => {
                proof! {
                    assert(whole(new) =~= whole(kept)) by {
                        assert forall|q: Asked| #[trigger] whole(new)(q) == whole(kept)(q) by {
                            assert(said(q));
                        }
                    }
                }
                test
            }
        }
    }

    /// The usual form of `match`. Whether the statement is one of it; where it is not, the
    /// flow is as it was.
    #[verus_spec(r =>
        requires
            crate::cql::steps::pending_holds(),
            old(flow).told(old(self).query@, old(self).plans()),
            staged(*old(flow)),
        ensures
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            final(self).plans() == old(self).plans(),
            !r ==> *final(flow) == *old(flow),
            r ==> final(flow).told(final(self).query@, final(self).plans())
                && staged(*final(flow))
                && exists|s: Stage|
                    match_means(old(self).query@, old(flow).cols.layout(), *field, branches@, old(self).depth as nat, s, final(flow).cols.layout())
                        && final(flow).may() == #[trigger] behind(old(flow).may(), s),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    fn match_usual(
        &mut self,
        field: &Arg,
        branches: &[Matched],
        flow: &mut Flow,
        at: ByteSpan,
    ) -> bool {
        if branches.is_empty() || branches.len() > BRANCHES || self.depth >= DEPTH / 4 {
            return false;
        }
        // No page says what a name in backticks inside a text is.
        let Some(name) = text_written(field) else {
            return false;
        };
        if is_ticked(name.as_str()) {
            return false;
        }
        proof_decl! {
            let ghost (plans, query, depth) = (self.plans(), self.query@, self.depth as nat);
            let ghost cols = flow.cols.layout();
        }
        proof! { assert(name_in(*field) == Some(name@)); }
        let mut picked: Vec<Picked> = Vec::with_capacity(branches.len());
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                crate::cql::steps::pending_holds(),
                i <= branches@.len(),
                picked@.len() == i,
                self.plans() == plans,
                plans == old(self).plans(),
                self.query == old(self).query,
                self.query@ == query,
                self.depth as nat == depth,
                self.depth == old(self).depth,
                self.depth < DEPTH / 4,
                flow.cols.layout() == cols,
                *flow == *old(flow),
                forall|k: int| 0 <= k < i ==> {
                    &&& picked_ok(plans, query, cols, #[trigger] picked@[k])
                    &&& guard_test(query, name@, *field, branches@[k].guard, branches@[k].at, depth) == Some(picked@[k].arm@.guard)
                    &&& reads_chain(step_means(query, depth + 1), cols, branches@[k].body.steps@, picked@[k].arm@.stages, cols)
                    &&& all_per_event(branches@[k].body)
                },
            decreases branches@.len() - i,
        ))]
        while i < branches.len() {
            match self.usual_matched(&branches[i], name.as_str(), field, &flow.cols) {
                Some(one) => picked.push(one),
                None => return false,
            }
            i += 1;
        }
        proof_decl! { let ghost all = picked@; }
        self.taken(flow, picked, at);
        proof! {
            let arms = arms_of(all);
            let s = statement(query, cols, arms);
            let read = read_of(arms);
            let guards = match_guards(query, cols, *field, branches@, depth);
            assert(read.len() == branches@.len());
            assert forall|k: int| 0 <= k < branches@.len() implies {
                &&& all_per_event((#[trigger] branches@[k]).body)
                &&& guard_test(query, name@, *field, branches@[k].guard, branches@[k].at, depth) is Some
            } by {
                assert(picked_ok(plans, query, cols, all[k]));
            }
            assert forall|k: int| 0 <= k < branches@.len() implies pipeline_reads(
                query,
                depth,
                cols,
                branches@[k].body,
                #[trigger] read[k],
            ) by {
                assert(picked_ok(plans, query, cols, all[k]));
                assert(arms[k] == all[k].arm@);
                assert(chain_tried(arms[k].stages, cols));
                assert(read[k] == piped(arms[k].stages));
            }
            assert(guards_of(query, cols, arms) =~= guards) by {
                assert forall|k: int| 0 <= k < arms.len() implies #[trigger] guards_of(query, cols, arms)[k] == guards[k] by {
                    assert(picked_ok(plans, query, cols, all[k]));
                    assert(arms[k] == all[k].arm@);
                }
            }
            assert(s == branched(query, cols, guards, read, true));
            assert(match_means(query, cols, *field, branches@, depth, s, flow.cols.layout()));
        }
        true
    }
}
