//! What every part of a condition and of a value is made with: the row at hand, the
//! names of what is open, and the box of a form that no page gives a meaning.
//!
//! What is proved: each of these has the value, or holds, that `meaning` says, in every
//! world a module is read in. A box is asked of the event, of the text of the form and
//! of the elements that are looked at, so its answer is the same wherever it stands.
use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, visible};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Value;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Argument, Boxed, Predicate, Term, Unknown, Why};
#[cfg(verus_keep_ghost)]
use crate::made::{argument_says, box_says, plainly, says, says_term};
use crate::placed::{plain_term, put, term};
#[cfg(verus_keep_ghost)]
use crate::told::fields::{lemma_open_taken, lemma_open_term_taken};
#[cfg(verus_keep_ghost)]
use crate::told::many::lemma_form_box_gives;
#[cfg(verus_keep_ghost)]
use crate::told::{
    answer, gives, lemma_plain_gives, lemma_text_worth, lemma_truth_tells, tells, true_when, worth,
};
use crate::words::{Depends, OnFailure, Repeats};

#[cfg(verus_keep_ghost)]
use super::meaning::{Asked, field, form_args, open_name, other, source_at, unsaid, unsaid_value};
#[cfg(verus_keep_ghost)]
use super::seen::{Place, lemma_answer_settled, lemma_element, lemma_seen};
use super::{Columns, Lowerer};

verus! {

impl Lowerer<'_> {
    /// Where a part stands that is read with these columns.
    pub(in crate::cql) open spec fn place(self, cols: Columns) -> Place {
        Place { names: self.plans(), query: self.query@, cols: cols.layout() }
    }

    /// Whether reading a part has changed nothing that another part depends on.
    pub(in crate::cql) open spec fn as_before(self, was: Self) -> bool {
        self.plans() == was.plans() && self.query == was.query && self.depth == was.depth
    }
}

} // verus!

#[verus_verify]
impl Lowerer<'_> {
    /// The text of a place of the query.
    // unproved(library): it cuts the text at bytes, which the parser gave
    #[verus_verify(external_body)]
    #[verus_spec(r => ensures r@ == source_at(self.query@, at))]
    pub(super) fn source(&self, at: ByteSpan) -> &str {
        self.query.get(at.start..at.end).unwrap_or_default()
    }

    /// Why a value is open, as the profile says it.
    // unproved(library): it looks the reason up in the profile, and claims nothing of it
    #[verus_verify(external_body)]
    fn because(&self, name: &str) -> String {
        self.profile.unknown(name).reason
    }

    /// What the profile leaves open under a name.
    #[verus_spec(r => ensures r.name() == open_name(name@))]
    pub(super) fn unknown(&self, name: &str) -> Unknown {
        let mut id = "cql:".to_owned();
        id.push_str(name);
        proof! { assert(id@ =~= open_name(name@)); }
        Unknown::new(&id, &self.because(name))
    }

    /// What a box of a form is told: the event, the text of the form, and the elements
    /// that are looked at.
    #[verus_spec(r =>
        ensures
            r@.len() == 2 + cols.layout().around.len(),
            r@[0] is Row,
            forall|q: Asked, w: World, s: Scope, i: int|
                #![trigger self.place(*cols).sees(q, w, s), r@[i]]
                self.place(*cols).sees(q, w, s) && 1 <= i < r@.len() ==> {
                    r@[i] matches Argument::Of(t) && plainly(t.formal()) && worth(w, t, s, form_args(q, at)[i])
                },
    )]
    fn told(&self, cols: &Columns, at: ByteSpan) -> Vec<Argument> {
        self.all_read(cols);
        let written = Term::text(self.source(at));
        let text = plain_term(&self.s, written, at);
        proof_decl! { let ghost first = text; }
        let mut r = vec![Argument::Row, Argument::Of(text)];
        proof! {
            assert forall|q: Asked, w: World, s: Scope| #[trigger] self.place(*cols).sees(q, w, s)
                implies worth(w, first, s, form_args(q, at)[1]) by {
                lemma_text_worth(w, first, s, source_at(self.query@, at));
            }
        }
        let mut next = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                next <= cols.elements@.len(),
                cols.layout().around.len() == cols.elements@.len(),
                r@.len() == 2 + next,
                r@[0] is Row,
                forall|q: Asked, w: World, s: Scope, i: int|
                    #![trigger self.place(*cols).sees(q, w, s), r@[i]]
                    self.place(*cols).sees(q, w, s) && 1 <= i < r@.len() ==> {
                        r@[i] matches Argument::Of(t) && plainly(t.formal()) && worth(w, t, s, form_args(q, at)[i])
                    },
            decreases cols.elements@.len() - next
        ))]
        while next < cols.elements.len() {
            proof! { super::lemma_around(*cols, next as int); }
            if let Some(element) = cols.element(&cols.elements[next].name) {
                let of = plain_term(&self.s, Term::element(element), at);
                proof! {
                    let name = cols.layout().around[next as int];
                    assert forall|q: Asked, w: World, s: Scope| #[trigger] self.place(*cols).sees(q, w, s)
                        implies worth(w, of, s, form_args(q, at)[2 + next]) by {
                        assert(form_args(q, at)[2 + next] == field(q, name));
                        assert forall|x: means::Term| #[trigger] says_term(of.formal(), x) implies gives(w, x, s, field(q, name)) by {
                            lemma_element(self.place(*cols), q, w, s, name);
                            lemma_plain_gives(w, x, s, field(q, name));
                        }
                    }
                }
                r.push(Argument::Of(of));
            }
            next += 1;
        }
        r
    }

    /// The box of a form: LogScale has the answer, and it is the same for the same event
    /// and the same form. Where it fails there is no value.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope| #[trigger] self.place(*cols).sees(q, w, s) ==>
                worth(w, r, s, unsaid_value(q, name@, at)),
    )]
    pub(super) fn boxed_term(&self, at: ByteSpan, name: &str, why: Why, cols: &Columns) -> Term {
        let mut of = Boxed::new(name, why, self.told(cols, at));
        of.reads = Some(Depends::Args);
        of.same_answer = Some(Repeats::Always);
        of.on_failure = Some(OnFailure::Missing);
        proof_decl! { let ghost asked = of; }
        let made = Term::boxed(of);
        let r = term(&self.s, made, at);
        proof! {
            assert forall|q: Asked, w: World, s: Scope| #[trigger] self.place(*cols).sees(q, w, s)
                implies worth(w, r, s, unsaid_value(q, name@, at)) by {
                let args = form_args(q, at);
                lemma_seen(self.place(*cols), q, w, s);
                assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(w, x, s, unsaid_value(q, name@, at)) by {
                    assert(says_term(made.formal(), x));
                    let call = x->Opaque_0;
                    assert(box_says(asked, call));
                    assert(argument_says(asked.args@[0], call.args[0]));
                    assert forall|i: int| 1 <= i < args.len() implies ((#[trigger] call.args[i]) matches means::Argument::Term(_, t)
                        && gives(w, t, s, args[i])) by {
                        assert(argument_says(asked.args@[i], call.args[i]));
                    }
                    assert(args[0] == Value::Map(visible(s.row)));
                    lemma_form_box_gives(w, call, s, args);
                    lemma_answer_settled(self.place(*cols), q, w, s, name@, args);
                }
            }
        }
        r
    }

    /// The same of a condition: it holds where LogScale says so.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope| #[trigger] self.place(*cols).sees(q, w, s) ==>
                true_when(w, r, s, unsaid(q, name@, at)),
    )]
    pub(super) fn boxed_test(
        &self,
        at: ByteSpan,
        name: &str,
        why: Why,
        cols: &Columns,
    ) -> Predicate {
        let of = self.boxed_term(at, name, why, cols);
        proof_decl! { let ghost asked = of; }
        let made = Predicate::truth(of);
        let r = put(&self.s, made, at);
        proof! {
            assert forall|q: Asked, w: World, s: Scope| #[trigger] self.place(*cols).sees(q, w, s)
                implies true_when(w, r, s, unsaid(q, name@, at)) by {
                let v = unsaid_value(q, name@, at);
                assert(worth(w, asked, s, v));
                lemma_seen(self.place(*cols), q, w, s);
                lemma_answer_settled(self.place(*cols), q, w, s, name@, form_args(q, at));
                assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, s, unsaid(q, name@, at)) by {
                    assert(says(made.formal(), p));
                    lemma_truth_tells(w, p->Truth_0, s, v);
                }
            }
        }
        r
    }

    /// One of two, nobody says which.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope, x: bool|
                #![trigger self.place(*cols).sees(q, w, s), true_when(w, a, s, x)]
                self.place(*cols).sees(q, w, s) && !other(q, name@) && true_when(w, a, s, x) ==> true_when(w, r, s, x),
            forall|q: Asked, w: World, s: Scope, y: bool|
                #![trigger self.place(*cols).sees(q, w, s), true_when(w, b, s, y)]
                self.place(*cols).sees(q, w, s) && other(q, name@) && true_when(w, b, s, y) ==> true_when(w, r, s, y),
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(unused_variables, reason = "the columns are what the proof speaks of")
    )]
    pub(super) fn either_test(
        &self,
        name: &str,
        a: Predicate,
        b: Predicate,
        cols: &Columns,
        at: ByteSpan,
    ) -> Predicate {
        let of = Predicate::open(&self.unknown(name), a, b);
        let r = put(&self.s, of, at);
        proof! {
            assert forall|q: Asked, w: World, s: Scope, x: bool|
                #![trigger self.place(*cols).sees(q, w, s), true_when(w, a, s, x)]
                self.place(*cols).sees(q, w, s) && !other(q, name@) && true_when(w, a, s, x) implies true_when(w, r, s, x) by {
                assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, s, x) by {
                    assert(says(of.formal(), p));
                    let open = p->Open_0;
                    assert(says(a.formal(), open.candidates->0[0]));
                    lemma_open_taken(w, open, s, x);
                }
            }
            assert forall|q: Asked, w: World, s: Scope, y: bool|
                #![trigger self.place(*cols).sees(q, w, s), true_when(w, b, s, y)]
                self.place(*cols).sees(q, w, s) && other(q, name@) && true_when(w, b, s, y) implies true_when(w, r, s, y) by {
                assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, s, y) by {
                    assert(says(of.formal(), p));
                    let open = p->Open_0;
                    assert(says(b.formal(), open.candidates->0[1]));
                    lemma_open_taken(w, open, s, y);
                }
            }
        }
        r
    }

    /// The same of two terms.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope, v: Value|
                #![trigger self.place(*cols).sees(q, w, s), worth(w, a, s, v)]
                self.place(*cols).sees(q, w, s) && !other(q, name@) && worth(w, a, s, v) ==> worth(w, r, s, v),
            forall|q: Asked, w: World, s: Scope, u: Value|
                #![trigger self.place(*cols).sees(q, w, s), worth(w, b, s, u)]
                self.place(*cols).sees(q, w, s) && other(q, name@) && worth(w, b, s, u) ==> worth(w, r, s, u),
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(unused_variables, reason = "the columns are what the proof speaks of")
    )]
    pub(super) fn either_term(
        &self,
        name: &str,
        a: Term,
        b: Term,
        cols: &Columns,
        at: ByteSpan,
    ) -> Term {
        let made = Term::open(&self.unknown(name), a, b);
        let r = term(&self.s, made, at);
        proof! {
            assert forall|q: Asked, w: World, s: Scope, v: Value|
                #![trigger self.place(*cols).sees(q, w, s), worth(w, a, s, v)]
                self.place(*cols).sees(q, w, s) && !other(q, name@) && worth(w, a, s, v) implies worth(w, r, s, v) by {
                assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(w, x, s, v) by {
                    assert(says_term(made.formal(), x));
                    let open = x->Open_0;
                    assert(says_term(a.formal(), open.candidates->0[0]));
                    lemma_open_term_taken(w, open, s, v);
                }
            }
            assert forall|q: Asked, w: World, s: Scope, u: Value|
                #![trigger self.place(*cols).sees(q, w, s), worth(w, b, s, u)]
                self.place(*cols).sees(q, w, s) && other(q, name@) && worth(w, b, s, u) implies worth(w, r, s, u) by {
                assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(w, x, s, u) by {
                    assert(says_term(made.formal(), x));
                    let open = x->Open_0;
                    assert(says_term(b.formal(), open.candidates->0[1]));
                    lemma_open_term_taken(w, open, s, u);
                }
            }
        }
        r
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::cql::{profile, saved};

    /// What a lowering of a query makes, before it has read anything.
    fn with<T>(query: &str, make: impl FnOnce(&Lowerer<'_>) -> T) -> T {
        let (tree, _) = opentide_cql::parser::parse(query);
        let saved = saved::Saved::of(query, &tree, &saved::Definitions::default());
        make(&Lowerer::new(profile().unwrap(), query, &saved, None))
    }

    #[test]
    fn the_text_of_a_place_is_the_querys() {
        with("a=é b", |of| {
            assert_eq!(of.source(ByteSpan::new(2, 4)), "é");
            // A place that no parser gives: past the end, or inside a character.
            assert_eq!(of.source(ByteSpan::new(2, 9)), "");
            assert_eq!(of.source(ByteSpan::new(3, 4)), "");
        });
    }

    #[test]
    fn a_reason_is_the_profiles() {
        with("a", |of| {
            for name in ["number_equality", "regex_case", "parameter_default"] {
                let (made, said) = (of.unknown(name), of.profile.unknown(name));
                assert_eq!((made.id, made.reason), (said.id, said.reason));
            }
        });
    }
}
