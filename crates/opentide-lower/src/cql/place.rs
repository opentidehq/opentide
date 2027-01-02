//! What every part of a condition and of a value is made with: the row at hand, the
//! names of what is open, and the box of a form that no page gives a meaning.
//!
//! What is proved: each of these has the value, or holds, that `meaning` says, wherever
//! the row is `seen`. A box is asked of the row, of the text of the form, of the rest
//! of the event and of the elements that are looked at, so its answer is the same
//! wherever it stands.
use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, visible};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Value, one};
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
    answer, gives, lemma_plain_gives, lemma_text_worth, lemma_truth_tells, says_so, tells,
    true_when, worth,
};
use crate::words::{Depends, OnFailure, Repeats};

#[cfg(verus_keep_ghost)]
use super::calm::{calm, calm_argument, lemma_calm_element, lemma_calm_worth};
#[cfg(verus_keep_ghost)]
use super::meaning::{
    Asked, Layout, event_args, field, form_args, open_name, other, read, source_at, unsaid,
    unsaid_value,
};
#[cfg(verus_keep_ghost)]
use super::seen::{Place, lemma_answer_one_string, lemma_element, lemma_seen, one_string};
use super::{Columns, Event, KEPT, Lowerer};

verus! {

impl Lowerer<'_> {
    /// Where a part stands that is read with these columns.
    pub(in crate::cql) open spec fn place(self, cols: Columns) -> Place {
        Place { query: self.query@, cols: cols.layout() }
    }

    /// Whether reading a part has changed nothing that another part depends on.
    pub(in crate::cql) open spec fn as_before(self, was: Self) -> bool {
        self.query == was.query && self.depth == was.depth && self.plans() == was.plans()
    }
}

} // verus!

verus! {

/// What a box is told beside its form, of each row.
#[cfg(verus_keep_ghost)]
pub(super) type Told = spec_fn(Asked) -> Seq<Value>;

/// Whether an argument of a box has this value.
pub(super) open spec fn argument_worth(w: World, of: Argument, s: Scope, v: Value) -> bool {
    match of {
        Argument::Row => false,
        Argument::Of(t) => plainly(t.formal()) && worth(w, t, s, v),
        Argument::Named(_, t) => worth(w, t, s, v),
    }
}

/// Whether some arguments of a box are these values of each row.
pub(super) open spec fn told_of(of: Place, more: Seq<Argument>, values: Told) -> bool {
    &&& forall|q: Asked| (#[trigger] values(q)).len() == more.len()
    &&& forall|q: Asked, w: World, s: Scope, i: int|
        #![trigger of.sees(q, w, s), more[i]]
        of.sees(q, w, s) && 0 <= i < more.len() ==> argument_worth(w, more[i], s, values(q)[i])
}

/// How many values a box is told of the event beside its row.
pub(super) closed spec fn event_count(cols: Layout) -> int {
    (if cols.no_time {
        0int
    } else {
        1
    }) + (if cols.changed {
        0int
    } else {
        2
    }) + (if cols.event is Kept {
        1int
    } else {
        0
    })
}

/// Where each part of what a box is told stands.
pub(super) proof fn lemma_form_args(q: Asked, at: ByteSpan)
    ensures
        event_count(q.cols) >= 0,
        form_args(q, at).len() == 2 + event_count(q.cols) + q.cols.around.len(),
        form_args(q, at)[0] == Value::Map(visible(q.row)),
        form_args(q, at)[1] == Value::Str(source_at(q.query, at)),
        forall|i: int|
            2 <= i < 2 + event_count(q.cols) ==> #[trigger] form_args(q, at)[i] == event_args(q)[i
                - 2],
        forall|i: int|
            2 + event_count(q.cols) <= i < form_args(q, at).len() ==> #[trigger] form_args(q, at)[i]
                == field(q, q.cols.around[i - 2 - event_count(q.cols)]),
{
    reveal(form_args);
    assert(event_args(q).len() == event_count(q.cols));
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

    /// What a box is told of the event beside its row, as `event_args` of `meaning`
    /// lists it.
    #[verus_spec(r =>
        ensures
            r@.len() == event_count(cols.layout()),
            forall|i: int| 0 <= i < r@.len() ==> calm_argument(#[trigger] r@[i]),
            forall|q: Asked, w: World, s: Scope, i: int|
                #![trigger self.place(*cols).sees(q, w, s), r@[i]]
                self.place(*cols).sees(q, w, s) && 0 <= i < r@.len() ==> {
                    r@[i] matches Argument::Of(t) && plainly(t.formal()) && worth(w, t, s, event_args(q)[i])
                },
    )]
    fn told_of_event(&self, cols: &Columns, at: ByteSpan) -> Vec<Argument> {
        proof! { reveal_strlit("$event"); }
        let mut r = Vec::new();
        if !cols.no_time {
            let of = self.column_of_row("$time", at);
            proof! {
                assert forall|q: Asked, w: World, s: Scope| #[trigger] self.place(*cols).sees(q, w, s)
                    implies worth(w, of, s, read(q, "$time"@)) by {
                    lemma_seen(self.place(*cols), q, w, s);
                }
            }
            r.push(Argument::Of(of));
        }
        if !cols.changed {
            let arrived = self.column_of_row("$arrived", at);
            let id = self.column_of_row("$id", at);
            proof! {
                assert forall|q: Asked, w: World, s: Scope| #[trigger] self.place(*cols).sees(q, w, s)
                    implies worth(w, arrived, s, read(q, "$arrived"@)) && worth(w, id, s, read(q, "$id"@)) by {
                    lemma_seen(self.place(*cols), q, w, s);
                }
            }
            r.push(Argument::Of(arrived));
            r.push(Argument::Of(id));
        }
        if matches!(cols.event, Event::Kept) {
            let of = self.column_of_row(KEPT, at);
            proof! {
                assert forall|q: Asked, w: World, s: Scope| #[trigger] self.place(*cols).sees(q, w, s)
                    implies worth(w, of, s, read(q, "$event"@)) by {
                    lemma_seen(self.place(*cols), q, w, s);
                    assert(KEPT@ =~= "$event"@);
                }
            }
            r.push(Argument::Of(of));
        }
        r
    }

    /// What a box is told of the elements that are looked at, the outermost first.
    #[verus_spec(r =>
        ensures
            r@.len() == cols.layout().around.len(),
            forall|i: int| 0 <= i < r@.len() ==> calm_argument(#[trigger] r@[i]),
            forall|q: Asked, w: World, s: Scope, i: int|
                #![trigger self.place(*cols).sees(q, w, s), r@[i]]
                self.place(*cols).sees(q, w, s) && 0 <= i < r@.len() ==> {
                    r@[i] matches Argument::Of(t) && plainly(t.formal()) && worth(w, t, s, field(q, cols.layout().around[i]))
                },
    )]
    fn told_of_around(&self, cols: &Columns, at: ByteSpan) -> Vec<Argument> {
        let mut r = Vec::new();
        let mut next = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                next <= cols.elements@.len(),
                cols.layout().around.len() == cols.elements@.len(),
                r@.len() == next,
                forall|i: int| 0 <= i < r@.len() ==> calm_argument(#[trigger] r@[i]),
                forall|q: Asked, w: World, s: Scope, i: int|
                    #![trigger self.place(*cols).sees(q, w, s), r@[i]]
                    self.place(*cols).sees(q, w, s) && 0 <= i < r@.len() ==> {
                        r@[i] matches Argument::Of(t) && plainly(t.formal()) && worth(w, t, s, field(q, cols.layout().around[i]))
                    },
            decreases cols.elements@.len() - next
        ))]
        while next < cols.elements.len() {
            proof! { super::lemma_around(*cols, next as int); }
            if let Some(element) = cols.element(&cols.elements[next].name) {
                let of = plain_term(&self.s, Term::element(element), at);
                proof! {
                    let name = cols.layout().around[next as int];
                    lemma_calm_element(of, element@);
                    assert forall|q: Asked, w: World, s: Scope| #[trigger] self.place(*cols).sees(q, w, s)
                        implies worth(w, of, s, field(q, name)) by {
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

    /// What a box of a form is told: the row, the text of the form, the rest of the
    /// event, and the elements that are looked at.
    #[verus_spec(r =>
        ensures
            r@.len() == 2 + event_count(cols.layout()) + cols.layout().around.len(),
            r@[0] is Row,
            forall|i: int| 0 <= i < r@.len() ==> calm_argument(#[trigger] r@[i]),
            forall|q: Asked, w: World, s: Scope, i: int|
                #![trigger self.place(*cols).sees(q, w, s), r@[i]]
                self.place(*cols).sees(q, w, s) && 1 <= i < r@.len() ==> {
                    r@[i] matches Argument::Of(t) && plainly(t.formal()) && worth(w, t, s, form_args(q, at)[i])
                },
    )]
    pub(super) fn told(&self, cols: &Columns, at: ByteSpan) -> Vec<Argument> {
        self.all_read(cols);
        let written = Term::text(self.source(at));
        let text = plain_term(&self.s, written, at);
        proof_decl! { let ghost first = text; }
        let mut r = vec![Argument::Row, Argument::Of(text)];
        let mut events = self.told_of_event(cols, at);
        proof_decl! { let ghost heads = events@; }
        r.append(&mut events);
        let mut around = self.told_of_around(cols, at);
        proof_decl! { let ghost rest = around@; }
        r.append(&mut around);
        proof! {
            assert forall|w: World, s: Scope| #[trigger] worth(w, first, s, Value::Str(source_at(self.query@, at))) by {
                lemma_text_worth(w, first, s, source_at(self.query@, at));
            }
            lemma_calm_worth(first, |w: World, s: Scope| Value::Str(source_at(self.query@, at)));
            assert forall|i: int| 0 <= i < r@.len() implies calm_argument(#[trigger] r@[i]) by {
                let head = 2 + heads.len();
                if i >= head {
                    assert(r@[i] == rest[i - head]);
                } else if i >= 2 {
                    assert(r@[i] == heads[i - 2]);
                }
            }
            assert forall|q: Asked, w: World, s: Scope, i: int|
                #![trigger self.place(*cols).sees(q, w, s), r@[i]]
                self.place(*cols).sees(q, w, s) && 1 <= i < r@.len() implies {
                    r@[i] matches Argument::Of(t) && plainly(t.formal()) && worth(w, t, s, form_args(q, at)[i])
                } by {
                lemma_form_args(q, at);
                let head = 2 + heads.len();
                if i == 1 {
                    lemma_text_worth(w, first, s, source_at(self.query@, at));
                } else if i < head {
                    assert(r@[i] == heads[i - 2]);
                } else {
                    assert(r@[i] == rest[i - head]);
                    assert(form_args(q, at)[i] == field(q, q.cols.around[i - head]));
                }
            }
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
                lemma_form_args(q, at);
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
                    lemma_answer_one_string(self.place(*cols), q, w, s, name@, args);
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
                lemma_answer_one_string(self.place(*cols), q, w, s, name@, form_args(q, at));
                assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, s, unsaid(q, name@, at)) by {
                    assert(says(made.formal(), p));
                    lemma_truth_tells(w, p->Truth_0, s, v);
                }
            }
        }
        r
    }

    /// The box of a call as a value: LogScale is told what a box of a form is, and the values
    /// of the arguments. Where it fails there is no value.
    #[verus_spec(r =>
        with Ghost(values): Ghost<Told>
        requires
            told_of(self.place(*cols), more@, values),
        ensures
            forall|q: Asked, w: World, s: Scope| #[trigger] self.place(*cols).sees(q, w, s) ==> {
                let v = one(answer(q.env, name@, form_args(q, at) + values(q)));
                worth(w, r, s, v) && one_string(v) && v == answer(q.env, name@, form_args(q, at) + values(q))
            },
    )]
    pub(super) fn boxed_answer(
        &self,
        at: ByteSpan,
        name: &str,
        more: Vec<Argument>,
        cols: &Columns,
    ) -> Term {
        let mut args = self.told(cols, at);
        proof_decl! { let ghost (heads, rest) = (args@, more@); }
        let mut more = more;
        args.append(&mut more);
        let mut of = Boxed::new(name, Why::Unsupported, args);
        of.reads = Some(Depends::Args);
        of.same_answer = Some(Repeats::Always);
        of.on_failure = Some(OnFailure::Missing);
        proof_decl! { let ghost asked = of; }
        let boxed = Term::boxed(of);
        let r = term(&self.s, boxed, at);
        proof! {
            assert forall|q: Asked, w: World, s: Scope| #[trigger] self.place(*cols).sees(q, w, s) implies {
                let v = one(answer(q.env, name@, form_args(q, at) + values(q)));
                worth(w, r, s, v) && one_string(v) && v == answer(q.env, name@, form_args(q, at) + values(q))
            } by {
                lemma_form_args(q, at);
                let args = form_args(q, at) + values(q);
                let v = answer(q.env, name@, args);
                lemma_seen(self.place(*cols), q, w, s);
                lemma_answer_one_string(self.place(*cols), q, w, s, name@, args);
                assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(w, x, s, v) by {
                    assert(says_term(boxed.formal(), x));
                    let call = x->Opaque_0;
                    assert(box_says(asked, call));
                    assert(asked.args@[0] == heads[0]);
                    assert(argument_says(asked.args@[0], call.args[0]));
                    assert forall|i: int| 1 <= i < args.len() implies ((#[trigger] call.args[i]) matches means::Argument::Term(_, t)
                        && gives(w, t, s, args[i])) by {
                        assert(argument_says(asked.args@[i], call.args[i]));
                        if i < heads.len() {
                            assert(asked.args@[i] == heads[i]);
                            assert(args[i] == form_args(q, at)[i]);
                        } else {
                            assert(asked.args@[i] == rest[i - heads.len()]);
                            assert(args[i] == values(q)[i - heads.len()]);
                        }
                    }
                    assert(args[0] == Value::Map(visible(s.row)));
                    lemma_form_box_gives(w, call, s, args);
                }
            }
        }
        r
    }

    /// The same as a condition.
    #[verus_spec(r =>
        with Ghost(values): Ghost<Told>
        requires
            told_of(self.place(*cols), more@, values),
        ensures
            forall|q: Asked, w: World, s: Scope| #[trigger] self.place(*cols).sees(q, w, s) ==>
                true_when(w, r, s, says_so(q.env, name@, form_args(q, at) + values(q))),
    )]
    pub(super) fn boxed_filter(
        &self,
        at: ByteSpan,
        name: &str,
        more: Vec<Argument>,
        cols: &Columns,
    ) -> Predicate {
        proof_with! { Ghost(values) }
        let value = self.boxed_answer(at, name, more, cols);
        proof_decl! { let ghost given = value; }
        let made = Predicate::truth(value);
        let r = put(&self.s, made, at);
        proof! {
            assert forall|q: Asked, w: World, s: Scope| #[trigger] self.place(*cols).sees(q, w, s)
                implies true_when(w, r, s, says_so(q.env, name@, form_args(q, at) + values(q))) by {
                let args = form_args(q, at) + values(q);
                let v = answer(q.env, name@, args);
                assert(worth(w, given, s, v));
                assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, s, says_so(q.env, name@, args)) by {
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
