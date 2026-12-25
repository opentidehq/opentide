//! What every part of a query is made with: its place, the name of what is
//! open, and the box of what nobody gives a meaning.
//!
//! What is proved: each of these is true of an event exactly when `meaning` says
//! so, in every world a module is read in.
use opentide_core::ByteSpan;
use opentide_datadog::Profile as Surface;
use opentide_mir::Json;
#[cfg(verus_keep_ghost)]
use opentide_mir::json;
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::get;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::admits;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, visible};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Value;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::meaning::{
    Asked, field_name, field_named, open_name, other, picks, source_at, unsaid, unsaid_in,
};
#[cfg(verus_keep_ghost)]
use super::values::named;
use crate::form::{Argument, Boxed, Predicate, Term, Unknown, Value as _, Why, list, object, text};
#[cfg(verus_keep_ghost)]
use crate::made::{
    argument_says, box_says, each_says, lemma_absent, lemma_dressed, lemma_dressed_term,
    lemma_there, plainly, says, says_term,
};
use crate::session::Session;
#[cfg(verus_keep_ghost)]
use crate::told::many::{
    is_open, lemma_event_box_gives, lemma_field_box_gives, lemma_one_of_several, lemma_several_tell,
};
#[cfg(verus_keep_ghost)]
use crate::told::{
    answer, lemma_all_tells, lemma_any_tells, lemma_literal_tells, lemma_not_tells,
    lemma_open_tells, lemma_present_tells, lemma_settle_tells, lemma_text_worth, lemma_truth_tells,
    tells, there, true_when, worth,
};
use crate::words::{Depends, OnFailure, Repeats, Truth};

/// What lowers a query.
#[verus_verify]
pub struct Lower<'l, 'q> {
    /// What it is told and asks for places.
    pub s: &'l Session<'q>,
    /// The text of the query.
    pub query: &'q str,
    /// Where it runs.
    pub surface: Surface,
}

verus! {

/// Some drafts in the formal definition.
pub open spec fn formals(of: Seq<Json>) -> Seq<formal::Json> {
    of.map_values(|one: Json| json(one))
}

impl Lower<'_, '_> {
    /// Whether a query is asked of the row that a module reads there.
    pub open spec fn fits(self, q: Asked, w: World, at: Scope) -> bool {
        &&& q.env == w.env
        &&& q.own == w.module.tokenizers
        &&& admits(w.module, w.env)
        &&& q.query == self.query@
        &&& q.surface == self.surface
        &&& q.row == at.row
    }
}

/// Whether each of some predicates is true exactly when these are.
pub open spec fn each_when(w: World, of: Seq<Predicate>, at: Scope, hold: Seq<bool>) -> bool {
    &&& of.len() == hold.len()
    &&& forall|i: int| 0 <= i < of.len() ==> true_when(w, #[trigger] of[i], at, hold[i])
}

/// The same of what they are read as.
proof fn lemma_each_when(
    w: World,
    of: Seq<Predicate>,
    ps: Seq<means::Predicate>,
    at: Scope,
    hold: Seq<bool>,
)
    requires
        each_when(w, of, at, hold),
        each_says(of, ps),
    ensures
        forall|i: int| 0 <= i < ps.len() ==> tells(w, #[trigger] ps[i], at, hold[i]),
{
    assert forall|i: int| 0 <= i < ps.len() implies tells(w, #[trigger] ps[i], at, hold[i]) by {
        assert(true_when(w, of[i], at, hold[i]));
    }
}

} // verus!
/// Why a value is open.
#[verus_spec(r =>
    ensures
        r.name() == open_name(name@),
)]
pub fn unknown(name: &str) -> Unknown {
    let mut id = "datadog:".to_owned();
    id.push_str(name);
    proof! { assert(id@ =~= open_name(name@)); }
    Unknown::new(&id, &because(name))
}

/// The same where each field may answer in its own way.
#[verus_spec(r =>
    ensures
        r.name() == field_name(name@, field@),
)]
pub fn unknown_of(name: &str, field: &str) -> Unknown {
    let mut id = "datadog:".to_owned();
    id.push_str(name);
    id.push(':');
    id.push_str(field);
    proof! { assert(id@ =~= field_name(name@, field@)); }
    Unknown::new(&id, &because(name))
}

/// What the profile says of it.
// unproved(no-promise): a sentence of the profile, for a person
#[verus_verify(external_body)]
fn because(name: &str) -> String {
    super::profile().map_or_else(|wrong| wrong.0.clone(), |of| of.unknown(name).reason)
}

/// One of several parts, nobody says which.
#[verus_spec(r =>
    ensures
        is_open(json(r), why.name(), formals(of@)),
        forall|k: Seq<char>| k != "open"@ && k != "id"@ && k != "reason"@ ==> #[trigger] get(json(r), k) is None,
)]
pub fn several(why: &Unknown, of: Vec<Json>) -> Json {
    proof_decl! { let ghost given = of@; }
    let r = object(vec![
        ("open", list(of)),
        ("id", text(&why.id)),
        ("reason", text(&why.reason)),
    ]);
    proof! {
        reveal_strlit("open");
        reveal_strlit("id");
        reveal_strlit("reason");
        let all = json(r)->Object_0;
        assert(all[0] == ("open"@, formal::Json::List(formals(given))));
        assert(all[1] == ("id"@, formal::Json::Str(why.name())));
        assert(all[2].0 == "reason"@);
        lemma_absent(all);
        lemma_there(all, 0);
        lemma_there(all, 1);
    }
    r
}

/// The text of a place of a query.
// unproved(library): it cuts the text at bytes, which the parser gave
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r@ == source_at(query@, at),
)]
fn source(query: &str, at: ByteSpan) -> &str {
    query.get(at.start..at.end).unwrap_or_default()
}

#[verus_verify]
impl Lower<'_, '_> {
    /// A predicate at its place.
    #[verus_spec(r =>
        ensures
            forall|p: means::Predicate| #[trigger] says(r.formal(), p) ==> says(of.formal(), p),
    )]
    pub fn at(&self, of: Predicate, at: ByteSpan) -> Predicate {
        let r = of.at(self.s.place(at), self.s.via());
        proof! {
            assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies says(of.formal(), p) by {
                lemma_dressed(r.formal(), of.formal(), p);
            }
        }
        r
    }

    /// A term at its place.
    #[verus_spec(r =>
        requires
            plainly(of.formal()),
        ensures
            plainly(r.formal()),
            forall|x: means::Term| #[trigger] says_term(r.formal(), x) ==> says_term(of.formal(), x),
    )]
    pub fn term_at(&self, of: Term, at: ByteSpan) -> Term {
        let r = of.at(self.s.place(at), self.s.via());
        proof! {
            assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies says_term(of.formal(), x) by {
                lemma_dressed_term(r.formal(), of.formal(), x);
            }
        }
        r
    }

    /// The same of any term.
    #[verus_spec(r =>
        ensures
            forall|x: means::Term| #[trigger] says_term(r.formal(), x) ==> says_term(of.formal(), x),
    )]
    pub fn placed(&self, of: Term, at: ByteSpan) -> Term {
        let r = of.at(self.s.place(at), self.s.via());
        proof! {
            assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies says_term(of.formal(), x) by {
                lemma_dressed_term(r.formal(), of.formal(), x);
            }
        }
        r
    }

    /// A part nobody lowers: whether it finds the event is for Datadog to say,
    /// from the event and the query's own text.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) ==> true_when(w, r, s, unsaid(q, name@, at)),
    )]
    pub fn boxed(&self, name: &str, why: Why, at: ByteSpan) -> Predicate {
        let written = Term::text(source(self.query, at));
        let text = self.term_at(written, at);
        proof_decl! { let ghost said = text; }
        let mut of = Boxed::new(name, why, vec![Argument::Row, Argument::Of(text)]);
        of.reads = Some(Depends::Args);
        of.same_answer = Some(Repeats::Always);
        of.on_failure = Some(OnFailure::Missing);
        proof_decl! { let ghost asked = of; }
        let call = self.term_at(Term::boxed(of), at);
        let truth = Predicate::truth(call);
        let settled = Predicate::settle(truth);
        let r = self.at(settled, at);
        proof! {
            assert forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) implies true_when(w, r, s, unsaid(q, name@, at)) by {
                let v = Value::Str(source_at(q.query, at));
                assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, s, unsaid(q, name@, at)) by {
                    let inner = *p->Settle_0;
                    let x = inner->Truth_0;
                    let call = x->Opaque_0;
                    assert(says(truth.formal(), inner));
                    assert(box_says(asked, call));
                    assert(argument_says(asked.args@[0], call.args[0]));
                    assert(argument_says(asked.args@[1], call.args[1]));
                    lemma_text_worth(w, said, s, source_at(q.query, at));
                    lemma_event_box_gives(w, call, s, v);
                    let args = seq![Value::Map(visible(s.row)), v];
                    lemma_truth_tells(w, x, s, answer(w.env, name@, args));
                    lemma_settle_tells(w, inner, s, unsaid(q, name@, at));
                }
            }
        }
        r
    }

    /// The same of a part of a field's values, from the field too.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) ==> true_when(w, r, s, unsaid_in(q, named(field), name@, at)),
    )]
    pub fn boxed_in(&self, field: Option<&str>, name: &str, why: Why, at: ByteSpan) -> Predicate {
        let written = Term::text(source(self.query, at));
        let text = self.term_at(written, at);
        let column = match field {
            Some(name) => name,
            None => "$*",
        };
        let column = self.term_at(Term::text(column), at);
        proof_decl! { let ghost (said, whose) = (text, column); }
        let mut of = Boxed::new(
            name,
            why,
            vec![Argument::Row, Argument::Of(text), Argument::Of(column)],
        );
        of.reads = Some(Depends::Args);
        of.same_answer = Some(Repeats::Always);
        of.on_failure = Some(OnFailure::Missing);
        proof_decl! { let ghost asked = of; }
        let call = self.term_at(Term::boxed(of), at);
        let truth = Predicate::truth(call);
        let settled = Predicate::settle(truth);
        let r = self.at(settled, at);
        proof! {
            assert forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) implies true_when(w, r, s, unsaid_in(q, named(field), name@, at)) by {
                let v = Value::Str(source_at(q.query, at));
                assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, s, unsaid_in(q, named(field), name@, at)) by {
                    let inner = *p->Settle_0;
                    let x = inner->Truth_0;
                    let call = x->Opaque_0;
                    assert(says(truth.formal(), inner));
                    assert(box_says(asked, call));
                    assert(argument_says(asked.args@[0], call.args[0]));
                    assert(argument_says(asked.args@[1], call.args[1]));
                    assert(argument_says(asked.args@[2], call.args[2]));
                    let u = Value::Str(field_named(named(field)));
                    lemma_text_worth(w, said, s, source_at(q.query, at));
                    lemma_text_worth(w, whose, s, field_named(named(field)));
                    lemma_field_box_gives(w, call, s, v, u);
                    let args = seq![Value::Map(visible(s.row)), v, u];
                    lemma_truth_tells(w, x, s, answer(w.env, name@, args));
                    lemma_settle_tells(w, inner, s, unsaid_in(q, named(field), name@, at));
                }
            }
        }
        r
    }

    /// One of two, nobody says which.
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope, x: bool, y: bool|
                #![trigger self.fits(q, w, s), true_when(w, a, s, x), true_when(w, b, s, y)]
                self.fits(q, w, s) && true_when(w, a, s, x) && true_when(w, b, s, y) ==> true_when(w, r, s, if other(q, name@) { y } else { x }),
    )]
    pub fn either(&self, name: &str, a: Predicate, b: Predicate, at: ByteSpan) -> Predicate {
        let why = unknown(name);
        let of = Predicate::open(&why, a, b);
        let r = self.at(of, at);
        proof! {
            assert forall|q: Asked, w: World, s: Scope, x: bool, y: bool|
                #![trigger self.fits(q, w, s), true_when(w, a, s, x), true_when(w, b, s, y)]
                self.fits(q, w, s) && true_when(w, a, s, x) && true_when(w, b, s, y) implies true_when(w, r, s, if other(q, name@) { y } else { x }) by {
                assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, s, if other(q, name@) { y } else { x }) by {
                    assert(says(of.formal(), p));
                    lemma_open_tells(w, p->Open_0, s, x, y);
                }
            }
        }
        r
    }

    /// One of several, nobody says which.
    #[verus_spec(r =>
        requires
            of.len() > 0,
        ensures
            forall|q: Asked, w: World, s: Scope, hold: Seq<bool>|
                #![trigger self.fits(q, w, s), each_when(w, of@, s, hold)]
                self.fits(q, w, s) && each_when(w, of@, s, hold) ==> true_when(w, r, s, hold[picks(q, why.name(), hold.len() as int)]),
    )]
    pub fn one_of(&self, why: &Unknown, of: Vec<Predicate>, at: ByteSpan) -> Predicate {
        proof_decl! { let ghost given = of@; }
        let mut all: Vec<Json> = Vec::new();
        #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
            invariant
                iter.seq() == given,
                all@.len() == iter.index(),
                forall|i: int| 0 <= i < all@.len() ==> json(#[trigger] all@[i]) == given[i].formal(),
        ))]
        for one in of {
            all.push(one.json());
        }
        let made = Predicate::from_json(several(why, all));
        let r = self.at(made, at);
        proof! {
            assert(formals(all@) =~= given.map_values(|one: Predicate| one.formal()));
            assert forall|q: Asked, w: World, s: Scope, hold: Seq<bool>|
                #![trigger self.fits(q, w, s), each_when(w, given, s, hold)]
                self.fits(q, w, s) && each_when(w, given, s, hold) implies true_when(w, r, s, hold[picks(q, why.name(), hold.len() as int)]) by {
                assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, s, hold[picks(q, why.name(), hold.len() as int)]) by {
                    assert(says(made.formal(), p));
                    lemma_one_of_several(made.formal(), why.name(), given, p);
                    lemma_each_when(w, given, p->Open_0.candidates->0, s, hold);
                    lemma_several_tell(w, p, why.name(), s, hold);
                }
            }
        }
        r
    }

    /// All of some.
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope, hold: Seq<bool>|
                #[trigger] each_when(w, of@, s, hold) ==> true_when(w, r, s, forall|i: int| 0 <= i < hold.len() ==> hold[i]),
    )]
    pub fn all(&self, of: Vec<Predicate>, at: ByteSpan) -> Predicate {
        proof_decl! { let ghost given = of@; }
        let made = Predicate::all(of);
        let r = self.at(made, at);
        proof! {
            assert forall|w: World, s: Scope, hold: Seq<bool>|
                #[trigger] each_when(w, given, s, hold) implies true_when(w, r, s, forall|i: int| 0 <= i < hold.len() ==> hold[i]) by {
                assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, s, forall|i: int| 0 <= i < hold.len() ==> hold[i]) by {
                    assert(says(made.formal(), p));
                    lemma_each_when(w, given, p->All_0, s, hold);
                    lemma_all_tells(w, p->All_0, s, hold);
                }
            }
        }
        r
    }

    /// One of some, or more.
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope, hold: Seq<bool>|
                #[trigger] each_when(w, of@, s, hold) ==> true_when(w, r, s, exists|i: int| 0 <= i < hold.len() && hold[i]),
    )]
    pub fn any(&self, of: Vec<Predicate>, at: ByteSpan) -> Predicate {
        proof_decl! { let ghost given = of@; }
        let made = Predicate::some_of(of);
        let r = self.at(made, at);
        proof! {
            assert forall|w: World, s: Scope, hold: Seq<bool>|
                #[trigger] each_when(w, given, s, hold) implies true_when(w, r, s, exists|i: int| 0 <= i < hold.len() && hold[i]) by {
                assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, s, exists|i: int| 0 <= i < hold.len() && hold[i]) by {
                    assert(says(made.formal(), p));
                    lemma_each_when(w, given, p->Any_0, s, hold);
                    lemma_any_tells(w, p->Any_0, s, hold);
                }
            }
        }
        r
    }

    /// Both of two.
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope, x: bool, y: bool|
                #![trigger true_when(w, a, s, x), true_when(w, b, s, y)]
                true_when(w, a, s, x) && true_when(w, b, s, y) ==> true_when(w, r, s, x && y),
    )]
    pub fn both(&self, a: Predicate, b: Predicate, at: ByteSpan) -> Predicate {
        let of = vec![a, b];
        proof_decl! { let ghost given = of@; }
        let r = self.all(of, at);
        proof! {
            assert forall|w: World, s: Scope, x: bool, y: bool|
                #![trigger true_when(w, a, s, x), true_when(w, b, s, y)]
                true_when(w, a, s, x) && true_when(w, b, s, y) implies true_when(w, r, s, x && y) by {
                let hold = seq![x, y];
                assert(given =~= seq![a, b]);
                assert(each_when(w, given, s, hold));
                assert(hold[0] == x && hold[1] == y);
                assert((forall|i: int| 0 <= i < hold.len() ==> hold[i]) == (x && y));
            }
        }
        r
    }

    /// What does not hold: a missing field fails a test, so what negates it takes
    /// the event.
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope, x: bool| #[trigger] true_when(w, of, s, x) ==> true_when(w, r, s, !x),
    )]
    pub fn not(&self, of: Predicate, at: ByteSpan) -> Predicate {
        let settled = Predicate::settle(of);
        let inner = self.at(settled, at);
        let made = Predicate::not(inner);
        let r = self.at(made, at);
        proof! {
            assert forall|w: World, s: Scope, x: bool| #[trigger] true_when(w, of, s, x) implies true_when(w, r, s, !x) by {
                assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, s, !x) by {
                    assert(says(made.formal(), p));
                    let q = *p->Not_0;
                    assert(says(inner.formal(), q));
                    assert(says(settled.formal(), q));
                    lemma_not_tells(w, *q->Settle_0, s, x);
                }
            }
        }
        r
    }

    /// Every event, or none.
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope| #[trigger] true_when(w, r, s, is),
    )]
    pub fn literal(&self, is: bool, at: ByteSpan) -> Predicate {
        let truth = if is { Truth::True } else { Truth::False };
        let made = Predicate::literal(truth);
        let r = self.at(made, at);
        proof! {
            assert forall|w: World, s: Scope| #[trigger] true_when(w, r, s, is) by {
                assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, s, is) by {
                    assert(says(made.formal(), p));
                    lemma_literal_tells(w, truth, s);
                }
            }
        }
        r
    }

    /// Whether a term has a value.
    #[verus_spec(r =>
        ensures
            forall|w: World, s: Scope, v: Value| #[trigger] worth(w, of, s, v) ==> true_when(w, r, s, there(v)),
    )]
    pub fn present(&self, of: Term, at: ByteSpan) -> Predicate {
        let made = Predicate::present(of);
        let r = self.at(made, at);
        proof! {
            assert forall|w: World, s: Scope, v: Value| #[trigger] worth(w, of, s, v) implies true_when(w, r, s, there(v)) by {
                assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, s, there(v)) by {
                    assert(says(made.formal(), p));
                    lemma_present_tells(w, p->Present_0, s, v);
                }
            }
        }
        r
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_reason_is_the_profiles() {
        let of = super::super::profile().unwrap();
        assert_eq!(because("double_star"), of.unknown("double_star").reason);
        assert!(because("double_star").contains("`**`"));
    }

    #[test]
    fn the_text_of_a_place_is_the_querys() {
        assert_eq!(source("@a:é b", ByteSpan::new(3, 5)), "é");
        assert_eq!(source("@a:é b", ByteSpan::new(0, 7)), "@a:é b");
        // A place that no parser gives: past the end, or inside a character.
        assert_eq!(source("@a:é b", ByteSpan::new(3, 9)), "");
        assert_eq!(source("@a:é b", ByteSpan::new(4, 5)), "");
    }
}
