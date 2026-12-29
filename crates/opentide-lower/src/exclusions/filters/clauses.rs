//! The clauses of a filter that deploy sends, each as a test of an event.
//!
//! What they mean is `meaning`. What is proved: a clause is made into a predicate
//! exactly when it is one that deploy sends, and that predicate is true of the
//! events that meet it.
//!
//! Verus: proved in #5252

use opentide_core::json::Json as Filter;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::admits;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{Piece, fold, glob, int_text};
use opentide_semantics::unicode::Mapping;
#[cfg(verus_keep_ghost)]
use opentide_semantics::unicode::{one_to_one, simple_fold, unicode_lower};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, column, listed, one};
#[cfg(verus_keep_ghost)]
use vstd::float::FloatBitsProperties;
use vstd::prelude::*;

use opentide_mir::spelled;

#[cfg(verus_keep_ghost)]
use super::meaning::{self, Asked, Leaf};
use crate::called::in_full_lower_case;
#[cfg(verus_keep_ghost)]
use crate::called::lemma_one_again;
use crate::eql::value::{Literal, Reading, decimal, java_double, unread, written};
use crate::esql::value::{Ty, stored};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Choice, Op, Predicate, Term, Unknown};
use crate::glob::{self, Mark};
#[cfg(verus_keep_ghost)]
use crate::glob::{Part as Shape, is_like, part, parts, shape};
use crate::index::{Val, any_of, element, equal, some_is, test};
#[cfg(verus_keep_ghost)]
use crate::index::{each_is, lemma_either};
#[cfg(verus_keep_ghost)]
use crate::indexed::{
    Stands, Written, all_stand, beside, boolean_in, is_literal, itself, some_value, stands, text_of,
};
#[cfg(verus_keep_ghost)]
use crate::kuery::meaning::{
    column_of, constant, kind, like_word, literal_of, never_in_a_word, odd_address, past_all,
    stands_for, whole_word, worded, words_of,
};
use crate::kuery::{self, Mapped, literal, mapped, words};
#[cfg(verus_keep_ghost)]
use crate::lucene::meaning::of_wildcards;
use crate::lucene::{self, is_wildcard, many_digits};
#[cfg(verus_keep_ghost)]
use crate::made::{Reads as _, case_says, op_says, plainly, says, says_term};
use crate::texts::number::{Cutting, cut, is_past, past_whole};
#[cfg(verus_keep_ghost)]
use crate::texts::number::{lemma_past_bits_is_past, lemma_past_is_written};
#[cfg(verus_keep_ghost)]
use crate::told::{
    alike, each_worth, gives, lemma_all_tells, lemma_box_of, lemma_box_of_event,
    lemma_literal_tells, lemma_one_of_tells, lemma_plain_gives, lemma_tests_tell, lemma_text_worth,
    of_event, one_meets, says_so, second, tells, true_when, worth,
};
use crate::words::{Case, Truth};

/// Reads the clauses of a filter.
#[verus_verify]
pub(super) struct Clauses {
    /// Whether the query is one of Lucene, whose open values these share.
    pub(super) lucene: bool,
    /// Whether every index holds documents of ECS.
    pub(super) ecs: bool,
}

#[verus_verify]
impl Clauses {
    /// A clause; `None` where deploy writes no such one, or nests more `bool`s than
    /// `depth`.
    #[verus_spec(r =>
        ensures
            r is Some == meaning::sent_within(*of, depth as nat),
            r matches Some(p) ==> forall|w: World, at: Scope|
                #![trigger asked_of(w, self.lucene, self.ecs, at.row)]
                admits(w.module, w.env) ==> true_when(w, p, at, meaning::holds(asked_of(w, self.lucene, self.ecs, at.row), *of)),
        decreases depth, 0nat,
    )]
    #[expect(
        clippy::too_many_lines,
        reason = "the proof of each shape stands with it"
    )]
    pub(super) fn clause(&self, of: &Filter, depth: usize) -> Option<Predicate> {
        let (name, body) = only(of)?;
        if kuery::same(name, "bool") {
            proof! {
                reveal_strlit("bool");
                reveal_strlit("term");
                reveal_strlit("wildcard");
                assert("bool"@[0] != "term"@[0]);
                assert("bool"@.len() != "wildcard"@.len());
                assert(meaning::leaf_of(*of) is None);
            }
            let members = members(body)?;
            if members.len() == 1 && kuery::same(members[0].0, "filter") {
                let Filter::Array(all) = members[0].1 else {
                    proof! { lemma_not_a_bool(*of); }
                    return None;
                };
                if depth == 0 {
                    return None;
                }
                proof! { assert(meaning::filter_of(*of) == Some(all@)); }
                let made = self.each(all, depth - 1);
                proof! {
                    assert(meaning::sent_within(*of, depth as nat) == (forall|i: int| 0 <= i < all@.len() ==> meaning::sent_within(#[trigger] all@[i], (depth - 1) as nat))) by {
                        if meaning::sent_within(*of, depth as nat) {
                            assert forall|i: int| 0 <= i < all@.len() implies meaning::sent_within(#[trigger] all@[i], (depth - 1) as nat) by {
                                assert(meaning::sent_within(meaning::filter_of(*of)->0[i], (depth - 1) as nat));
                            }
                        }
                        if forall|i: int| 0 <= i < all@.len() ==> meaning::sent_within(#[trigger] all@[i], (depth - 1) as nat) {
                            assert forall|i: int| 0 <= i < all@.len() implies meaning::sent_within(#[trigger] meaning::filter_of(*of)->0[i], (depth - 1) as nat) by {
                                assert(meaning::sent_within(all@[i], (depth - 1) as nat));
                            }
                        }
                    }
                }
                let mut made = made?;
                proof_decl! { let ghost given = made@; }
                let r = if made.len() == 1 {
                    made.pop()?
                } else if made.is_empty() {
                    Predicate::literal(Truth::True)
                } else {
                    Predicate::all(made)
                };
                proof! {
                    assert forall|w: World, at: Scope|
                        #![trigger asked_of(w, self.lucene, self.ecs, at.row)]
                        admits(w.module, w.env) implies true_when(w, r, at, meaning::holds(asked_of(w, self.lucene, self.ecs, at.row), *of)) by {
                        let q = asked_of(w, self.lucene, self.ecs, at.row);
                        let hold = Seq::new(all@.len(), |i: int| meaning::holds(q, all@[i]));
                        assert forall|i: int| 0 <= i < given.len() implies true_when(w, #[trigger] given[i], at, hold[i]) by {
                        }
                        meaning::lemma_filter(q, *of);
                        assert(meaning::holds(q, *of) == forall|i: int| 0 <= i < hold.len() ==> hold[i]) by {
                            if meaning::holds(q, *of) {
                                assert forall|i: int| 0 <= i < hold.len() implies hold[i] by {
                                    assert(meaning::holds(q, meaning::filter_of(*of)->0[i]));
                                }
                            }
                            if forall|i: int| 0 <= i < hold.len() ==> hold[i] {
                                assert forall|i: int| 0 <= i < all@.len() implies meaning::holds(q, #[trigger] meaning::filter_of(*of)->0[i]) by {
                                    assert(hold[i]);
                                }
                            }
                        }
                        lemma_every(w, r, given, at, hold);
                    }
                }
                Some(r)
            } else if members.len() == 2
                && kuery::same(members[0].0, "should")
                && kuery::same(members[1].0, "minimum_should_match")
                && is_one(members[1].1)
            {
                let Filter::Array(any) = members[0].1 else {
                    proof! { lemma_not_a_bool(*of); }
                    return None;
                };
                if depth == 0 {
                    proof! { lemma_not_a_bool(*of); }
                    return None;
                }
                proof! {
                    reveal_strlit("filter");
                    reveal_strlit("should");
                    assert("filter"@[0] != "should"@[0]);
                    assert(meaning::filter_of(*of) is None);
                    assert(meaning::should_of(*of) == Some(any@));
                }
                let made = self.each(any, depth - 1);
                proof! {
                    assert(meaning::sent_within(*of, depth as nat) == (forall|i: int| 0 <= i < any@.len() ==> meaning::sent_within(#[trigger] any@[i], (depth - 1) as nat))) by {
                        if meaning::sent_within(*of, depth as nat) {
                            assert forall|i: int| 0 <= i < any@.len() implies meaning::sent_within(#[trigger] any@[i], (depth - 1) as nat) by {
                                assert(meaning::sent_within(meaning::should_of(*of)->0[i], (depth - 1) as nat));
                            }
                        }
                        if forall|i: int| 0 <= i < any@.len() ==> meaning::sent_within(#[trigger] any@[i], (depth - 1) as nat) {
                            assert forall|i: int| 0 <= i < any@.len() implies meaning::sent_within(#[trigger] meaning::should_of(*of)->0[i], (depth - 1) as nat) by {
                                assert(meaning::sent_within(any@[i], (depth - 1) as nat));
                            }
                        }
                    }
                }
                let made = made?;
                proof_decl! { let ghost given = made@; }
                // An empty `should` leaves no document out.
                let r = if made.is_empty() {
                    Predicate::literal(Truth::True)
                } else {
                    any_of(made)
                };
                proof! {
                    assert forall|w: World, at: Scope|
                        #![trigger asked_of(w, self.lucene, self.ecs, at.row)]
                        admits(w.module, w.env) implies true_when(w, r, at, meaning::holds(asked_of(w, self.lucene, self.ecs, at.row), *of)) by {
                        let q = asked_of(w, self.lucene, self.ecs, at.row);
                        let hold = Seq::new(any@.len(), |i: int| meaning::holds(q, any@[i]));
                        assert forall|i: int| 0 <= i < given.len() implies true_when(w, #[trigger] given[i], at, hold[i]) by {
                        }
                        meaning::lemma_should(q, *of);
                        if any@.len() == 0 {
                            assert(meaning::holds(q, *of));
                            assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, at, true) by {
                                lemma_literal_tells(w, Truth::True, at);
                            }
                        } else {
                            assert(meaning::holds(q, *of) == exists|i: int| 0 <= i < hold.len() && hold[i]) by {
                                if meaning::holds(q, *of) {
                                    let i = choose|i: int| 0 <= i < any@.len() && meaning::holds(q, #[trigger] meaning::should_of(*of)->0[i]);
                                    assert(hold[i]);
                                }
                                if exists|i: int| 0 <= i < hold.len() && hold[i] {
                                    let i = choose|i: int| 0 <= i < hold.len() && hold[i];
                                    assert(meaning::holds(q, meaning::should_of(*of)->0[i]));
                                }
                            }
                            assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, at, exists|i: int| 0 <= i < hold.len() && hold[i]) by {
                                lemma_one_of_tells(w, p, given, at, hold);
                            }
                        }
                    }
                }
                Some(r)
            } else {
                proof! { lemma_not_a_bool(*of); }
                None
            }
        } else {
            let r = self.leaf(name, body);
            proof! {
                assert(meaning::filter_of(*of) is None);
                assert(meaning::should_of(*of) is None);
                assert(meaning::leaf_of(*of) == leaf_named(name@, *body));
                if r is Some {
                    let p = r->0;
                    assert forall|w: World, at: Scope|
                        #![trigger asked_of(w, self.lucene, self.ecs, at.row)]
                        admits(w.module, w.env) implies true_when(w, p, at, meaning::holds(asked_of(w, self.lucene, self.ecs, at.row), *of)) by {
                        meaning::lemma_leaf(asked_of(w, self.lucene, self.ecs, at.row), *of);
                    }
                }
            }
            r
        }
    }

    /// Each clause of a `bool`.
    #[verus_spec(r =>
        ensures
            r is Some == (forall|i: int| 0 <= i < all@.len() ==> meaning::sent_within(#[trigger] all@[i], depth as nat)),
            r matches Some(made) ==> {
                &&& made@.len() == all@.len()
                &&& forall|i: int, w: World, at: Scope|
                    #![trigger made@[i], asked_of(w, self.lucene, self.ecs, at.row)]
                    0 <= i < made@.len() && admits(w.module, w.env) ==> true_when(w, made@[i], at, meaning::holds(asked_of(w, self.lucene, self.ecs, at.row), all@[i]))
            },
        decreases depth, 1nat,
    )]
    fn each(&self, all: &[Filter], depth: usize) -> Option<Vec<Predicate>> {
        let mut made: Vec<Predicate> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= all.len(),
                made@.len() == i,
                forall|k: int| 0 <= k < i ==> meaning::sent_within(#[trigger] all@[k], depth as nat),
                forall|k: int, w: World, at: Scope|
                    #![trigger made@[k], asked_of(w, self.lucene, self.ecs, at.row)]
                    0 <= k < i && admits(w.module, w.env) ==> true_when(w, made@[k], at, meaning::holds(asked_of(w, self.lucene, self.ecs, at.row), all@[k])),
            decreases all.len() - i
        ))]
        while i < all.len() {
            let one = self.clause(&all[i], depth);
            let one = one?;
            made.push(one);
            i += 1;
        }
        Some(made)
    }

    /// A `term` or a `wildcard` clause of one field, which `name` says it is.
    #[verus_spec(r =>
        ensures
            r is Some == (leaf_named(name@, *body) matches Some(leaf) && meaning::value_sent(leaf)),
            r matches Some(p) ==> forall|w: World, at: Scope|
                #![trigger asked_of(w, self.lucene, self.ecs, at.row)]
                admits(w.module, w.env) ==> true_when(w, p, at, meaning::leaf_holds(asked_of(w, self.lucene, self.ecs, at.row), leaf_named(name@, *body)->0)),
    )]
    fn leaf(&self, name: &str, body: &Filter) -> Option<Predicate> {
        let wild = kuery::same(name, "wildcard");
        if !wild && !kuery::same(name, "term") {
            return None;
        }
        proof! {
            reveal_strlit("term");
            reveal_strlit("wildcard");
            assert("term"@.len() != "wildcard"@.len());
            assert(leaf_named(name@, *body) == meaning::body_of(wild, *body));
        }
        let (field, asked) = only(body)?;
        let asked = members(asked)?;
        let (value, caseless) = if asked.len() == 1 && kuery::same(asked[0].0, "value") {
            (asked[0].1, false)
        } else if asked.len() == 2
            && kuery::same(asked[0].0, "value")
            && kuery::same(asked[1].0, "case_insensitive")
        {
            let Filter::Bool(is) = asked[1].1 else {
                return None;
            };
            (asked[0].1, *is)
        } else {
            return None;
        };
        proof! {
            assert(meaning::body_of(wild, *body) == Some(Leaf { wild, field: field@, value: *value, caseless }));
        }
        if wild {
            self.wildcard(field, value, caseless)
        } else if is_scalar(value) {
            Some(self.term(field, value, caseless))
        } else {
            None
        }
    }

    /// The value that a clause asks of, and how it is mapped.
    #[verus_spec(r =>
        ensures
            r.1 == kind(name@, self.ecs),
            plainly(r.0.formal()),
            forall|w: World, at: Scope|
                #![trigger worth(w, r.0, at, value_of(at.row, name@))]
                worth(w, r.0, at, value_of(at.row, name@)),
    )]
    fn field(&self, name: &str) -> (Term, Mapped) {
        let column = if kuery::same(name, "@timestamp") {
            "$time".to_owned()
        } else {
            stored(name)
        };
        let of = Term::field(&column, None);
        let is = mapped(name, self.ecs);
        proof! {
            assert forall|w: World, at: Scope|
                #![trigger worth(w, of, at, value_of(at.row, name@))]
                worth(w, of, at, value_of(at.row, name@)) by {
                assert forall|x: means::Term| #[trigger] says_term(of.formal(), x) implies gives(w, x, at, value_of(at.row, name@)) by {
                    lemma_plain_gives(w, x, at, value_of(at.row, name@));
                }
            }
        }
        (of, is)
    }

    /// The index says whether the field keeps its values whole, as `kept` has it, or
    /// is cut into words, as `cut` has it.
    #[verus_spec(r =>
        ensures
            forall|w: World, at: Scope, one: bool, other: bool|
                #![trigger true_when(w, kept, at, one), true_when(w, cut, at, other)]
                true_when(w, kept, at, one) && true_when(w, cut, at, other) ==> true_when(w, r, at, if second(w.env, meaning::mapping_of(asked_of(w, self.lucene, self.ecs, at.row), field@)) { other } else { one }),
    )]
    fn either(&self, field: &str, kept: Predicate, cut: Predicate) -> Predicate {
        let why: Unknown = if self.lucene {
            lucene::unknown(opentide_lucene::Dialect::Elastic, "mapping", field)
        } else {
            kuery::unknown("mapping", field)
        };
        let r = Predicate::open(&why, kept, cut);
        proof! {
            assert forall|w: World, at: Scope, one: bool, other: bool|
                #![trigger true_when(w, kept, at, one), true_when(w, cut, at, other)]
                true_when(w, kept, at, one) && true_when(w, cut, at, other) implies true_when(w, r, at, if second(w.env, meaning::mapping_of(asked_of(w, self.lucene, self.ecs, at.row), field@)) { other } else { one }) by {
                assert(why.name() == meaning::mapping_of(asked_of(w, self.lucene, self.ecs, at.row), field@));
                lemma_either(w, r, at, why, kept, cut, one, other);
            }
        }
        r
    }

    /// `term`: the field has the value.
    #[verus_spec(r =>
        requires
            is_scalar_spec(*value),
        ensures
            forall|w: World, at: Scope|
                #![trigger asked_of(w, self.lucene, self.ecs, at.row)]
                admits(w.module, w.env) ==> true_when(w, r, at, meaning::leaf_holds(asked_of(w, self.lucene, self.ecs, at.row), Leaf { wild: false, field: field@, value: *value, caseless })),
    )]
    fn term(&self, field: &str, value: &Filter, caseless: bool) -> Predicate {
        let (of, is) = self.field(field);
        let text = text_of_value(value);
        proof_decl! { let ghost leaf = Leaf { wild: false, field: field@, value: *value, caseless }; }
        let r = match is {
            // The event has no column for it, so the index is told its name.
            Mapped::Other => of_the_event("term", field, &text),
            Mapped::Words => token(&of, &text, caseless, false, &text),
            Mapped::Rounded => asked("term", &of, &text),
            Mapped::Value(Ty::Text, words) => {
                // A `constant_keyword` field takes a `*` as a wildcard.
                if words && !is_wildcard(field) && kuery::has_char(&text, '*') {
                    asked("term", &of, &text)
                } else {
                    same(&of, &text, caseless)
                }
            }
            Mapped::Value(ty, _) => typed_term(&of, ty, value, &text, caseless),
            Mapped::Unknown => {
                let kept = any_term(&of, value, &text, caseless);
                let cut = token(&of, &text, caseless, false, &text);
                proof_decl! { let ghost (one, other) = (kept, cut); }
                let r = self.either(field, kept, cut);
                proof! {
                    assert forall|w: World, at: Scope|
                        #![trigger asked_of(w, self.lucene, self.ecs, at.row)]
                        admits(w.module, w.env) implies true_when(w, r, at, meaning::leaf_holds(asked_of(w, self.lucene, self.ecs, at.row), leaf)) by {
                        let q = asked_of(w, self.lucene, self.ecs, at.row);
                        let v = value_of(at.row, field@);
                        assert(worth(w, of, at, v));
                        let a = meaning::any_term(q, v, *value, caseless);
                        let b = meaning_token(w, v, text@, caseless, false, text@);
                        assert(true_when(w, one, at, a));
                        assert(true_when(w, other, at, b));
                        assert(column_of(field@) == column_of(leaf.field));
                        assert(meaning::leaf_holds(q, leaf) == if second(w.env, meaning::mapping_of(q, field@)) { b } else { a });
                    }
                }
                r
            }
        };
        proof! {
            assert forall|w: World, at: Scope|
                #![trigger asked_of(w, self.lucene, self.ecs, at.row)]
                admits(w.module, w.env) implies true_when(w, r, at, meaning::leaf_holds(asked_of(w, self.lucene, self.ecs, at.row), leaf)) by {
                let q = asked_of(w, self.lucene, self.ecs, at.row);
                let v = value_of(at.row, field@);
                let holds = meaning::leaf_holds(q, leaf);
                assert(worth(w, of, at, v));
                assert(column_of(field@) == column_of(leaf.field));
                match is {
                    Mapped::Other => {
                        assert(holds == says_of_event(w, "term"@, at.row, field@, text@));
                    }
                    Mapped::Words => {
                        assert(holds == meaning_token(w, v, text@, caseless, false, text@));
                    }
                    Mapped::Rounded => {
                        assert(holds == says_so(w.env, "term"@, seq![v, Value::Str(text@)]));
                    }
                    Mapped::Value(Ty::Text, words) => {
                        if constant(field@, is) && text@.contains('*') {
                            assert(holds == says_so(w.env, "term"@, seq![v, Value::Str(text@)]));
                        } else {
                            assert(holds == meaning_same(w, v, text@, caseless));
                        }
                    }
                    Mapped::Value(ty, _) => {
                        assert(holds == meaning::typed_term(q, v, ty, *value, caseless));
                    }
                    Mapped::Unknown => {}
                }
            }
        }
        r
    }

    /// `wildcard`: the field has a value like the pattern.
    #[verus_spec(r =>
        ensures
            r is Some == (*value matches Filter::Str(text) && !meaning::has_mark(text@)),
            r matches Some(p) ==> forall|w: World, at: Scope|
                #![trigger asked_of(w, self.lucene, self.ecs, at.row)]
                admits(w.module, w.env) ==> true_when(w, p, at, meaning::leaf_holds(asked_of(w, self.lucene, self.ecs, at.row), Leaf { wild: true, field: field@, value: *value, caseless })),
    )]
    fn wildcard(&self, field: &str, value: &Filter, caseless: bool) -> Option<Predicate> {
        let Filter::Str(pattern) = value else {
            return None;
        };
        let marks = marks(pattern);
        proof! { lemma_has_mark(pattern@, marks@); }
        if has_one(&marks) {
            return None;
        }
        let (of, is) = self.field(field);
        let texts = pieces(&marks);
        proof_decl! { let ghost leaf = Leaf { wild: true, field: field@, value: *value, caseless }; }
        let r = match is {
            Mapped::Other => of_the_event("wildcard", field, pattern),
            Mapped::Words => token_like(&of, &texts, pattern, caseless),
            Mapped::Unknown => {
                let kept = whole_like(&of, &marks, pattern, caseless);
                let cut = token_like(&of, &texts, pattern, caseless);
                proof_decl! { let ghost (one, other) = (kept, cut); }
                let r = self.either(field, kept, cut);
                proof! {
                    assert forall|w: World, at: Scope|
                        #![trigger asked_of(w, self.lucene, self.ecs, at.row)]
                        admits(w.module, w.env) implies true_when(w, r, at, meaning::leaf_holds(asked_of(w, self.lucene, self.ecs, at.row), leaf)) by {
                        let q = asked_of(w, self.lucene, self.ecs, at.row);
                        let v = value_of(at.row, field@);
                        assert(worth(w, of, at, v));
                        let a = meaning::whole_like(v, pattern@, caseless);
                        let b = meaning_token_like(w, v, pattern@, caseless);
                        assert(true_when(w, one, at, a));
                        assert(true_when(w, other, at, b));
                        assert(column_of(field@) == column_of(leaf.field));
                        assert(text_of(meaning::written(*value)) == pattern@);
                        assert(meaning::leaf_holds(q, leaf) == if second(w.env, meaning::mapping_of(q, field@)) { b } else { a });
                    }
                }
                r
            }
            Mapped::Value(Ty::Text, words) => {
                let ecs_wildcard = is_wildcard(field);
                if words && !ecs_wildcard && caseless {
                    lowered_like(&of, pattern)
                } else if ecs_wildcard && dangles(pattern) {
                    asked("wildcard", &of, pattern)
                } else {
                    whole_like(&of, &marks, pattern, caseless)
                }
            }
            // Only a text field takes a pattern.
            Mapped::Value(..) | Mapped::Rounded => asked("wildcard", &of, pattern),
        };
        proof! {
            assert forall|w: World, at: Scope|
                #![trigger asked_of(w, self.lucene, self.ecs, at.row)]
                admits(w.module, w.env) implies true_when(w, r, at, meaning::leaf_holds(asked_of(w, self.lucene, self.ecs, at.row), leaf)) by {
                let q = asked_of(w, self.lucene, self.ecs, at.row);
                let v = value_of(at.row, field@);
                assert(worth(w, of, at, v));
                assert(column_of(field@) == column_of(leaf.field));
                assert(text_of(meaning::written(*value)) == pattern@);
                lemma_one_again(column(Value::Map(at.row), column_of(field@)));
                let holds = meaning::leaf_holds(q, leaf);
                match is {
                    Mapped::Other => {
                        assert(holds == says_of_event(w, "wildcard"@, at.row, field@, pattern@));
                    }
                    Mapped::Words => {
                        assert(holds == meaning_token_like(w, v, pattern@, caseless));
                    }
                    Mapped::Value(Ty::Text, words) => {
                        if constant(field@, is) && caseless {
                            assert(holds == meaning::lowered_like(v, pattern@));
                        } else if of_wildcards(field@) && meaning::dangling(pattern@) {
                            assert(holds == says_so(w.env, "wildcard"@, seq![v, Value::Str(pattern@)]));
                        } else {
                            assert(holds == meaning::whole_like(v, pattern@, caseless));
                        }
                    }
                    Mapped::Value(..) | Mapped::Rounded => {
                        assert(holds == says_so(w.env, "wildcard"@, seq![v, Value::Str(pattern@)]));
                    }
                    Mapped::Unknown => {}
                }
            }
        }
        Some(r)
    }
}

/// The members of an object, in their order.
#[verus_spec(r =>
    ensures
        match r {
            Some(all) => *of matches Filter::Object(m) && all@.len() == m@.len() && forall|i: int|
                0 <= i < all@.len() ==> (#[trigger] all@[i]).0@ == m@[i].0@ && *all@[i].1 == m@[i].1,
            None => !(*of is Object),
        },
)]
fn members(of: &Filter) -> Option<Vec<(&str, &Filter)>> {
    let Filter::Object(object) = of else {
        return None;
    };
    let count = object.count();
    let mut all: Vec<(&str, &Filter)> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            count == object@.len(),
            i <= count,
            all@.len() == i,
            forall|k: int| 0 <= k < i ==> (#[trigger] all@[k]).0@ == object@[k].0@ && *all@[k].1 == object@[k].1,
        decreases count - i
    ))]
    while i < count {
        let (name, one) = object.member_at(i)?;
        all.push((name.as_str(), one));
        i += 1;
    }
    Some(all)
}

/// The one member of an object.
#[verus_spec(r =>
    ensures
        match r {
            Some((name, one)) => *of matches Filter::Object(m) && m@.len() == 1 && m@[0].0@ == name@ && *one == m@[0].1,
            None => !(*of matches Filter::Object(m) && m@.len() == 1),
        },
)]
fn only(of: &Filter) -> Option<(&str, &Filter)> {
    let Filter::Object(object) = of else {
        return None;
    };
    if object.count() != 1 {
        return None;
    }
    let (name, one) = object.member_at(0)?;
    Some((name.as_str(), one))
}

/// Whether a value is the number 1, as `minimum_should_match` is written.
#[verus_spec(r =>
    ensures
        r == (*of matches Filter::Int(n) && n == 1),
)]
fn is_one(of: &Filter) -> bool {
    matches!(of, Filter::Int(1))
}

/// Whether a value is one that a `term` is sent with.
#[verus_spec(r =>
    ensures
        r == is_scalar_spec(*of),
)]
fn is_scalar(of: &Filter) -> bool {
    matches!(
        of,
        Filter::Str(_) | Filter::Bool(_) | Filter::Int(_) | Filter::UInt(_) | Filter::Float(_)
    )
}

/// The text of a value, as Elasticsearch reads it in a field of texts.
#[verus_spec(r =>
    requires
        is_scalar_spec(*value),
    ensures
        r@ == text_of(meaning::written(*value)),
)]
fn text_of_value(value: &Filter) -> String {
    match value {
        Filter::Str(text) => text.clone(),
        Filter::Bool(true) => "true".to_owned(),
        Filter::Bool(false) => "false".to_owned(),
        Filter::Int(n) => written(*n),
        Filter::UInt(n) => {
            let mut out = String::new();
            decimal(*n, &mut out);
            proof! { assert(out@ =~= text_of(meaning::written(*value))); }
            out
        }
        Filter::Float(x) => real_text(*x),
        Filter::Null | Filter::Array(_) | Filter::Object(_) => String::new(),
    }
}

/// The text of a number that is not a whole one, as Java's `Double.toString` writes
/// it (JDK 19 and later), which is what Elasticsearch compares.
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r@ == meaning::real_text(x.to_bits_spec()),
)]
fn real_text(x: f64) -> String {
    java_double(x)
}

/// What the index is asked of a value beside a text, under the name of the query.
#[verus_spec(r =>
    requires
        plainly(of.formal()),
    ensures
        forall|w: World, at: Scope, v: Value|
            admits(w.module, w.env) && #[trigger] worth(w, *of, at, v) ==> true_when(w, r, at, says_so(w.env, name@, seq![v, Value::Str(says_text@)])),
)]
fn asked(name: &str, of: &Term, says_text: &str) -> Predicate {
    let (own, written_text) = (of.again(), Term::text(says_text));
    proof_decl! { let ghost args = seq![own, written_text]; }
    let r = kuery::boxed(name, vec![own, written_text]);
    proof! {
        assert forall|w: World, at: Scope, v: Value|
            admits(w.module, w.env) && #[trigger] worth(w, *of, at, v) implies true_when(w, r, at, says_so(w.env, name@, seq![v, Value::Str(says_text@)])) by {
            assert(worth(w, own, at, v));
            lemma_text_worth(w, written_text, at, says_text@);
            assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, at, says_so(w.env, name@, seq![v, Value::Str(says_text@)])) by {
                lemma_box_of(w, at, p, name@, args, seq![v, Value::Str(says_text@)]);
            }
        }
    }
    r
}

/// What the index is asked of the event beside the name of a field and a text.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope|
            #![trigger says_of_event(w, name@, at.row, field@, text@)]
            admits(w.module, w.env) ==> true_when(w, r, at, says_of_event(w, name@, at.row, field@, text@)),
)]
fn of_the_event(name: &str, field: &str, text: &str) -> Predicate {
    let (named, asked) = (Term::text(field), Term::text(text));
    proof_decl! { let ghost args = seq![named, asked]; }
    let r = kuery::boxed_of_event(name, vec![named, asked]);
    proof! {
        assert forall|w: World, at: Scope|
            #![trigger says_of_event(w, name@, at.row, field@, text@)]
            admits(w.module, w.env) implies true_when(w, r, at, says_of_event(w, name@, at.row, field@, text@)) by {
            let values = seq![Value::Str(field@), Value::Str(text@)];
            lemma_text_worth(w, named, at, field@);
            lemma_text_worth(w, asked, at, text@);
            assert(each_worth(w, args, at, values));
            assert(of_event(at.row, values) =~= seq![kuery::meaning::event(at.row), Value::Str(field@), Value::Str(text@)]);
        }
    }
    r
}

/// Whether a value of the field is the text, A to Z as a to z where case is
/// ignored.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, v: Value| #[trigger] worth(w, *of, at, v) ==> true_when(w, r, at, meaning_same(w, v, text@, caseless)),
)]
fn same(of: &Term, text: &str, caseless: bool) -> Predicate {
    let case = if caseless {
        Some(Choice::of(Case::Ascii))
    } else {
        None
    };
    let op = Op::Eq(case);
    let (own, value) = (of.again(), Term::text(text));
    proof_decl! { let ghost given = seq![value]; }
    let r = test(own, op, vec![value]);
    proof! {
        assert forall|w: World, at: Scope, v: Value| #[trigger] worth(w, *of, at, v) implies true_when(w, r, at, meaning_same(w, v, text@, caseless)) by {
            assert(worth(w, own, at, v));
            lemma_text_worth(w, value, at, text@);
            assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, at, meaning_same(w, v, text@, caseless)) by {
                Case::Ascii.lemma_reads();
                lemma_tests_tell(w, p, own, op, given, at, v, seq![Value::Str(text@)]);
            }
        }
    }
    r
}

/// Whether a value of the field is `true`, or `false`.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, v: Value| #[trigger] worth(w, *of, at, v) ==> true_when(w, r, at, one_meets(w.env, w.module.tokenizers, means::Op::Eq, opentide_semantics::words::Case::Exact, v, seq![Value::Bool(is)])),
)]
fn same_boolean(of: &Term, is: bool) -> Predicate {
    let op = Op::Eq(None);
    let (own, value) = (of.again(), Literal::Bool(is).term());
    proof_decl! { let ghost given = seq![value]; }
    let r = test(own, op, vec![value]);
    proof! {
        assert forall|w: World, at: Scope, v: Value| #[trigger] worth(w, *of, at, v) implies true_when(w, r, at, one_meets(w.env, w.module.tokenizers, means::Op::Eq, opentide_semantics::words::Case::Exact, v, seq![Value::Bool(is)])) by {
            assert(worth(w, own, at, v));
            assert(worth(w, value, at, Value::Bool(is)));
            assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, at, one_meets(w.env, w.module.tokenizers, means::Op::Eq, opentide_semantics::words::Case::Exact, v, seq![Value::Bool(is)])) by {
                lemma_tests_tell(w, p, own, op, given, at, v, seq![Value::Bool(is)]);
            }
        }
    }
    r
}

/// Whether a text could be a token's: not too long, and no capital letter, but for
/// one from A to Z where case is ignored.
#[verus_spec(r =>
    ensures
        r == meaning::in_token_case(text@, caseless),
)]
fn in_token_case(text: &str, caseless: bool) -> bool {
    let all = spelled::characters(text);
    if all.len() > 255 {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= all@.len(),
            all@ == text@,
            text@.len() <= 255,
            forall|k: int| 0 <= k < i ==> one_to_one(Mapping::Lower, #[trigger] text@[k]) == text@[k] || caseless && text@[k] as u32 <= 0x7f,
        decreases all@.len() - i
    ))]
    while i < all.len() {
        let c = all[i];
        if spelled::mapped(Mapping::Lower, c) != c && !(caseless && c.is_ascii()) {
            proof! { assert(!(one_to_one(Mapping::Lower, text@[i as int]) == text@[i as int] || caseless && text@[i as int] as u32 <= 0x7f)); }
            return false;
        }
        i += 1;
    }
    true
}

/// Whether a text has a letter in lower case that case folding takes for another.
#[verus_spec(r =>
    ensures
        r == meaning::two_formed(text@),
)]
fn two_formed(text: &str) -> bool {
    let all = spelled::characters(text);
    let mut i = 0;
    proof! { reveal(simple_fold); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= all@.len(),
            all@ == text@,
            forall|k: int| 0 <= k < i ==> !(one_to_one(Mapping::Lower, #[trigger] text@[k]) == text@[k] && simple_fold(text@[k]) != text@[k]),
        decreases all@.len() - i
    ))]
    while i < all.len() {
        let c = all[i];
        proof! { reveal(simple_fold); }
        if spelled::mapped(Mapping::Lower, c) == c && spelled::mapped(Mapping::Fold, c) != c {
            proof! { assert(one_to_one(Mapping::Lower, text@[i as int]) == text@[i as int] && simple_fold(text@[i as int]) != text@[i as int]); }
            return true;
        }
        i += 1;
    }
    false
}

/// Whether a token of the field is the text, which the index does not analyze.
#[verus_spec(r =>
    requires
        plainly(of.formal()),
    ensures
        forall|w: World, at: Scope, v: Value|
            #![trigger worth(w, *of, at, v)]
            admits(w.module, w.env) && worth(w, *of, at, v) ==> true_when(w, r, at, meaning_token(w, v, text@, caseless, wild, sent@)),
)]
fn token(of: &Term, text: &str, caseless: bool, wild: bool, sent: &str) -> Predicate {
    if !words::followed(text) {
        let name = if wild { "wildcard" } else { "term" };
        return asked(name, of, sent);
    }
    if !words::whole(text) || !in_token_case(text, caseless) {
        // A token is one word, as it is written.
        return nothing();
    }
    if two_formed(text) {
        let name = if wild { "wildcard" } else { "term" };
        return asked(name, of, sent);
    }
    words::found(of, text, false)
}

/// What holds of no event.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope| #[trigger] true_when(w, r, at, false),
)]
fn nothing() -> Predicate {
    let r = Predicate::literal(Truth::False);
    proof! {
        assert forall|w: World, at: Scope| #[trigger] true_when(w, r, at, false) by {
            lemma_literal_tells(w, Truth::False, at);
        }
    }
    r
}

/// Whether a value is a number past 2 to the 53rd that is not written as a whole
/// one.
#[verus_spec(r =>
    ensures
        r == meaning::past_exact(*value),
)]
fn past_exact(value: &Filter) -> bool {
    match value {
        Filter::Float(x) => past_whole(x.to_bits()),
        _ => false,
    }
}

/// Whether only the index can say what a value is to a field whose type nobody
/// gave.
#[verus_spec(r =>
    requires
        text@ == text_of(meaning::written(*value)),
    ensures
        r == meaning::unsure_of(*value),
)]
fn unsure(value: &Filter, text: &str) -> bool {
    // A module holds no number past 64 signed bits.
    if let Filter::UInt(n) = value {
        return *n > i64::MAX as u64;
    }
    if !matches!(value, Filter::Str(_)) {
        return past_exact(value);
    }
    if kuery::is_left_to_index(text) {
        return true;
    }
    // Past the least of 64 bits, the nearest double is that least one.
    let all = spelled::characters(text);
    proof! {
        if past_all(text@) {
            lemma_past_is_written(text@);
        }
    }
    is_past(text) && !all.is_empty() && all[0] == '-'
}

/// The same with `case_insensitive`, which finds a boolean too.
#[verus_spec(r =>
    requires
        plainly(of.formal()),
    ensures
        forall|w: World, at: Scope, v: Value| #[trigger] worth(w, *of, at, v) ==> true_when(w, r, at, meaning_any_case(w, v, text@)),
)]
fn any_case(of: &Term, text: &str) -> Predicate {
    let kept = same(of, text, true);
    let is = if kuery::same(text, "true") {
        Some(true)
    } else if kuery::same(text, "false") {
        Some(false)
    } else {
        None
    };
    let Some(is) = is else {
        return kept;
    };
    let boolean = same_boolean(of, is);
    proof_decl! { let ghost given = seq![kept, boolean]; }
    let r = any_of(vec![kept, boolean]);
    proof! {
        assert forall|w: World, at: Scope, v: Value| #[trigger] worth(w, *of, at, v) implies true_when(w, r, at, meaning_any_case(w, v, text@)) by {
            let a = meaning_same(w, v, text@, true);
            let b = one_meets(w.env, w.module.tokenizers, means::Op::Eq, opentide_semantics::words::Case::Exact, v, seq![Value::Bool(is)]);
            let hold = seq![a, b];
            assert((exists|i: int| 0 <= i < hold.len() && hold[i]) == (a || b)) by {
                assert(hold[0] == a && hold[1] == b);
            }
            assert(meaning_any_case(w, v, text@) == (a || b));
            assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, at, a || b) by {
                lemma_one_of_tells(w, p, given, at, hold);
            }
        }
    }
    r
}

/// `term` of a field that keeps its values whole and whose type nobody gave.
#[verus_spec(r =>
    requires
        plainly(of.formal()),
        is_scalar_spec(*value),
        text@ == text_of(meaning::written(*value)),
    ensures
        forall|w: World, at: Scope, v: Value, q: Asked|
            #![trigger worth(w, *of, at, v), meaning::any_term(q, v, *value, caseless)]
            admits(w.module, w.env) && q.env == w.env && q.own == w.module.tokenizers && worth(w, *of, at, v) ==> true_when(w, r, at, meaning::any_term(q, v, *value, caseless)),
)]
fn any_term(of: &Term, value: &Filter, text: &str, caseless: bool) -> Predicate {
    if caseless {
        let r = any_case(of, text);
        proof! {
            assert forall|w: World, at: Scope, v: Value, q: Asked|
                #![trigger worth(w, *of, at, v), meaning::any_term(q, v, *value, caseless)]
                q.env == w.env && q.own == w.module.tokenizers && worth(w, *of, at, v) implies true_when(w, r, at, meaning::any_term(q, v, *value, caseless)) by {
                assert(meaning::any_term(q, v, *value, caseless) == meaning_any_case(w, v, text@));
            }
        }
        return r;
    }
    if unsure(value, text) {
        return asked("term", of, text);
    }
    let Some((is, readings)) = literal_for(value, Ty::Unknown) else {
        // Past 64 bits: only the index says.
        return asked("term", of, text);
    };
    proof_decl! { let ghost given = readings@; }
    let own = Val::new(of.again(), Ty::Unknown);
    let r = equal(&own, &is, readings);
    proof! {
        assert forall|w: World, at: Scope, v: Value, q: Asked|
            #![trigger worth(w, *of, at, v), meaning::any_term(q, v, *value, caseless)]
            admits(w.module, w.env) && q.env == w.env && q.own == w.module.tokenizers && worth(w, *of, at, v) implies true_when(w, r, at, meaning::any_term(q, v, *value, caseless)) by {
            let ss = stands_for(is.means(), Ty::Unknown);
            assert(all_stand(given, ss));
            assert(worth(w, own.term, at, v));
        }
    }
    r
}

/// The literal that a value is beside a field of a type, and what it stands for
/// there. `None` for a whole number past 64 bits.
#[verus_spec(r =>
    requires
        is_scalar_spec(*value),
    ensures
        r is None ==> (*value matches Filter::UInt(n) && n > i64::MAX),
        r matches Some(both) ==> both.0.means() == meaning::read_as(*value, ty) && all_stand(both.1@, stands_for(both.0.means(), ty)),
)]
#[expect(clippy::cast_possible_wrap, reason = "it is not past the largest i64")]
fn literal_for(value: &Filter, ty: Ty) -> Option<(Literal, Vec<Reading>)> {
    let is = match value {
        Filter::Str(text) => return Some(literal(text, true, ty)),
        Filter::Bool(is) => Literal::Bool(*is),
        Filter::Int(n) => Literal::Int(*n),
        Filter::UInt(n) => {
            if *n > i64::MAX as u64 {
                return None;
            }
            Literal::Int(*n as i64)
        }
        Filter::Float(x) => Literal::Real(*x, real_text(*x)),
        Filter::Null | Filter::Array(_) | Filter::Object(_) => return None,
    };
    // No number is `true`, and Elasticsearch refuses to look for one.
    let readings =
        if matches!(is, Literal::Bool(_)) && matches!(ty, Ty::Int | Ty::Long | Ty::Double) {
            let all = vec![unread()];
            proof! {
                reveal(stands);
                assert(all_stand(all@, seq![Stands::Unread]));
            }
            all
        } else {
            is.beside(ty)
        };
    Some((is, readings))
}

/// Whether one of some readings is one that only the index has: a time from now,
/// a time that no module can write, or something nothing here reads.
#[verus_spec(r =>
    ensures
        forall|ss: Seq<Stands>| #[trigger] all_stand(all@, ss) ==> r == exists|i: int| 0 <= i < ss.len() && ((#[trigger] ss[i]) is Unread || ss[i] is Moment || ss[i] is Beyond),
)]
fn only_the_index(all: &[Reading]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= all.len(),
            forall|k: int| 0 <= k < i ==> !((#[trigger] all@[k]) is Unread) && !(all@[k] is Moment) && !(all@[k] is Beyond),
        decreases all.len() - i
    ))]
    while i < all.len() {
        if matches!(
            all[i],
            Reading::Unread | Reading::Moment(_) | Reading::Beyond(_)
        ) {
            proof! {
                reveal(stands);
                assert forall|ss: Seq<Stands>| #[trigger] all_stand(all@, ss) implies exists|k: int| 0 <= k < ss.len() && ((#[trigger] ss[k]) is Unread || ss[k] is Moment || ss[k] is Beyond) by {
                    assert(stands(all@[i as int], ss[i as int]));
                }
            }
            return true;
        }
        i += 1;
    }
    proof! {
        reveal(stands);
        assert forall|ss: Seq<Stands>| #[trigger] all_stand(all@, ss) implies !exists|k: int| 0 <= k < ss.len() && ((#[trigger] ss[k]) is Unread || ss[k] is Moment || ss[k] is Beyond) by {
            assert forall|k: int| 0 <= k < ss.len() implies !((#[trigger] ss[k]) is Unread || ss[k] is Moment || ss[k] is Beyond) by {
                assert(stands(all@[k], ss[k]));
            }
        }
    }
    false
}

/// `term` of a field of numbers, dates, booleans, addresses or versions, which
/// reads the value as one of its own.
#[verus_spec(r =>
    requires
        plainly(of.formal()),
        is_scalar_spec(*value),
        text@ == text_of(meaning::written(*value)),
    ensures
        forall|w: World, at: Scope, v: Value, q: Asked|
            #![trigger worth(w, *of, at, v), meaning::typed_term(q, v, ty, *value, caseless)]
            admits(w.module, w.env) && q.env == w.env && q.own == w.module.tokenizers && worth(w, *of, at, v) ==> true_when(w, r, at, meaning::typed_term(q, v, ty, *value, caseless)),
)]
fn typed_term(of: &Term, ty: Ty, value: &Filter, text: &str, caseless: bool) -> Predicate {
    proof! {
        match value {
            Filter::UInt(n) => {
                if *n > i64::MAX {
                    lemma_past_bits_is_past(*n as nat);
                }
            }
            _ => {}
        }
    }
    let read = matches!(
        ty,
        Ty::Int | Ty::Long | Ty::Double | Ty::Bool | Ty::Time | Ty::Ip | Ty::Version
    );
    // Elasticsearch fails the search, or reads it in its own way.
    let refused = caseless && !matches!(ty, Ty::Bool)
        || matches!(ty, Ty::Version) && !matches!(value, Filter::Str(_))
        || matches!(ty, Ty::Time) && matches!(value, Filter::Float(_));
    if !read || refused {
        return asked("term", of, text);
    }
    // A `long` field reads a large number as Java writes it, and an `integer`
    // one reads a text as the nearest double.
    if matches!(ty, Ty::Long) && past_exact(value)
        || matches!(ty, Ty::Int)
            && matches!(value, Filter::Str(_))
            && matches!(cut(text), Cutting::Whole(_))
    {
        return asked("term", of, text);
    }
    if matches!(ty, Ty::Int | Ty::Long)
        && !matches!(value, Filter::Float(_))
        && kuery::is_no_whole(text)
    {
        // No whole number of 64 bits is it.
        return nothing();
    }
    // A `float` keeps 24 bits of a number.
    if matches!(ty, Ty::Double) && many_digits(text) {
        return asked("term", of, text);
    }
    let Some((is, readings)) = literal_for(value, ty) else {
        return past_bits(of, ty, text);
    };
    if only_the_index(&readings) {
        proof! { assert(all_stand(readings@, stands_for(is.means(), ty))); }
        return asked("term", of, text);
    }
    proof_decl! { let ghost given = readings@; }
    let own = Val::new(of.again(), ty);
    let r = equal(&own, &is, readings);
    proof! {
        assert forall|w: World, at: Scope, v: Value, q: Asked|
            #![trigger worth(w, *of, at, v), meaning::typed_term(q, v, ty, *value, caseless)]
            admits(w.module, w.env) && q.env == w.env && q.own == w.module.tokenizers && worth(w, *of, at, v) implies true_when(w, r, at, meaning::typed_term(q, v, ty, *value, caseless)) by {
            let ss = stands_for(is.means(), ty);
            assert(all_stand(given, ss));
            assert(worth(w, own.term, at, v));
        }
    }
    r
}

/// The same of a whole number past 64 signed bits beside a boolean, a date or an
/// address, which read it as they read its text: as no time at all.
#[verus_spec(r =>
    requires
        plainly(of.formal()),
        ty is Bool || ty is Time || ty is Ip,
    ensures
        forall|w: World, at: Scope, v: Value, n: int|
            #![trigger worth(w, *of, at, v), int_text(n)]
            admits(w.module, w.env) && worth(w, *of, at, v) && n > i64::MAX && text@ == int_text(n) ==> true_when(w, r, at, meaning_past_bits(w, v, ty, n)),
)]
fn past_bits(of: &Term, ty: Ty, text: &str) -> Predicate {
    if matches!(ty, Ty::Time) {
        let r = asked("term", of, text);
        proof! {
            assert forall|w: World, at: Scope, v: Value, n: int|
                #![trigger worth(w, *of, at, v), int_text(n)]
                admits(w.module, w.env) && worth(w, *of, at, v) && n > i64::MAX && text@ == int_text(n) implies true_when(w, r, at, meaning_past_bits(w, v, ty, n)) by {
                assert(stands_for(Written::Int(n), ty)[0] is Unread);
            }
        }
        return r;
    }
    let is = Literal::Text(text.to_owned());
    let readings = is.beside(ty);
    if only_the_index(&readings) {
        let r = asked("term", of, text);
        proof! {
            assert forall|w: World, at: Scope, v: Value, n: int|
                #![trigger worth(w, *of, at, v), int_text(n)]
                admits(w.module, w.env) && worth(w, *of, at, v) && n > i64::MAX && text@ == int_text(n) implies true_when(w, r, at, meaning_past_bits(w, v, ty, n)) by {
                assert(stands_for(Written::Int(n), ty) =~= beside(is.means(), ty));
                assert(all_stand(readings@, beside(is.means(), ty)));
            }
        }
        return r;
    }
    proof_decl! { let ghost given = readings@; }
    let own = Val::new(of.again(), ty);
    let r = equal(&own, &is, readings);
    proof! {
        assert forall|w: World, at: Scope, v: Value, n: int|
            #![trigger worth(w, *of, at, v), int_text(n)]
            admits(w.module, w.env) && worth(w, *of, at, v) && n > i64::MAX && text@ == int_text(n) implies true_when(w, r, at, meaning_past_bits(w, v, ty, n)) by {
            let ss = beside(is.means(), ty);
            assert(stands_for(Written::Int(n), ty) =~= ss);
            assert(all_stand(given, ss));
            assert(worth(w, own.term, at, v));
            assert forall|i: int| 0 <= i < ss.len() implies !((#[trigger] ss[i]) is Unread) && !(ss[i] is Moment || ss[i] is Beyond) by {}
        }
    }
    r
}

/// The parts of a pattern: `?` and `*` but after a `\`, which makes any character
/// itself and is itself at the end.
#[verus_spec(r =>
    ensures
        parts(r@) == meaning::pattern_parts(pattern@),
)]
fn marks(pattern: &str) -> Vec<Mark> {
    let all = spelled::characters(pattern);
    let mut out: Vec<Mark> = Vec::new();
    let mut i = 0;
    proof! {
        assert(pattern@.skip(0) =~= pattern@);
        assert(parts(out@) =~= Seq::empty());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= all@.len(),
            all@ == pattern@,
            parts(out@) + meaning::pattern_parts(pattern@.skip(i as int)) =~= meaning::pattern_parts(pattern@),
        decreases all@.len() - i
    ))]
    while i < all.len() {
        proof_decl! { let ghost (before, rest) = (out@, pattern@.skip(i as int)); }
        let c = all[i];
        let next;
        let mark = if c == '\\' && i + 1 < all.len() {
            next = i + 2;
            Mark::Is(single(all[i + 1]))
        } else {
            next = i + 1;
            if c == '*' {
                Mark::Run
            } else if c == '?' {
                Mark::One
            } else {
                Mark::Is(single(c))
            }
        };
        out.push(mark);
        proof! {
            assert(rest[0] == c);
            if c == '\\' && i + 1 < all@.len() {
                assert(rest[1] == all@[i + 1]);
                assert(rest.skip(2) =~= pattern@.skip(next as int));
            } else {
                assert(rest.skip(1) =~= pattern@.skip(next as int));
            }
            assert(parts(out@) =~= parts(before).push(part(mark)));
            assert(meaning::pattern_parts(rest) =~= seq![part(mark)] + meaning::pattern_parts(pattern@.skip(next as int)));
        }
        i = next;
    }
    proof! { assert(parts(out@) =~= meaning::pattern_parts(pattern@)); }
    out
}

/// A text of one character.
#[verus_spec(r =>
    ensures
        r@ == seq![c],
)]
fn single(c: char) -> String {
    let mut out = String::new();
    out.push(c);
    proof! { assert(out@ =~= seq![c]); }
    out
}

/// Whether a pattern has a `?` that stands for a character.
#[verus_spec(r =>
    ensures
        r == exists|i: int| 0 <= i < parts(all@).len() && (#[trigger] parts(all@)[i]) is One,
)]
fn has_one(all: &[Mark]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= all.len(),
            forall|k: int| 0 <= k < i ==> !((#[trigger] parts(all@)[k]) is One),
        decreases all.len() - i
    ))]
    while i < all.len() {
        if matches!(all[i], Mark::One) {
            proof! { assert(parts(all@)[i as int] is One); }
            return true;
        }
        proof! { assert(parts(all@)[i as int] == part(all@[i as int])); }
        i += 1;
    }
    false
}

/// Whether a `\` ends a pattern with nothing to escape.
#[verus_spec(r =>
    ensures
        r == meaning::dangling(pattern@),
)]
fn dangles(pattern: &str) -> bool {
    let all = spelled::characters(pattern);
    let mut i = 0;
    proof! { assert(pattern@.skip(0) =~= pattern@); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= all@.len(),
            all@ == pattern@,
            meaning::dangling(pattern@.skip(i as int)) == meaning::dangling(pattern@),
        decreases all@.len() - i
    ))]
    while i < all.len() {
        proof_decl! { let ghost rest = pattern@.skip(i as int); }
        proof! { assert(rest[0] == all@[i as int]); }
        if all[i] == '\\' {
            if i + 1 == all.len() {
                return true;
            }
            proof! { assert(rest.skip(2) =~= pattern@.skip(i + 2)); }
            i += 2;
        } else {
            proof! { assert(rest.skip(1) =~= pattern@.skip(i + 1)); }
            i += 1;
        }
    }
    false
}

/// The texts between the `*`s of a pattern.
#[verus_spec(r =>
    ensures
        deep(r@) == meaning::between_runs(parts(all@)),
        r@.len() >= 1,
)]
fn pieces(all: &[Mark]) -> Vec<String> {
    let mut out: Vec<String> = vec![String::new()];
    let mut i = 0;
    proof! {
        assert(parts(all@).take(0) =~= Seq::empty());
        assert(deep(out@) =~= seq![Seq::empty()]);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= all.len(),
            out@.len() >= 1,
            deep(out@) == meaning::between_runs(parts(all@).take(i as int)),
        decreases all.len() - i
    ))]
    while i < all.len() {
        proof_decl! { let ghost before = deep(out@); }
        proof! {
            assert(parts(all@).take(i + 1).drop_last() =~= parts(all@).take(i as int));
            assert(parts(all@).take(i + 1).last() == part(all@[i as int]));
        }
        match &all[i] {
            Mark::Run => {
                out.push(String::new());
                proof! { assert(deep(out@) =~= before.push(Seq::empty())); }
            }
            Mark::Is(text) => {
                let Some(mut last) = out.pop() else {
                    return out;
                };
                last.push_str(text);
                out.push(last);
                proof! { assert(deep(out@) =~= before.drop_last().push(before.last() + text@)); }
            }
            Mark::One => {
                let Some(mut last) = out.pop() else {
                    return out;
                };
                last.push('?');
                out.push(last);
                proof! { assert(deep(out@) =~= before.drop_last().push(before.last().push('?'))); }
            }
        }
        i += 1;
    }
    proof! { assert(parts(all@).take(all@.len() as int) =~= parts(all@)); }
    out
}

/// Whether a whole value is like the pattern; an empty one finds nothing.
#[verus_spec(r =>
    requires
        plainly(of.formal()),
        parts(all@) == meaning::pattern_parts(pattern@),
    ensures
        forall|w: World, at: Scope, v: Value| #[trigger] worth(w, *of, at, v) ==> true_when(w, r, at, meaning::whole_like(v, pattern@, caseless)),
)]
fn whole_like(of: &Term, all: &[Mark], pattern: &str, caseless: bool) -> Predicate {
    if pattern.chars().next().is_none() {
        let r = Predicate::literal(Truth::False);
        proof! {
            assert forall|w: World, at: Scope| #[trigger] true_when(w, r, at, false) by {
                lemma_literal_tells(w, Truth::False, at);
            }
        }
        return r;
    }
    let case = if caseless { Case::Ascii } else { Case::Exact };
    glob::like(of, all, case)
}

/// The same of a `constant_keyword` field with `case_insensitive`, which lowers
/// both texts whole, as Unicode does.
#[verus_spec(r =>
    requires
        plainly(of.formal()),
    ensures
        forall|w: World, at: Scope, v: Value| #[trigger] worth(w, *of, at, v) && one(v) == v ==> true_when(w, r, at, meaning::lowered_like(v, pattern@)),
)]
fn lowered_like(of: &Term, pattern: &str) -> Predicate {
    if pattern.chars().next().is_none() {
        let r = Predicate::literal(Truth::False);
        proof! {
            assert forall|w: World, at: Scope| #[trigger] true_when(w, r, at, false) by {
                lemma_literal_tells(w, Truth::False, at);
            }
        }
        return r;
    }
    let low = lower_text(pattern);
    let asked_for = marks(&low);
    let any = vec![Mark::Run];
    let element_of = element();
    // A number has a text too, which is not one of the field.
    let is_text = glob::like(&element_of, &any, Case::Exact);
    let inner = element();
    proof_decl! { let ghost inner_of = inner; }
    let lower = in_full_lower_case(inner);
    let like = glob::like(&lower, &asked_for, Case::Exact);
    proof_decl! { let ghost (first, then) = (is_text, like); }
    let each = Predicate::all(vec![is_text, like]);
    proof_decl! {
        let ghost wanted = meaning::pattern_parts(unicode_lower(pattern@, true));
        let ghost is = |x: Value| one(x) matches Value::Str(s) && glob(unicode_lower(s, true), shape(wanted, opentide_semantics::words::Case::Exact));
    }
    let r = some_is(of, each);
    proof! {
        assert forall|w: World, at: Scope, v: Value| #[trigger] worth(w, *of, at, v) && one(v) == v implies true_when(w, r, at, meaning::lowered_like(v, pattern@)) by {
            let lower_of = |x: Value| crate::called::per_text(x, |s: Text| Value::Str(unicode_lower(s, true)));
            assert(each_is(w, each, at, v, is)) by {
                assert forall|i: int, here: Scope| 0 <= i < listed(v).len() && alike(here, at) implies true_when(w, each,
                    #[trigger] here.element(i as nat, "t"@, listed(v)[i]), is(listed(v)[i])) by {
                    let (s, x) = (here.element(i as nat, "t"@, listed(v)[i]), listed(v)[i]);
                    assert(worth(w, element_of, s, x));
                    assert(worth(w, inner_of, s, x));
                    assert(worth(w, lower, s, lower_of(x)));
                    assert(parts(any@) =~= seq![Shape::Run]);
                    let a = is_like(x, parts(any@), opentide_semantics::words::Case::Exact);
                    let b = is_like(lower_of(x), parts(asked_for@), opentide_semantics::words::Case::Exact);
                    assert(true_when(w, first, s, a));
                    assert(true_when(w, then, s, b));
                    lemma_lowered(x, parts(any@), wanted);
                    lemma_two(w, each, first, then, s, a, b);
                }
            }
            lemma_some_lowered(v, is);
        }
    }
    r
}

/// A text in Unicode's lower case.
#[verus_spec(r =>
    ensures
        r@ == unicode_lower(text@, true),
)]
fn lower_text(text: &str) -> String {
    let all = spelled::characters(text);
    let low = spelled::cased(&all, true, false);
    let mut out = String::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= low@.len(),
            out@ == low@.take(i as int),
        decreases low@.len() - i
    ))]
    while i < low.len() {
        out.push(low[i]);
        proof! { assert(low@.take(i + 1) =~= low@.take(i as int).push(low@[i as int])); }
        i += 1;
    }
    proof! { assert(low@.take(low@.len() as int) =~= low@); }
    out
}

/// `wildcard` of a field cut into words: the pattern is not analyzed and is matched
/// with one token at a time.
#[verus_spec(r =>
    requires
        plainly(of.formal()),
        deep(texts@) == meaning::between_runs(meaning::pattern_parts(pattern@)),
        texts@.len() >= 1,
    ensures
        forall|w: World, at: Scope, v: Value|
            #![trigger worth(w, *of, at, v)]
            admits(w.module, w.env) && worth(w, *of, at, v) ==> true_when(w, r, at, meaning_token_like(w, v, pattern@, caseless)),
)]
fn token_like(of: &Term, texts: &[String], pattern: &str, caseless: bool) -> Predicate {
    proof_decl! { let ghost all = deep(texts@); }
    proof! { assert(all.len() == texts@.len()); }
    if texts.len() == 1 {
        proof! { assert(all[0] == texts@[0]@); }
        return token(of, &texts[0], caseless, true, pattern);
    }
    if are_empty(texts) {
        // `*` alone asks for a token, and a test of a word does not see each.
        return asked("wildcard", of, pattern);
    }
    let Some(like) = words::like(of, texts) else {
        return asked("wildcard", of, pattern);
    };
    if !each_in_token_case(texts, caseless) {
        nothing()
    } else if some_two_formed(texts) {
        asked("wildcard", of, pattern)
    } else {
        like
    }
}

/// Whether some text has a letter that two forms of are folded together.
#[verus_spec(r =>
    ensures
        r == exists|i: int| 0 <= i < deep(texts@).len() && meaning::two_formed(#[trigger] deep(texts@)[i]),
)]
fn some_two_formed(texts: &[String]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= texts.len(),
            forall|k: int| 0 <= k < i ==> !meaning::two_formed(#[trigger] deep(texts@)[k]),
        decreases texts.len() - i
    ))]
    while i < texts.len() {
        proof! { assert(deep(texts@)[i as int] == texts@[i as int]@); }
        if two_formed(&texts[i]) {
            return true;
        }
        i += 1;
    }
    false
}

/// Whether every text is empty.
#[verus_spec(r =>
    ensures
        r == forall|i: int| 0 <= i < deep(texts@).len() ==> (#[trigger] deep(texts@)[i]).len() == 0,
)]
fn are_empty(texts: &[String]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= texts.len(),
            forall|k: int| 0 <= k < i ==> (#[trigger] deep(texts@)[k]).len() == 0,
        decreases texts.len() - i
    ))]
    while i < texts.len() {
        if texts[i].chars().next().is_some() {
            proof! { assert(deep(texts@)[i as int].len() != 0); }
            return false;
        }
        proof! { assert(deep(texts@)[i as int] =~= Seq::empty()); }
        i += 1;
    }
    true
}

/// Whether every text could be a token's.
#[verus_spec(r =>
    ensures
        r == forall|i: int| 0 <= i < deep(texts@).len() ==> meaning::in_token_case(#[trigger] deep(texts@)[i], caseless),
)]
fn each_in_token_case(texts: &[String], caseless: bool) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= texts.len(),
            forall|k: int| 0 <= k < i ==> meaning::in_token_case(#[trigger] deep(texts@)[k], caseless),
        decreases texts.len() - i
    ))]
    while i < texts.len() {
        proof! { assert(deep(texts@)[i as int] == texts@[i as int]@); }
        if !in_token_case(&texts[i], caseless) {
            return false;
        }
        i += 1;
    }
    true
}

verus! {

/// What a clause is asked of in a world, of an event.
pub(super) open spec fn asked_of(w: World, lucene: bool, ecs: bool, row: Record) -> Asked {
    Asked { env: w.env, own: w.module.tokenizers, lucene, ecs, row }
}

/// The `term` or `wildcard` that a member of a clause is.
spec fn leaf_named(name: Text, body: Filter) -> Option<Leaf> {
    if name == "term"@ {
        meaning::body_of(false, body)
    } else if name == "wildcard"@ {
        meaning::body_of(true, body)
    } else {
        None
    }
}

/// The value of an event's field.
spec fn value_of(row: Record, name: Text) -> Value {
    one(column(Value::Map(row), column_of(name)))
}

/// Whether a value is one that a `term` is sent with.
spec fn is_scalar_spec(value: Filter) -> bool {
    value is Str || value is Bool || value is Int || value is UInt || value is Float
}

/// A text in any case of A to Z, or the boolean that it writes.
spec fn meaning_any_case(w: World, v: Value, text: Text) -> bool {
    meaning_same(w, v, text, true) || (boolean_in(text) matches Some(is) && one_meets(
        w.env,
        w.module.tokenizers,
        means::Op::Eq,
        opentide_semantics::words::Case::Exact,
        v,
        seq![Value::Bool(is)],
    ))
}

/// What the index says of an event, the name of a field and a text.
spec fn says_of_event(w: World, name: Text, row: Record, field: Text, text: Text) -> bool {
    says_so(w.env, name, seq![kuery::meaning::event(row), Value::Str(field), Value::Str(text)])
}

/// What `meaning::typed_term` says of a whole number past 64 signed bits, beside a
/// boolean, a date or an address.
spec fn meaning_past_bits(w: World, v: Value, ty: Ty, n: int) -> bool {
    let all = stands_for(Written::Int(n), ty);
    if exists|i: int|
        0 <= i < all.len() && ((#[trigger] all[i]) is Unread || all[i] is Moment
            || all[i] is Beyond) {
        says_so(w.env, "term"@, seq![v, Value::Str(int_text(n))])
    } else {
        is_literal(w.env, w.module.tokenizers, v, ty, itself(Written::Int(n)), all)
    }
}

/// `meaning::same_text` in a world.
spec fn meaning_same(w: World, v: Value, text: Text, caseless: bool) -> bool {
    one_meets(
        w.env,
        w.module.tokenizers,
        means::Op::Eq,
        if caseless {
            opentide_semantics::words::Case::Ascii
        } else {
            opentide_semantics::words::Case::Exact
        },
        v,
        seq![Value::Str(text)],
    )
}

/// `meaning::token` in a world.
spec fn meaning_token(
    w: World,
    v: Value,
    text: Text,
    caseless: bool,
    wild: bool,
    sent: Text,
) -> bool {
    if words_of(text) is None {
        says_so(
            w.env,
            if wild {
                "wildcard"@
            } else {
                "term"@
            },
            seq![v, Value::Str(sent)],
        )
    } else {
        whole_word(text) && meaning::in_token_case(text, caseless) && if meaning::two_formed(text) {
            says_so(
                w.env,
                if wild {
                    "wildcard"@
                } else {
                    "term"@
                },
                seq![v, Value::Str(sent)],
            )
        } else {
            worded(w.env, w.module.tokenizers, v, text, false)
        }
    }
}

/// `meaning::token_like` in a world.
spec fn meaning_token_like(w: World, v: Value, pattern: Text, caseless: bool) -> bool {
    let texts = meaning::between_runs(meaning::pattern_parts(pattern));
    if texts.len() == 1 {
        meaning_token(w, v, texts[0], caseless, true, pattern)
    } else if forall|i: int| 0 <= i < texts.len() ==> (#[trigger] texts[i]).len() == 0 {
        says_so(w.env, "wildcard"@, seq![v, Value::Str(pattern)])
    } else if never_in_a_word(texts) is None {
        says_so(w.env, "wildcard"@, seq![v, Value::Str(pattern)])
    } else if exists|i: int|
        0 <= i < texts.len() && !meaning::in_token_case(#[trigger] texts[i], caseless) {
        false
    } else if exists|i: int| 0 <= i < texts.len() && meaning::two_formed(#[trigger] texts[i]) {
        says_so(w.env, "wildcard"@, seq![v, Value::Str(pattern)])
    } else {
        like_word(w.env, w.module.tokenizers, v, texts)
    }
}

/// The texts of some strings.
spec fn deep(of: Seq<String>) -> Seq<Text> {
    of.map_values(|one: String| one@)
}

/// A `bool` that is neither of deploy's two is none that it sends.
proof fn lemma_not_a_bool(of: Filter)
    ensures
        meaning::filter_of(of) is None && meaning::should_of(of) is None && meaning::leaf_of(
            of,
        ) is None ==> !exists|depth: nat| meaning::sent_within(of, depth),
{
}

/// What is true of every one of some, or of none, is what they are true of.
proof fn lemma_every(w: World, r: Predicate, of: Seq<Predicate>, at: Scope, hold: Seq<bool>)
    requires
        of.len() == hold.len(),
        forall|i: int| 0 <= i < of.len() ==> true_when(w, #[trigger] of[i], at, hold[i]),
        of.len() == 1 ==> r == of[0],
        of.len() == 0 ==> forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> p == means::Predicate::Lit(Truth::True),
        of.len() > 1 ==> forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> (p matches means::Predicate::All(ps) && crate::made::each_says(
                of,
                ps,
            )),
    ensures
        true_when(w, r, at, forall|i: int| 0 <= i < hold.len() ==> hold[i]),
{
    let all = forall|i: int| 0 <= i < hold.len() ==> hold[i];
    if of.len() == 1 {
        assert(true_when(w, of[0], at, hold[0]));
        assert(all == hold[0]);
    } else {
        assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(
            w,
            p,
            at,
            all,
        ) by {
            if of.len() == 0 {
                lemma_literal_tells(w, Truth::True, at);
            } else {
                let ps = p->All_0;
                assert forall|i: int| 0 <= i < ps.len() implies tells(
                    w,
                    #[trigger] ps[i],
                    at,
                    hold[i],
                ) by {
                    assert(says(of[i].formal(), ps[i]));
                    assert(true_when(w, of[i], at, hold[i]));
                }
                lemma_all_tells(w, ps, at, hold);
            }
        }
    }
}

/// Both of two.
proof fn lemma_two(
    w: World,
    r: Predicate,
    a: Predicate,
    b: Predicate,
    at: Scope,
    one: bool,
    other: bool,
)
    requires
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> (p matches means::Predicate::All(ps) && crate::made::each_says(
                seq![a, b],
                ps,
            )),
        true_when(w, a, at, one),
        true_when(w, b, at, other),
    ensures
        true_when(w, r, at, one && other),
{
    let (of, hold) = (seq![a, b], seq![one, other]);
    assert forall|i: int| 0 <= i < of.len() implies true_when(w, #[trigger] of[i], at, hold[i]) by {
        if i == 0 {
        } else {
        }
    }
    lemma_every(w, r, of, at, hold);
    assert((forall|i: int| 0 <= i < hold.len() ==> hold[i]) == (one && other)) by {
        assert(hold[0] == one && hold[1] == other);
    }
}

/// A `*` alone is like every text.
proof fn lemma_any_text(s: Text)
    ensures
        glob(s, seq![Piece::Run]),
    decreases s.len(),
{
    let p = seq![Piece::Run];
    assert(p.skip(1) =~= Seq::empty());
    if s.len() == 0 {
        assert(glob(s, p.skip(1)));
    } else {
        lemma_any_text(s.skip(1));
    }
}

/// A value is a text, and its lower case like a pattern, exactly when the value and
/// its lower case are both like what is asked of each.
proof fn lemma_lowered(x: Value, any: Seq<Shape>, wanted: Seq<Shape>)
    requires
        any == seq![Shape::Run],
    ensures
        ({
            let lower_of = crate::called::per_text(x, |s: Text| Value::Str(unicode_lower(s, true)));
            (is_like(x, any, opentide_semantics::words::Case::Exact) && is_like(
                lower_of,
                wanted,
                opentide_semantics::words::Case::Exact,
            )) <==> (one(x) matches Value::Str(s) && glob(
                unicode_lower(s, true),
                shape(wanted, opentide_semantics::words::Case::Exact),
            ))
        }),
{
    reveal(opentide_semantics::json::as_text);
    reveal_with_fuel(shape, 2);
    lemma_one_again(x);
    let exact = opentide_semantics::words::Case::Exact;
    assert(any.skip(1) =~= Seq::empty());
    assert(shape(any, exact) =~= seq![Piece::Run]);
    let lower_of = crate::called::per_text(x, |s: Text| Value::Str(unicode_lower(s, true)));
    let y = one(x);
    if let Value::Str(s) = y {
        assert(listed(y) =~= seq![y]);
        assert(one(listed(y)[0]) == y);
        assert(fold(exact, s) == s);
        lemma_any_text(s);
        assert(is_like(x, any, exact));
        let low = Value::Str(unicode_lower(s, true));
        assert(lower_of == low);
        assert(listed(one(low)) =~= seq![low]);
        assert(fold(exact, unicode_lower(s, true)) == unicode_lower(s, true));
        assert(is_like(lower_of, wanted, exact) == glob(
            unicode_lower(s, true),
            shape(wanted, exact),
        )) by {
            if is_like(lower_of, wanted, exact) {
                let i = choose|i: int|
                    0 <= i < listed(one(lower_of)).len() && (one(
                        #[trigger] listed(one(lower_of))[i],
                    ) matches Value::Str(t) && glob(fold(exact, t), shape(wanted, exact)));
                assert(i == 0);
            }
            if glob(unicode_lower(s, true), shape(wanted, exact)) {
                assert(one(listed(one(lower_of))[0]) == low);
            }
        }
    } else if is_like(x, any, exact) && is_like(lower_of, wanted, exact) {
        // A list of several has no text, so its lower case is missing.
        assert(y is List) by {
            let i = choose|i: int|
                0 <= i < listed(y).len() && (one(#[trigger] listed(y)[i]) matches Value::Str(t)
                    && glob(fold(exact, t), shape(any, exact)));
            if !(y is List) {
                assert(listed(y) =~= seq![y]);
                assert(one(y) == y);
            }
        }
        assert(lower_of is Missing);
        assert(listed(one(lower_of)) =~= seq![Value::Missing]);
        let j = choose|j: int|
            0 <= j < listed(one(lower_of)).len() && (one(
                #[trigger] listed(one(lower_of))[j],
            ) matches Value::Str(t) && glob(fold(exact, t), shape(wanted, exact)));
        assert(j == 0);
    }
}

/// Some value of a field is so exactly when some value it lists is, where the
/// field is no list of one.
proof fn lemma_some_lowered(v: Value, is: spec_fn(Value) -> bool)
    requires
        one(v) == v,
        forall|x: Value| #[trigger] is(x) ==> one(x) is Str,
    ensures
        some_value(v, is) <==> exists|i: int|
            0 <= i < listed(one(v)).len() && is(#[trigger] listed(one(v))[i]),
{
    if v is Missing {
        assert(listed(v) =~= seq![v]);
    }
}

/// What a pattern asks of a `?` is what its parts say.
proof fn lemma_has_mark(pattern: Text, all: Seq<Mark>)
    requires
        parts(all) == meaning::pattern_parts(pattern),
    ensures
        meaning::has_mark(pattern) == exists|i: int|
            0 <= i < parts(all).len() && (#[trigger] parts(all)[i]) is One,
{
    if meaning::has_mark(pattern) {
        let i = choose|i: int|
            0 <= i < meaning::pattern_parts(pattern).len() && (#[trigger] meaning::pattern_parts(
                pattern,
            )[i]) is One;
        assert(parts(all)[i] is One);
    }
    if exists|i: int| 0 <= i < parts(all).len() && (#[trigger] parts(all)[i]) is One {
        let i = choose|i: int| 0 <= i < parts(all).len() && (#[trigger] parts(all)[i]) is One;
        assert(meaning::pattern_parts(pattern)[i] is One);
    }
}

} // verus!
