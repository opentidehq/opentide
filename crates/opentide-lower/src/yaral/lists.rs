//! `in`: a value in a reference list or in a column of a data table.
//!
//! What is proved: where [`covered`] holds, `in` is true exactly when a row of the
//! list has the value, a pattern that is found in it or a network it is in, and a
//! column whose type the query does not say is compared as the type that is taken. The same
//! of one value of a grouped field ([`Lowering::among_rows`]).
//!
//! Verus: proved in #5246

use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_mir::json;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Scope, taken};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::nodes::stored;
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::{compare, in_network, lemma_compared_ones, on_texts};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{
    Record, Text, Value as Given, column as column_of, lemma_one_is_settled, listed, one,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::Elements;
use opentide_yaral::reading::{Kind, Part, Within};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::NEST;
#[cfg(verus_keep_ghost)]
use super::boxes::{eachless, lemma_eachless, lemma_simple_has_no_each, simple};
#[cfg(verus_keep_ghost)]
use super::compare::{
    known_alike, lemma_no_letters, lemma_same_enum, letters_ready, sided, single, unlettered,
};
#[cfg(verus_keep_ghost)]
use super::expr::{covered_plain, gives_truth, ready};
#[cfg(verus_keep_ghost)]
use super::fits::{fits, lemma_fits_fewer, proved_in};
#[cfg(verus_keep_ghost)]
use super::gathering::group_call;
use super::kinds::Typed;
#[cfg(verus_keep_ghost)]
use super::kinds::{case_in, case_taken, is_read};
#[cfg(verus_keep_ghost)]
use super::meaning::asked::{Asked, Typing};
#[cfg(verus_keep_ghost)]
use super::meaning::{
    atom, case_of_sides, cell, column_type, column_within, depth_limit, eaches_of, found_among,
    holds, member, tested as holds_tested, typing, value_in as meant,
};
#[cfg(verus_keep_ghost)]
use super::parts::children;
use super::{Ctx, Lowering};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Choice, Op, Predicate, Term, Unknown, Value, list, object, text};
use crate::lookup::{above_zero, counted, zero};
#[cfg(verus_keep_ghost)]
use crate::lookup::{is_zero, many, passes_rows};
#[cfg(verus_keep_ghost)]
use crate::made::{
    Reads as _, case_says, dressed, lemma_dressed, lemma_dressed_term, lemma_open_all, op_says,
    open_json, says, says_term,
};
use crate::tested::{How, tested};
#[cfg(verus_keep_ghost)]
use crate::tested::{against, asking, lemma_made_so_tells, passes};
#[cfg(verus_keep_ghost)]
use crate::told::fields::lemma_param_gives;
#[cfg(verus_keep_ghost)]
use crate::told::lookup::{lemma_some_passed, rows_of};
#[cfg(verus_keep_ghost)]
use crate::told::many::{lemma_several_tell, picked};
#[cfg(verus_keep_ghost)]
use crate::told::{gives, tells, true_when, worth};
use crate::words::{Case, Dialect, Span, Truth};

#[verus_verify]
impl Lowering<'_, '_> {
    /// `in` as a test. Proved where [`covered`] holds.
    #[verus_spec(r =>
        requires
            depth < NEST,
        ensures
            covered(*expr, depth as nat) ==> gives_truth(
                *old(self),
                *final(self),
                r,
                *expr,
                ctx,
                depth as nat,
            ),
        decreases *expr, 7nat,
    )]
    pub(super) fn within_list(&mut self, expr: &Part, ctx: Ctx, depth: u32) -> Predicate {
        proof! {
            if covered(*expr, depth as nat) {
                lemma_no_each(*expr, depth as nat);
            }
        }
        if Self::has_quantifier(expr) && self.quantified.is_none() {
            if let Some(made) = self.quantify(expr, ctx, depth) {
                return made;
            }
            return self.boxed_truth(expr, ctx);
        }
        self.within_of(expr, ctx, depth)
    }

    /// `in` that has no `any` or `all`, or whose element stands.
    #[verus_spec(r =>
        requires
            depth < NEST,
        ensures
            covered(*expr, depth as nat) ==> gives_truth(
                *old(self),
                *final(self),
                r,
                *expr,
                ctx,
                depth as nat,
            ),
        decreases *expr, 6nat, 0nat,
    )]
    pub(super) fn within_of(&mut self, expr: &Part, ctx: Ctx, depth: u32) -> Predicate {
        let at = expr.at;
        let Kind::In(left, within, right, nocase) = &expr.is else {
            return self.boxed_truth(expr, ctx);
        };
        let (left, right): (&Part, &Part) = (left, right);
        if self.is_grouped_word(left) {
            return self.word_among(expr, ctx);
        }
        // The type of a column of a data table is a setting of the table.
        let (name, column, settled) = match &right.is {
            Kind::List(name) => (name.clone(), "value".to_owned(), true),
            Kind::Column(table, column) => (table.clone(), column.clone(), false),
            _ => return self.boxed_truth(expr, ctx),
        };
        let nocase = *nocase;
        // An enum is its value, whatever the letters of its name.
        let kept = !matches!(self.typed(left), Typed::Text);
        let value = self.value(left, ctx, depth + 1);
        proof_decl! { let ghost told = value; }
        let how = Asks {
            within: *within,
            settled,
            nocase,
            kept,
        };
        let meets = self.row_test(how, &name, &column, at);
        proof_decl! { let ghost test = meets; }
        let found = counted(&self.session, &name, vec![column], meets, value, at);
        proof_decl! { let ghost bare = found; }
        let found = found.at(self.session.place(at), self.session.via());
        proof_decl! { let ghost count = found; }
        let nothing = zero();
        proof_decl! { let ghost bare_zero = nothing; }
        let nothing = nothing.at(self.session.place(at), self.session.via());
        proof! {
            assert(is_zero(nothing)) by {
                assert forall|w: World, here: Scope| #[trigger] worth(w, nothing, here, Given::Int(0)) by {
                    assert(worth(w, bare_zero, here, Given::Int(0)));
                    assert forall|x: means::Term| #[trigger] says_term(nothing.formal(), x)
                        implies gives(w, x, here, Given::Int(0)) by {
                        lemma_dressed_term(nothing.formal(), bare_zero.formal(), x);
                    }
                }
            }
        }
        let r = above_zero(&self.session, found, nothing, at);
        proof! {
            if covered(*expr, depth as nat) && proved_in(*old(self)) {
                let below = depth as nat + 1;
                assert forall|q: Asked, w: World, s: Scope|
                    #![trigger fits(*self, ctx, q, w, s), holds(q, *expr, depth as nat)]
                    fits(*self, ctx, q, w, s) && ready(*old(self), ctx, q, *expr, depth as nat)
                        implies true_when(w, r, s, holds(q, *expr, depth as nat)) by {
                    let v = meant(q, *left, below, None);
                    assert(ready(*old(self), ctx, q, *left, below));
                    assert(worth(w, told, s, v));
                    let (table, column) = looked_in(*right)->0;
                    let as_type = taken_within(w.env, *within, settled, table, column);
                    let case = letters(how, self.search, w.env);
                    let of = |row: Record| finds(w, as_type, v, column, row, case);
                    assert(passes_rows(w, test, v, of)) by {
                        assert forall|here: Scope| here.params.contains_pair("v"@, v)
                            implies #[trigger] true_when(w, test, here, of(here.row)) by {
                            assert(true_when(w, test, here, finds(w, as_type, v, column, here.row, case)));
                        }
                    }
                    let n = many(w, table, of);
                    assert(worth(w, bare, s, Given::Int(n as int)));
                    assert(worth(w, count, s, Given::Int(n as int))) by {
                        assert forall|x: means::Term| #[trigger] says_term(count.formal(), x)
                            implies gives(w, x, s, Given::Int(n as int)) by {
                            lemma_dressed_term(count.formal(), bare.formal(), x);
                        }
                    }
                    lemma_holds_in(q, *expr, depth as nat);
                    lemma_any_found(w, q, *within, *right, v, of, case);
                    lemma_fits_fewer(*old(self), *self, ctx, q, w, s);
                    lemma_same_enum(*old(self), ctx, q, w, s, *left);
                    lemma_no_letters(*old(self), ctx, q, w, s, *left);
                    let asked = case_of_sides(q, nocase, typing(q, *left), Typing::Unknown);
                    if case != asked {
                        lemma_without_letters(q, *within, one(v), *right, case, asked);
                    }
                    assert(settled == (right.is is List));
                }
            }
        }
        r
    }

    /// Whether a value of a grouped field is in a list or in a column of a data table.
    #[verus_spec(r =>
        ensures
            self.profile.says().language == "yaral"@ ==> forall|q: Asked, w: World, s: Scope, v: Given|
                #![trigger worth(w, value, s, v), found_among(q, within, v, rows.is, case_in(q.env, self.search, nocase))]
                worth(w, value, s, v) && single(v) && q.env == w.env && rows_ready(q, *rows) ==> true_when(
                    w,
                    r,
                    s,
                    found_among(q, within, v, rows.is, case_in(q.env, self.search, nocase)) == Some(true),
                ),
    )]
    pub(super) fn among_rows(
        &self,
        value: Term,
        within: Within,
        rows: &Part,
        nocase: bool,
        at: ByteSpan,
    ) -> Predicate {
        let (name, column, settled) = match &rows.is {
            Kind::Column(table, column) => (table.as_str(), column.as_str(), false),
            Kind::List(name) => (name.as_str(), "value", true),
            _ => ("", "value", true),
        };
        let how = Asks {
            within,
            settled,
            nocase,
            kept: false,
        };
        proof_decl! { let ghost told = value; }
        let meets = self.row_test(how, name, column, at);
        proof_decl! { let ghost test = meets; }
        let place = self.session.place(at);
        let found = counted(
            &self.session,
            name,
            vec![column.to_owned()],
            meets,
            value,
            at,
        );
        proof_decl! { let ghost bare = found; }
        let found = found.at(place, self.session.via());
        proof_decl! { let ghost count = found; }
        let nothing = zero();
        proof_decl! { let ghost bare_zero = nothing; }
        let nothing = nothing.at(place, self.session.via());
        proof! {
            assert(is_zero(nothing)) by {
                assert forall|w: World, here: Scope| #[trigger] worth(w, nothing, here, Given::Int(0)) by {
                    assert(worth(w, bare_zero, here, Given::Int(0)));
                    assert forall|x: means::Term| #[trigger] says_term(nothing.formal(), x)
                        implies gives(w, x, here, Given::Int(0)) by {
                        lemma_dressed_term(nothing.formal(), bare_zero.formal(), x);
                    }
                }
            }
        }
        let r = above_zero(&self.session, found, nothing, at);
        proof! {
            if self.profile.says().language == "yaral"@ {
                reveal_strlit("value");
                assert forall|q: Asked, w: World, s: Scope, v: Given|
                    #![trigger worth(w, told, s, v), found_among(q, within, v, rows.is, case_in(q.env, self.search, nocase))]
                    worth(w, told, s, v) && single(v) && q.env == w.env && rows_ready(q, *rows) implies true_when(
                        w,
                        r,
                        s,
                        found_among(q, within, v, rows.is, case_in(q.env, self.search, nocase)) == Some(true),
                    ) by {
                    let (table, looked) = looked_in(*rows)->0;
                    assert(table == name@ && looked == column@);
                    let as_type = taken_within(w.env, within, settled, table, looked);
                    let case = letters(how, self.search, w.env);
                    assert(case == case_in(q.env, self.search, nocase));
                    assert(settled == (rows.is is List));
                    let of = |row: Record| finds(w, as_type, v, looked, row, case);
                    assert(passes_rows(w, test, v, of)) by {
                        assert forall|here: Scope| here.params.contains_pair("v"@, v)
                            implies #[trigger] true_when(w, test, here, of(here.row)) by {
                            assert(true_when(w, test, here, finds(w, as_type, v, looked, here.row, case)));
                        }
                    }
                    let n = many(w, table, of);
                    assert(worth(w, bare, s, Given::Int(n as int)));
                    assert(worth(w, count, s, Given::Int(n as int))) by {
                        assert forall|x: means::Term| #[trigger] says_term(count.formal(), x)
                            implies gives(w, x, s, Given::Int(n as int)) by {
                            lemma_dressed_term(count.formal(), bare.formal(), x);
                        }
                    }
                    lemma_any_found(w, q, within, *rows, v, of, case);
                    lemma_one_is_settled(v);
                    assert(found_among(q, within, one(v), rows.is, case) == Some(n > 0));
                }
            }
        }
        r
    }

    /// The test of one row: the value, which is passed in as `v`, with what the row
    /// has in the column.
    #[verus_spec(r =>
        ensures
            self.profile.says().language == "yaral"@ ==> forall|w: World, here: Scope, own: Given|
                #![trigger true_when(w, r, here, finds(w, taken_within(w.env, how.within, how.settled, table@, column@), own, column@, here.row, letters(how, self.search, w.env)))]
                here.params.contains_pair("v"@, own)
                    ==> true_when(w, r, here, finds(w, taken_within(w.env, how.within, how.settled, table@, column@), own, column@, here.row, letters(how, self.search, w.env))),
    )]
    fn row_test(&self, how: Asks, table: &str, column: &str, at: ByteSpan) -> Predicate {
        let Asks {
            within, settled, ..
        } = how;
        proof! {
            assert forall|e: Env, by: Case| #[trigger] asks(Op::Cidr, Within::Cidr, e, by) by {
                reveal(asks);
            }
        }
        match within {
            Within::Cidr => self.compared_with(Op::Cidr, column, at),
            Within::Regex => self.compared_with(self.found(how), column, at),
            Within::Plain => {
                let case = self.letters(how);
                proof_decl! { let ghost chosen = case; }
                let op = Op::Eq(case);
                proof! {
                    Case::Exact.lemma_reads();
                    if self.profile.says().language == "yaral"@ {
                        assert forall|e: Env| #[trigger] asks(op, Within::Plain, e, letters(how, self.search, e)) by {
                            reveal(asks);
                            assert(is_read(chosen) ==> case_taken(chosen, e) == letters(how, self.search, e));
                        }
                    }
                }
                let equal = self.compared_with(op, column, at);
                if settled {
                    return equal;
                }
                let network = self.compared_with(Op::Cidr, column, at);
                let pattern = self.compared_with(self.found(how), column, at);
                proof_decl! { let ghost tests = (equal, network, pattern); }
                let r = self.by_type([equal, network, pattern], table, column, at);
                proof! {
                    if self.profile.says().language == "yaral"@ {
                        assert forall|w: World, here: Scope, own: Given|
                            #![trigger true_when(w, r, here, finds(w, taken_within(w.env, how.within, how.settled, table@, column@), own, column@, here.row, letters(how, self.search, w.env)))]
                            here.params.contains_pair("v"@, own)
                                implies true_when(w, r, here, finds(w, taken_within(w.env, how.within, how.settled, table@, column@), own, column@, here.row, letters(how, self.search, w.env))) by {
                            let case = letters(how, self.search, w.env);
                            assert(true_when(w, tests.0, here, finds(w, Within::Plain, own, column@, here.row, case)));
                            assert(true_when(w, tests.1, here, finds(w, Within::Cidr, own, column@, here.row, case)));
                            assert(true_when(w, tests.2, here, finds(w, Within::Regex, own, column@, here.row, case)));
                        }
                    }
                }
                r
            }
        }
    }

    /// One of the three tests of a row, by the type of the column: equal, in a network, or
    /// found by a pattern. Each column has a type of its own.
    #[verus_spec(r =>
        ensures
            self.profile.says().language == "yaral"@ ==> forall|w: World, here: Scope, a: bool, b: bool, c: bool|
                #![trigger true_when(w, tests[0], here, a), true_when(w, tests[1], here, b), true_when(w, tests[2], here, c)]
                true_when(w, tests[0], here, a) && true_when(w, tests[1], here, b) && true_when(w, tests[2], here, c)
                    ==> true_when(w, r, here, seq![a, b, c][picked(w.env, column_type(table@, column@), 3)]),
    )]
    fn by_type(&self, tests: [Predicate; 3], table: &str, column: &str, at: ByteSpan) -> Predicate {
        proof_decl! { let ghost given = tests; }
        let mut why = self.profile.unknown("column_type");
        let mut id = why.id.clone();
        id.push(':');
        id.push_str(table);
        id.push('.');
        id.push_str(column);
        why.id = id;
        let made = one_of(&why, tests);
        let r = made.at(self.session.place(at), self.session.via());
        proof! {
            if self.profile.says().language == "yaral"@ {
                reveal_strlit("column_type");
                reveal_strlit("yaral");
                reveal_strlit("yaral:column_type:");
                assert(why.name() =~= column_type(table@, column@));
                assert forall|w: World, here: Scope, a: bool, b: bool, c: bool|
                    #![trigger true_when(w, given[0], here, a), true_when(w, given[1], here, b), true_when(w, given[2], here, c)]
                    true_when(w, given[0], here, a) && true_when(w, given[1], here, b) && true_when(w, given[2], here, c)
                        implies true_when(w, r, here, seq![a, b, c][picked(w.env, column_type(table@, column@), 3)]) by {
                    let hold = seq![a, b, c];
                    assert(true_when(w, made, here, hold[picked(w.env, why.name(), 3)]));
                    assert forall|p: means::Predicate| #[trigger] says(r.formal(), p)
                        implies tells(w, p, here, hold[picked(w.env, why.name(), 3)]) by {
                        lemma_dressed(r.formal(), made.formal(), p);
                    }
                }
            }
        }
        r
    }

    /// The letter case that the value and a row are compared by.
    #[verus_spec(r =>
        ensures
            self.profile.says().language == "yaral"@ && is_read(r) ==> forall|e: Env| #[trigger]
                case_taken(r, e) == letters(how, self.search, e),
    )]
    fn letters(&self, how: Asks) -> Option<Choice<Case>> {
        if how.kept {
            None
        } else {
            self.case_of(how.nocase, None)
        }
    }

    /// The operator that finds a pattern.
    #[verus_spec(r =>
        ensures
            self.profile.says().language == "yaral"@ ==> forall|e: Env| #[trigger]
                asks(r, Within::Regex, e, letters(how, self.search, e)),
    )]
    fn found(&self, how: Asks) -> Op {
        let case = self.letters(how);
        proof_decl! { let ghost chosen = case; }
        let case = match case {
            Some(case) => case,
            None => Choice::of(Case::Exact),
        };
        proof! {
            reveal_strlit("");
            assert(""@ =~= Seq::<char>::empty());
        }
        proof! {
            Case::Exact.lemma_reads();
            Dialect::Re2.lemma_reads();
            Span::Part.lemma_reads();
        }
        proof_decl! { let ghost written = case; }
        let r = Op::Regex(case, Dialect::Re2, "", Span::Part);
        proof! {
            if self.profile.says().language == "yaral"@ {
                assert forall|e: Env| #[trigger] asks(r, Within::Regex, e, letters(how, self.search, e)) by {
                    reveal(asks);
                    assert(case_taken(chosen, e) == case_taken(chosen, e));
                    assert(is_read(chosen) ==> case_taken(chosen, e) == letters(how, self.search, e));
                    assert(is_read(chosen) || chosen == Some(written));
                }
            }
        }
        r
    }

    /// The value that is passed in, compared with what a row has in a column.
    #[verus_spec(r =>
        ensures
            forall|w: World, here: Scope, own: Given, within: Within, case: Case|
                #![trigger true_when(w, r, here, finds(w, within, own, column@, here.row, case))]
                asks(op, within, w.env, case) && here.params.contains_pair("v"@, own)
                    ==> true_when(w, r, here, finds(w, within, own, column@, here.row, case)),
    )]
    fn compared_with(&self, op: Op, column: &str, at: ByteSpan) -> Predicate {
        let given = Term::param("v");
        proof_decl! { let ghost bare_given = given; }
        let given = given.at(self.session.place(at), self.session.via());
        let item = Term::field(column, None);
        proof_decl! { let ghost bare_item = item; }
        let item = item.at(self.session.place(at), self.session.via());
        proof_decl! { let ghost (first, second) = (given, item); }
        let how = How {
            all: false,
            every: None,
            converted: None,
            negated: false,
            missing: Truth::False,
        };
        let values = vec![item];
        proof! { assert(values@ =~= seq![second]); }
        let made = tested(given, op, values, how);
        let r = made.at(self.session.place(at), self.session.via());
        proof! {
            assert forall|w: World, here: Scope, own: Given, within: Within, case: Case|
                #![trigger true_when(w, r, here, finds(w, within, own, column@, here.row, case))]
                asks(op, within, w.env, case) && here.params.contains_pair("v"@, own)
                    implies true_when(w, r, here, finds(w, within, own, column@, here.row, case)) by {
                reveal(asks);
                reveal(finds);
                let u = one(column_of(Given::Map(here.row), column@));
                assert forall|x: means::Term| #[trigger] says_term(first.formal(), x) implies gives(w, x, here, own) by {
                    lemma_dressed_term(first.formal(), bare_given.formal(), x);
                    lemma_param_gives(w, "v"@, here, own);
                }
                assert forall|x: means::Term| #[trigger] says_term(second.formal(), x) implies gives(w, x, here, u) by {
                    lemma_dressed_term(second.formal(), bare_item.formal(), x);
                    lemma_column_gives(w, x, here, column@);
                }
                assert(worth(w, first, here, own));
                assert(worth(w, second, here, u));
                assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, here, finds(w, within, own, column@, here.row, case)) by {
                    lemma_dressed(r.formal(), made.formal(), p);
                    let t = p->Test_0;
                    Case::Exact.lemma_reads();
                    Dialect::Re2.lemma_reads();
                    Span::Part.lemma_reads();
                    lemma_made_so_tells(w, p, first, op, seq![second], how, here, own, seq![u]);
                    assert(how == usual());
                    assert(op_says(op, t.op) && case_says(op, t.case));
                }
            }
        }
        r
    }
}

/// How `in` compares.
#[verus_verify]
#[derive(Clone, Copy)]
struct Asks {
    /// What is written before the list.
    within: Within,
    /// Whether that says all: a column of a data table has a type of its own.
    settled: bool,
    /// Whether `nocase` is written.
    nocase: bool,
    /// Whether letter case is kept, whatever is written: the value is an enum, or has
    /// no letters.
    kept: bool,
}

/// One of three tests, where the query does not say which.
#[verus_spec(r =>
    ensures
        forall|w: World, here: Scope, hold: Seq<bool>|
            hold.len() == 3 && #[trigger] true_when(w, tests[0], here, hold[0]) && #[trigger] true_when(w, tests[1], here, hold[1])
                && #[trigger] true_when(w, tests[2], here, hold[2])
                ==> true_when(w, r, here, hold[picked(w.env, why.name(), 3)]),
)]
fn one_of(why: &Unknown, tests: [Predicate; 3]) -> Predicate {
    proof_decl! { let ghost all = tests@; }
    let [first, second, third] = tests;
    let of = list(vec![first.json(), second.json(), third.json()]);
    proof_decl! { let ghost listed_tests = json(of); }
    let r = Predicate::from_json(object(vec![
        ("open", of),
        ("id", text(&why.id)),
        ("reason", text(&why.reason)),
    ]));
    proof! {
        let written = seq![all[0].formal(), all[1].formal(), all[2].formal()];
        assert(listed_tests->List_0 =~= written);
        assert(r.formal()->Object_0 =~= open_json(*why, listed_tests)->Object_0);
        assert forall|w: World, here: Scope, hold: Seq<bool>|
            hold.len() == 3 && #[trigger] true_when(w, all[0], here, hold[0]) && #[trigger] true_when(w, all[1], here, hold[1])
                && #[trigger] true_when(w, all[2], here, hold[2])
                implies true_when(w, r, here, hold[picked(w.env, why.name(), 3)]) by {
            assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, here, hold[picked(w.env, why.name(), 3)]) by {
                lemma_open_all(*why, written, p);
                let ps = p->Open_0.candidates->0;
                assert(says(written[0], ps[0]) && says(written[1], ps[1]) && says(written[2], ps[2]));
                assert forall|i: int| 0 <= i < ps.len() implies tells(w, #[trigger] ps[i], here, hold[i]) by {
                    assert(i == 0 || i == 1 || i == 2);
                }
                lemma_several_tell(w, p, why.name(), here, hold);
            }
        }
    }
    r
}

verus! {

/// The table and the column that `in` looks in.
pub(super) open spec fn looked_in(right: Part) -> Option<(Text, Text)> {
    match right.is {
        Kind::List(name) => Some((name@, "value"@)),
        Kind::Column(table, column) => Some((table@, column@)),
        _ => None,
    }
}

/// Whether a value can be looked for in these rows: a list or a column of a data table, each
/// row of which has one value there, or none.
pub(super) open spec fn rows_ready(q: Asked, right: Part) -> bool {
    looked_in(right) matches Some((table, column)) && forall|i: int|
        0 <= i < (q.env.references)(table).len() ==> single(
            cell(#[trigger] (q.env.references)(table)[i], column),
        )
}

/// No `any` or `all` is in an `in` that is proved.
proof fn lemma_no_each(part: Part, depth: nat)
    requires
        covered(part, depth),
    ensures
        eachless(part),
{
    if let Kind::In(left, _, right, _) = part.is {
        lemma_eachless(*left);
        if simple(part) {
            lemma_eachless(part);
        } else {
            assert(children(*right).len() == 0);
            assert forall|i: int| 0 <= i < children(part).len() implies eachless(
                #[trigger] children(part)[i],
            ) by {
                assert(children(part)[i] == *left || children(part)[i] == *right);
            }
        }
    }
}

/// Whether [`Lowering::within_list`] is proved of a part: `in` of
/// a side that a proved comparison has too and whose value is proved, and a list or a
/// column of a data table.
pub(super) open spec fn covered(part: Part, depth: nat) -> bool
    decreases part, 3nat,
{
    part.is matches Kind::In(left, _, right, _) && {
        &&& simple(part) || group_call(*left)
        &&& sided(*left) && covered_plain(*left, depth + 1)
        &&& looked_in(*right) is Some
    }
}

/// What `in` needs beside what its left side needs: what ignoring case needs
/// ([`letters_ready`]), with a side that has no letters no text at all, so a date
/// ([`super::kinds::gives_no_letters`]) is left out; the side has one value, and a type that both know; and each row
/// of the list has one, or none.
pub(super) open spec fn list_ready(l: Lowering, q: Asked, part: Part, depth: nat) -> bool {
    part.is matches Kind::In(left, _, right, nocase) ==> {
        &&& letters_ready(l, q, *left, *right, depth, nocase, None)
        &&& l.search || nocase ==> unlettered(l, q, *left) ==> !(one(
            meant(q, *left, depth + 1, None),
        ) is Str)
        &&& known_alike(l, q, *left)
        &&& single(meant(q, *left, depth + 1, None))
        &&& looked_in(*right) matches Some((table, column)) ==> forall|i: int|
            0 <= i < (q.env.references)(table).len() ==> single(
                cell(#[trigger] (q.env.references)(table)[i], column),
            )
    }
}

/// How a row is compared: as is written, or for a column whose type the query does
/// not say, as the type that the environment takes ([`column_within`]).
spec fn taken_within(e: Env, within: Within, settled: bool, table: Text, column: Text) -> Within {
    if settled || within != Within::Plain {
        within
    } else if picked(e, column_type(table, column), 3) == 1 {
        Within::Cidr
    } else if picked(e, column_type(table, column), 3) == 2 {
        Within::Regex
    } else {
        Within::Plain
    }
}

/// The operator of one way to compare.
spec fn op_of(within: Within) -> means::Op {
    match within {
        Within::Plain => means::Op::Eq,
        Within::Cidr => means::Op::Cidr,
        Within::Regex => means::Op::Regex(
            means::Choice::Set(Dialect::Re2),
            Seq::empty(),
            means::Choice::Set(Span::Part),
        ),
    }
}

/// The letter case that a value and a row are compared by.
spec fn letters(how: Asks, search: bool, e: Env) -> Case {
    if how.kept {
        Case::Exact
    } else {
        case_in(e, search, how.nocase)
    }
}

/// Whether an operator compares so, by this letter case.
#[verifier::opaque]
spec fn asks(op: Op, within: Within, e: Env, by: Case) -> bool {
    forall|o: means::Op, case: means::Choice<Case>| #[trigger]
        op_says(op, o) && #[trigger] case_says(op, case) ==> o == op_of(within) && (within
            == Within::Cidr || taken(e, case) == by)
}

/// How the test of a row is put together: what is undecided finds nothing.
spec fn usual() -> How {
    How { all: false, every: None, converted: None, negated: false, missing: Truth::False }
}

/// Whether the test of a row finds a value in what the row has in a column.
#[verifier::opaque]
spec fn finds(w: World, within: Within, own: Given, column: Text, row: Record, case: Case) -> bool {
    passes(
        w.env,
        w.module.tokenizers,
        op_of(within),
        case,
        usual(),
        own,
        seq![one(column_of(Given::Map(row), column))],
    )
}

/// A field has the row's value under its name.
proof fn lemma_column_gives(w: World, x: means::Term, at: Scope, name: Text)
    requires
        x == means::Term::Field(name, None),
    ensures
        gives(w, x, at, one(column_of(Given::Map(at.row), name))),
{
    reveal(opentide_semantics::meaning::term);
    reveal(gives);
}

/// The test of one value with one cell says what `in` means of them.
proof fn lemma_cell_passes(
    e: Env,
    own: Map<Text, Text>,
    within: Within,
    v: Given,
    u: Given,
    case: Case,
)
    requires
        single(v),
        single(u),
        u == one(u),
    ensures
        passes(e, own, op_of(within), case, usual(), v, seq![u]) == member(within, one(v), u, case),
{
    let values = seq![u];
    lemma_one_is_settled(v);
    lemma_compared_ones(values, Elements::Any);
    assert(against(values) =~= values);
    assert(values[0] == u);
    assert(listed(one(v)) =~= seq![one(v)]);
    assert(listed(one(v))[0] == one(v));
    lemma_cell_compared(e, own, within, one(v), u, case);
}

/// One value compared with one cell is true where the cell is that member.
#[verifier::spinoff_prover]
proof fn lemma_cell_compared(
    e: Env,
    own: Map<Text, Text>,
    within: Within,
    v: Given,
    u: Given,
    case: Case,
)
    requires
        single(v),
        single(u),
    ensures
        compare(e, own, asking(op_of(within), case, None), v, u) is True == member(
            within,
            v,
            u,
            case,
        ),
{
    reveal(compare);
    reveal(on_texts);
    match within {
        Within::Plain => {},
        Within::Cidr => {},
        Within::Regex => {},
    }
}

/// The meaning of `in`: whether the value is among those of the list.
#[verifier::spinoff_prover]
proof fn lemma_holds_in(q: Asked, part: Part, depth: nat)
    requires
        covered(part, depth),
        depth < depth_limit(),
    ensures
        part.is matches Kind::In(left, within, right, nocase) && found_among(
            q,
            within,
            one(meant(q, *left, depth + 1, None)),
            right.is,
            case_of_sides(q, nocase, typing(q, *left), Typing::Unknown),
        ) == Some(holds(q, part, depth)),
{
    hide(simple);
    hide(covered_plain);
    hide(found_among);
    if let Kind::In(left, within, right, nocase) = part.is {
        assert(holds(q, part, depth) == atom(q, part, depth, None)) by {
            reveal(covered_plain);
            reveal_with_fuel(holds, 3);
            reveal_with_fuel(holds_tested, 3);
            lemma_simple_has_no_each(*left);
            assert(eaches_of(part) =~= Seq::<Part>::empty());
        }
        assert(found_among(
            q,
            within,
            one(meant(q, *left, depth + 1, None)),
            right.is,
            case_of_sides(q, nocase, typing(q, *left), Typing::Unknown),
        ) is Some) by {
            reveal(found_among);
        }
        reveal_with_fuel(atom, 2);
    }
}

/// A value that is no text is found by any letter case where it is by another.
proof fn lemma_without_letters(q: Asked, within: Within, v: Given, right: Part, c: Case, d: Case)
    requires
        v == one(v),
        !(v is Str),
    ensures
        found_among(q, within, v, right.is, c) == found_among(q, within, v, right.is, d),
{
    assert forall|by: Within, u: Given| #[trigger] member(by, v, u, c) == member(by, v, u, d) by {}
    if let Some((table, column)) = looked_in(right) {
        let rows = (q.env.references)(table);
        let by = if right.is is Column {
            column_within(q, within, table, column)
        } else {
            within
        };
        assert forall|i: int| 0 <= i < rows.len() implies member(
            by,
            v,
            cell(#[trigger] rows[i], column),
            c,
        ) == member(by, v, cell(rows[i], column), d) by {}
    }
}

/// Some row of the table passes exactly when the value is among those of the list.
proof fn lemma_any_found(
    w: World,
    q: Asked,
    within: Within,
    right: Part,
    v: Given,
    of: spec_fn(Record) -> bool,
    case: Case,
)
    requires
        q.env == w.env,
        single(v),
        looked_in(right) matches Some((table, column)) && {
            &&& forall|row: Record| #[trigger]
                of(row) == finds(
                    w,
                    taken_within(w.env, within, right.is is List, table, column),
                    v,
                    column,
                    row,
                    case,
                )
            &&& forall|i: int|
                0 <= i < (q.env.references)(table).len() ==> single(
                    cell(#[trigger] (q.env.references)(table)[i], column),
                )
        },
    ensures
        looked_in(right) matches Some((table, _)) && found_among(q, within, one(v), right.is, case)
            == Some(many(w, table, of) > 0),
{
    reveal(finds);
    if looked_in(right) is Some {
        let (table, column) = looked_in(right)->0;
        let as_type = taken_within(w.env, within, right.is is List, table, column);
        assert(right.is is Column ==> as_type == column_within(q, within, table, column));
        let rows = (q.env.references)(table);
        let kept = rows_of(w, table);
        lemma_some_passed(kept, of, kept.len());
        assert forall|i: int| 0 <= i < rows.len() implies #[trigger] of(kept[i]) == member(
            as_type,
            one(v),
            cell(rows[i], column),
            case,
        ) by {
            assert(kept[i] == stored(rows[i]));
            let u = cell(rows[i], column);
            assert(single(u));
            lemma_one_is_settled(column_of(Given::Map(stored(rows[i])), column));
            lemma_cell_passes(w.env, w.module.tokenizers, as_type, v, u, case);
        }
        if many(w, table, of) > 0 {
            let i = choose|i: int| 0 <= i < kept.len() && #[trigger] of(kept[i]);
            assert(member(as_type, one(v), cell(rows[i], column), case));
        }
        if found_among(q, within, one(v), right.is, case) == Some(true) {
            let i = choose|i: int|
                0 <= i < rows.len() && member(
                    as_type,
                    one(v),
                    cell(#[trigger] rows[i], column),
                    case,
                );
            assert(of(kept[i]));
        }
    }
}

} // verus!
