//! `x IN (FROM …)`: whether a value is in the one column of another query.
//!
//! The query is a plan of its own, evaluated once: its rows, with the one column. A second one
//! has one row: how many rows the query gives, how many of them have no value or several, and
//! the values of the others. A field of several values equals nothing, as in `==`, so it is a
//! null of the list (measured on 9.5.6).
//!
//! Verus: proved in #6287
//!
//! [`Lower::in_queried`] is proved against `meaning::in_column`, in a run that has the column
//! of the query in its second plan (`queried_proof::reads_found`).

use opentide_core::ByteSpan;
use opentide_esql::reading::{Expr, Pipeline, Says};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value};
use vstd::prelude::*;

use super::condition::negated_if;
use super::expr::{Column, Columns, Env, Lower, Stands, pure_of, whole};
#[cfg(verus_keep_ghost)]
use super::fits::{cols_of, keeps, known_of, proved, truth_of};
#[cfg(verus_keep_ghost)]
use super::queried_found::{are_findings, is_findings, lemma_reads_single, lemma_says_none};
#[cfg(verus_keep_ghost)]
use super::queried_proof::{
    found_under, lemma_above, lemma_same_stands, lemma_some, lemma_truth_queried, picked, reads,
    says_above, says_more,
};
#[cfg(verus_keep_ghost)]
use super::queried_told::{both_at, lemma_looks_more, looked_at, looks, reads_field, rows_at};
#[cfg(verus_keep_ghost)]
use super::several_proof::{Run, may_lead, ran};
#[cfg(verus_keep_ghost)]
use super::stages::only_column;
#[cfg(verus_keep_ghost)]
use super::stats_whole::stats_node;
#[cfg(verus_keep_ghost)]
use super::steps::is_begun;
use super::texts;
#[cfg(verus_keep_ghost)]
use super::texts_proof::lemma_choose_one;
#[cfg(verus_keep_ghost)]
use super::united::lemma_known_at;
use super::value::{Ty, Val};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Agg, Aggregate, Argument, Keys, Op, Plan, Predicate, Term};
#[cfg(verus_keep_ghost)]
use crate::made::says;
#[cfg(verus_keep_ghost)]
use crate::session::refers;
#[cfg(verus_keep_ghost)]
use crate::told::worth;
use crate::words::{OnEmpty, Truth};

/// The name of a plan of a query in parentheses, by where it stands in the text: that of its
/// rows, and that of what is found in them.
// unproved(library): `format!`; what it gives has a name
#[verus_verify(external_body)]
#[verus_spec(r => ensures r@ == found_under(at, rows))]
pub(super) fn found_name(at: ByteSpan, rows: bool) -> String {
    let of = if rows { "::rows" } else { "" };
    format!("in::{}{of}", at.start)
}

/// A value, and null for one of several.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, v: Value|
            #![trigger worth(w, of.term, at, v)]
            worth(w, of.term, at, v) && (of.one ==> !(v is List)) ==> worth(w, r, at, picked(of.one, v)),
)]
fn single(of: Val) -> Term {
    if of.one {
        return of.term;
    }
    let alone = texts::single(&of);
    proof_decl! { let ghost (test, had) = (alone, of.term); }
    let cases = vec![(alone, of.term)];
    proof! { assert(cases@ =~= seq![(test, had)]); }
    let r = Term::choose(cases, None);
    proof! {
        assert forall|w: World, at: Scope, v: Value| #[trigger] worth(w, had, at, v)
            implies worth(w, r, at, picked(false, v)) by {
            lemma_choose_one(w, r, test, had, at, super::texts_proof::is_one(false, v), v);
        }
    }
    r
}

/// Whether one of the counts of the row that says what is found is more than none.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, v: Value|
            reads(w, found.formal(), count@, v) ==> #[trigger] says_more(w, r, at, v),
)]
pub(super) fn some(found: &Plan, count: &str) -> Predicate {
    let of = Term::scalar(found.again(), count);
    let none = whole(0);
    proof_decl! { let ghost (counted, zero) = (of, none); }
    let values = vec![none];
    proof! { assert(values@ =~= seq![zero]); }
    let r = Predicate::test(of, Op::Gt, values, Truth::False);
    proof! {
        assert forall|w: World, at: Scope, v: Value| reads(w, found.formal(), count@, v)
            implies #[trigger] says_more(w, r, at, v) by {
            lemma_some(w, r, counted, zero, found.formal(), count@, at, v);
        }
    }
    r
}

/// Whether the row that says what is found counts more rows than nulls: whether a value is
/// there.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, n: Value, m: Value|
            reads(w, found.formal(), "rows"@, n) && reads(w, found.formal(), "nulls"@, m)
                ==> #[trigger] says_above(w, r, at, n, m),
)]
pub(super) fn more_rows(found: &Plan) -> Predicate {
    let rows = Term::scalar(found.again(), "rows");
    let nulls = Term::scalar(found.again(), "nulls");
    proof_decl! { let ghost (counted, other) = (rows, nulls); }
    let values = vec![nulls];
    proof! { assert(values@ =~= seq![other]); }
    let r = Predicate::test(rows, Op::Gt, values, Truth::False);
    proof! {
        assert forall|w: World, at: Scope, n: Value, m: Value|
            reads(w, found.formal(), "rows"@, n) && reads(w, found.formal(), "nulls"@, m)
            implies #[trigger] says_above(w, r, at, n, m) by {
            lemma_above(w, r, counted, other, found.formal(), "rows"@, "nulls"@, at, n, m);
        }
    }
    r
}

#[verus_verify]
impl Lower<'_> {
    /// `x IN (FROM …)`, by what [`Lower::look`] has found before. Only a `WHERE` has one, so a
    /// condition that no `WHERE` has looked for finds it here.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_spec(r =>
        ensures
            keeps(*old(self), *final(self)),
            forall|of: Expr, whole: Stands|
                (of.says matches Says::InQuery(x, n, s) && *x == *left && n == negated && *s == *sub)
                    && proved(of) && whole.choosing == stands.choosing && whole.several == stands.several
                    ==> #[trigger] truth_of(*old(self), r, of, whole),
    )]
    pub(super) fn in_queried(
        &mut self,
        left: &Expr,
        negated: bool,
        sub: &Pipeline,
        stands: Stands,
    ) -> Predicate {
        proof_decl! { let ghost before = *self; }
        let value = self.value(left, stands);
        let name = found_name(sub.at, false);
        if !self.s.has_plan(&name) {
            self.find(sub);
        }
        let found = Plan::named(&name);
        proof_decl! { let ghost (given, node) = (value, found.formal()); }
        let alone = single(value);
        proof_decl! { let ghost asked = alone; }
        let values = Term::scalar(found.again(), "values");
        proof_decl! { let ghost those = values; }
        let values = vec![values];
        proof! { assert(values@ =~= seq![those]); }
        let is = Predicate::test(alone, Op::Eq(None), values, Truth::Unknown);
        let nulls = some(&found, "nulls");
        let open = Predicate::literal(Truth::Unknown);
        proof_decl! { let ghost (is_in, has_null, null) = (is, nulls, open); }
        let unknown = vec![nulls, open];
        proof_decl! { let ghost both = unknown@; }
        let unknown = Predicate::all(unknown);
        proof_decl! { let ghost or_null = unknown; }
        let found_so = vec![is, unknown];
        proof_decl! { let ghost either = found_so@; }
        let found_so = Predicate::some_of(found_so);
        let rows = some(&found, "rows");
        proof_decl! { let ghost (any, has_row) = (found_so, rows); }
        let parts = vec![rows, found_so];
        proof_decl! { let ghost every = parts@; }
        let all = Predicate::all(parts);
        proof_decl! { let ghost whole = all; }
        let r = negated_if(negated, all);
        proof! {
            assert(both =~= seq![has_null, null]);
            assert(either =~= seq![is_in, or_null]);
            assert(every =~= seq![has_row, any]);
            assert forall|of: Expr, as_whole: Stands|
                (of.says matches Says::InQuery(x, n, s) && *x == *left && n == negated && *s == *sub)
                    && proved(of) && as_whole.choosing == stands.choosing && as_whole.several == stands.several
                implies #[trigger] truth_of(before, r, of, as_whole) by {
                lemma_same_stands(before, given, *left, stands, as_whole);
                lemma_truth_queried(
                    before, r, whole, every, any, either, or_null, both, asked, those, given, node,
                    of, *left, negated, *sub, as_whole,
                );
            }
        }
        r
    }

    /// The plans of each query that the condition of a `WHERE` looks in.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_spec(
        ensures
            keeps(*old(self), *final(self)),
            final(self).last_cut == old(self).last_cut,
            looks(
                old(self).text@, old(self).names@, old(self).last_cut, final(self).s.named(), *of,
            ),
    )]
    pub(super) fn look(&mut self, of: &Expr) {
        match &of.says {
            Says::All(parts) | Says::Any(parts) => {
                proof_decl! { let ghost before = *self; }
                let mut i = 0;
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant
                        i <= parts@.len(),
                        before == *old(self),
                        keeps(before, *self),
                        self.last_cut == before.last_cut,
                        forall|k: int| 0 <= k < i ==> looks(
                            before.text@, before.names@, before.last_cut, self.s.named(), #[trigger] parts@[k],
                        ),
                    decreases parts@.len() - i,
                ))]
                while i < parts.len() {
                    proof_decl! { let ghost mid = *self; }
                    self.look(&parts[i]);
                    proof! {
                        assert forall|k: int| 0 <= k < i + 1 implies looks(
                            before.text@, before.names@, before.last_cut, self.s.named(), #[trigger] parts@[k],
                        ) by {
                            if k < i {
                                lemma_looks_more(
                                    before.text@, before.names@, before.last_cut, mid.s.named(), self.s.named(), parts@[k],
                                );
                            }
                        }
                    }
                    i += 1;
                }
            }
            Says::Not(x) => self.look(x),
            Says::InQuery(_, _, sub) => self.find(sub),
            _ => {}
        }
    }

    /// The plans of a query whose one column is looked in.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_spec(
        ensures
            keeps(*old(self), *final(self)),
            final(self).last_cut == old(self).last_cut,
            looked_at(
                old(self).text@, old(self).names@, old(self).last_cut, final(self).s.named(), *sub,
            ),
            final(self).s.alone().contains(found_under(sub.at, true)),
            final(self).s.alone().contains(found_under(sub.at, false)),
    )]
    fn find(&mut self, sub: &Pipeline) {
        let name = found_name(sub.at, false);
        let none = Env {
            columns: Columns(Vec::new()),
            open: false,
            ecs: false,
            clock: false,
            series: false,
        };
        let env = std::mem::replace(&mut self.env, none);
        let last_cut = self.last_cut;
        proof_decl! { let ghost first = *self; }
        let (plan, _) = self.subquery(sub);
        proof_decl! { let ghost (mid, made) = (*self, plan.formal()); }
        let read = self.found_column(sub);
        self.env = env;
        self.last_cut = last_cut;
        let under = found_name(sub.at, true);
        let set = vec![("value".to_owned(), read)];
        proof_decl! { let ghost (column, kept) = (set@, Seq::<String>::empty()); }
        let keep = Vec::new();
        proof! { assert(keep@ =~= kept); }
        let rows = self.s.plan(&under, plan.project(set, keep), true);
        proof_decl! { let ghost input = rows.formal(); }
        let value = Val {
            term: Term::field("value", None),
            ty: Ty::Unknown,
            one: false,
        };
        let again = value.again();
        proof_decl! { let ghost (first_field, field) = (again.term, value.term); }
        let of = single(again);
        proof_decl! { let ghost alone = of; }
        let had = Predicate::present(of);
        proof_decl! { let ghost there = had; }
        let missing = Predicate::not(had);
        proof_decl! { let ghost none = missing; }
        let of = single(value);
        proof_decl! { let ghost read = of; }
        let aggs = vec![
            Aggregate::new("rows", Agg::Rows),
            Aggregate::new("nulls", Agg::Rows).only(missing),
            Aggregate::new("values", Agg::Set(of)),
        ];
        proof_decl! { let ghost three = aggs@; }
        let found = rows.group(Keys::None, aggs, OnEmpty::Row);
        proof_decl! { let ghost node = found.formal(); }
        proof_decl! { let ghost alone_then = self.s.alone(); }
        let _ = self.s.plan(&name, found, true);
        proof! {
            assert(self.s.alone()[alone_then.len() as int] == found_under(sub.at, false));
            assert(self.s.alone()[alone_then.len() - 1] == found_under(sub.at, true));
            lemma_reads_single(first_field, alone);
            lemma_reads_single(field, read);
            lemma_says_none(none, there, alone);
            assert(are_findings(three, read, none));
            assert(stats_node(node, input, Seq::empty(), false, three));
            assert(is_findings(node, found_under(sub.at, true)));
            let (named, i) = (self.s.named(), mid.s.named().len() as int);
            assert(both_at(named, *sub, i, i + 1));
            if may_lead(*sub) {
                let run = choose|run: Run<'_>| #[trigger] ran(run, *sub) && is_begun(run.first, *sub)
                    && run.first.text@ == first.text@ && run.first.s == first.s
                    && run.first.names == first.names && run.first.last_cut == first.last_cut
                    && run.now.env == mid.env && run.now.s == mid.s && run.r == made;
                assert(named.take(i) =~= mid.s.named());
                assert(rows_at(named, run, i, column));
            }
        }
    }

    /// The one column of a query that was lowered last. Elasticsearch refuses a query of
    /// several. Which one it is where the query does not say is asked of the engine.
    #[verus_spec(r =>
        ensures
            forall|name: Text| #[trigger] only_column(cols_of(self.env), name) && !self.env.open
                ==> reads_field(r, cols_of(self.env).known[name].stored),
    )]
    fn found_column(&self, sub: &Pipeline) -> Term {
        let only = if self.env.open {
            None
        } else {
            only_one(&self.env.columns)
        };
        proof! {
            assert forall|name: Text| #[trigger] only_column(cols_of(self.env), name) implies
                only_name(self.env.columns, name) by {}
        }
        if let Some(column) = only {
            return Term::field(&column.stored, None);
        }
        let of = pure_of("IN", vec![Argument::Row]);
        Term::boxed(of).at(self.s.place(sub.at), self.s.via())
    }
}

verus! {

/// Whether all the columns are of one name.
spec fn only_name(columns: Columns, name: Text) -> bool {
    known_of(columns.0@).dom() == set![name]
}

} // verus!

/// The column, where every name is one.
#[verus_spec(r =>
    ensures
        forall|name: Text| #[trigger] only_name(*columns, name) ==> (r matches Some(column)
            && known_of(columns.0@)[name].stored == column.stored@),
)]
fn only_one(columns: &Columns) -> Option<&Column> {
    proof! { reveal_with_fuel(known_of, 1); }
    if columns.0.is_empty() {
        proof! {
            assert forall|name: Text| #[trigger] only_name(*columns, name) implies false by {
                assert(set![name].contains(name));
            }
        }
        return None;
    }
    let first = columns.0[0].0.as_str();
    let mut i = 1;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            1 <= i <= columns.0@.len(),
            first@ == columns.0@[0].0@,
        decreases columns.0@.len() - i,
    ))]
    while i < columns.0.len() {
        if columns.0[i].0.as_str() != first {
            proof! {
                lemma_known_at(columns.0@, columns.0@[i as int].0@);
                lemma_known_at(columns.0@, columns.0@[0].0@);
                assert forall|name: Text| #[trigger] only_name(*columns, name) implies false by {
                    assert(set![name].contains(columns.0@[i as int].0@));
                    assert(set![name].contains(columns.0@[0].0@));
                }
            }
            return None;
        }
        i += 1;
    }
    proof! {
        assert forall|name: Text| #[trigger] only_name(*columns, name) implies known_of(columns.0@)[name].stored
            == columns.0@[0].1.stored@ by {
            assert(set![name].contains(columns.0@[0].0@));
        }
    }
    Some(&columns.0[0].1)
}
