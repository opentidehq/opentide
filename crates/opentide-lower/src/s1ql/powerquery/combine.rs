//! What puts two queries together: `join`, `union`, `lookup`, `dataset` and a
//! subquery.

#[cfg(verus_keep_ghost)]
use super::super::calls::{casting, lemma_cast_made};
use super::super::kind::{Kind, kind_of};
#[cfg(verus_keep_ghost)]
use super::super::meaning::case_of;
#[cfg(verus_keep_ghost)]
use super::flows::{
    after_knows, commands, flows, gives_value, goes_on, has_all, hunting, is_plain, knows,
    lemma_more_flows, lemma_placed_flows, makes, names_of, neat, neat_key, new_table,
};
#[cfg(verus_keep_ghost)]
use super::flows::{carries, hunted, lemma_asked, plain};
#[cfg(verus_keep_ghost)]
use super::found_told::{
    found_one, lemma_dataset, lemma_finds, lemma_found_more, lemma_one_found, taken_read,
};
#[cfg(verus_keep_ghost)]
use super::flows::{Knows, lemma_more_flows, orders};
#[cfg(verus_keep_ghost)]
use super::join_told::{
    Outer, first_says, joined_by, keep_members, keeps_first, lemma_every_case, lemma_first_case,
    lemma_first_query, lemma_join_names, lemma_last_query, lemma_more_orders, lemma_more_ranked,
    lemma_outer_case, listed_of, on_says, per_says, refers_placed, unites, without_says,
};
#[cfg(verus_keep_ghost)]
use super::meaning::combine::has_keys;
#[cfg(verus_keep_ghost)]
use super::whole::box_after;
#[cfg(verus_keep_ghost)]
use crate::told::plans::lemma_node;
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::get;
#[cfg(verus_keep_ghost)]
use super::lookup_arms_told::{
    lemma_key_anycase, lemma_key_cidr, lemma_key_either, lemma_key_glob, lemma_key_text,
};
#[cfg(verus_keep_ghost)]
use super::lookup_body_told::{
    hidden, key_told, lemma_key_told, lemma_lookup, lemma_meets_all, lemma_meets_one, lemma_null,
    lemma_usable_taken, longest, meets_rows, new_names, param, ranged_by, worth_missing,
};
#[cfg(verus_keep_ghost)]
use super::lookup_pattern_told::{
    cut_value, doubled_value, kind_value, lemma_cut_comes, lemma_either_comes, lemma_join_comes,
    lemma_type_comes, lemma_type_test,
};
#[cfg(verus_keep_ghost)]
use super::lookup_read_told::{
    answers_texts, choose_first, lemma_called_worth, lemma_chosen_worth, lemma_cidr_predicate,
    lemma_dressed_worth, lemma_exact_reads, lemma_get_comes, lemma_glob_reads, lemma_int_comes,
    lemma_made_whole, lemma_open_text, lemma_passed_read, lemma_plain_functions, lemma_range_one,
    lemma_split_comes, lemma_text_cast, lemma_truth_one, lemma_whole_predicate, loose_run,
    op_reads, text_asked,
};
#[cfg(verus_keep_ghost)]
use super::lookup_told::{
    code_key, doubled, is_range, lemma_prefix_steps, lemma_printed, loose_pattern, number_of,
    parts_of, strict_pattern, truth,
};
#[cfg(verus_keep_ghost)]
use super::meaning::combine::{
    given_names, has_keys, join_is_box, prefix_length, printed, read_as_texts,
};
#[cfg(verus_keep_ghost)]
use super::meaning::{Flow, Hunted, cell, is_box, on, second};
use super::order::{carried_keys, has, numbered};
#[cfg(verus_keep_ghost)]
use super::order_told::{lemma_count_set, lemma_field_read, reads_column};
use super::rows::named_once;
#[cfg(verus_keep_ghost)]
use super::union_told::{
    all_plain, column_read, given_by, is_ranked, lemma_renamed, lemma_union, read_at, with_carried,
};
#[cfg(verus_keep_ghost)]
use super::rows_told::{key_count, texts_of};
#[cfg(verus_keep_ghost)]
use super::whole::{
    box_after, finds, from_box, from_events, from_query, from_start, grows, lemma_less,
    read_branches, read_hunt, read_stage, read_within,
};
use super::{Keys, Known, Making, Refused};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{
    Agg, Aggregate, Choice, Constant, From, Keys as Per, Limit, Op, Order, Plan, Predicate, Term,
    Why, under,
};
#[cfg(verus_keep_ghost)]
use crate::made::nodes::is_node;
#[cfg(verus_keep_ghost)]
use crate::made::{self, Reads as _, cases_say, says_term, terms_say};
#[cfg(verus_keep_ghost)]
use crate::made::{each, each_pair, lemma_dressed_term, says_plan};
#[cfg(verus_keep_ghost)]
use crate::session::{is_named, refers};
#[cfg(verus_keep_ghost)]
use crate::told::plans::ground;
#[cfg(verus_keep_ghost)]
use crate::told::{lemma_constant_worth, lemma_text_worth, true_when, worth};
use crate::words::{
    As, Case, Dir, Elements, JoinKind, ListKey, MissingKey, OnEmpty, Place, Truth, Wildcards,
};
use opentide_core::ByteSpan;
use opentide_s1ql::hunt::{Branch, Given, How, Join, Keeps, Key, Lookup, Stage, Within};
#[cfg(verus_keep_ghost)]
use opentide_s1ql::hunt::{Does, Start};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Scope, taken};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{self, Text, Value, one};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::Kind as Type;
#[cfg(verus_keep_ghost)]
use opentide_semantics::{function, json as formal, module as means};
use vstd::prelude::*;

/// The different values a subquery gives before SentinelOne tests them with a
/// Bloom filter.
#[verus_verify]
const MOST_VALUES: u32 = 5_000;

/// A query that a `join` takes the first match of.
#[verus_verify]
struct Ranked {
    plan: Plan,
    /// The order of its rows.
    order: Order,
    /// Its columns, where those of its order are beside them.
    names: Option<Vec<String>>,
}

/// The columns that a `lookup` takes.
#[verus_verify]
struct Taken {
    /// The hidden columns, emptied.
    cleared: Vec<(String, Term)>,
    /// The hidden columns, read from the table.
    held: Vec<(String, Term)>,
    /// The columns under their names, read from the hidden ones.
    out: Vec<(String, Term)>,
    names: Vec<String>,
}

#[verus_verify]
impl Making<'_, '_> {
    /// What gives the values that each subquery of a command found: the column of
    /// a plan of its own, which is evaluated once.
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    #[verus_spec(r =>
        requires
            read_within(within@),
        ensures
            grows(*final(self), *old(self)),
            finds(r@, names_of(*final(self)), hunting(*final(self)), within@),
        decreases within@, 5nat,
    )]
    #[expect(clippy::too_many_lines, reason = "most of the lines are its proof")]
    pub(super) fn found(&mut self, within: &[Within]) -> Vec<Term> {
        let mut found: Vec<Term> = Vec::with_capacity(within.len());
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= within@.len(),
                found@.len() == i,
                read_within(within@),
                grows(*self, *old(self)),
                forall|k: int| 0 <= k < i ==> found_one(#[trigger] found@[k], names_of(*self),
                    hunting(*self), within@[k]),
            decreases within@.len() - i,
        ))]
        while i < within.len() {
            proof_decl! { let ghost (start, before) = (names_of(*self), found@); }
            let at = within[i].hunt.at;
            // Measured: the 1,000 rows of a query with no limit are not a
            // subquery's.
            proof! { assert(read_hunt(within@[i as int].hunt)); }
            let (inner, known) = self.pipeline(&within[i].hunt, true);
            let column = known.column(&within[i].column);
            let field = Term::field(&column, None);
            proof_decl! { let ghost bare_field = field.formal(); }
            let read = self.term_at(field, at);
            proof! { lemma_field_read(read, bare_field, column@); }
            proof_decl! { let ghost plain_read = read; }
            // A time is found as the number it is, which is what it is compared as.
            let read = if within[i].counted {
                self.lower(&[]).computed(Some(Kind::Time), read, at)
            } else {
                read
            };
            proof_decl! {
                let ghost (given, col, counted) = (read, column@, within@[i as int].counted);
                let ghost of = hunting(*self);
            }
            proof! {
                assert forall|w: World, here: Scope| #[trigger] worth(w, given, here,
                    taken_read(hunted(ground(w), of), counted, here.row, col)) by {
                    assert(worth(w, plain_read, here, one(cell(here.row, col))));
                }
            }
            let values = Aggregate::new("values", Agg::List(read))
                .at(self.session.place(at), self.session.via());
            proof_decl! { let ghost (count, from) = (values.formal(), inner.formal()); }
            let aggs = vec![values];
            proof! {
                assert(each(aggs@)->List_0 =~= seq![count]);
                assert(each(aggs@) == formal::Json::List(seq![count]));
            }
            let keys: Per<(String, Term)> = Per::None;
            proof_decl! { let ghost (none, held) = (keys, aggs@); }
            let node = inner.group(keys, aggs, OnEmpty::Row);
            proof_decl! { let ghost bare = node.formal(); }
            let all = node.at(self.session.place(at), self.session.via());
            proof_decl! {
                let ghost (listed, less) = (all.formal(), names_of(*self));
                let ghost named = self.session.named();
            }
            let all = self.shared("subquery", all);
            proof_decl! {
                let ghost reference = all.formal();
                let ghost name = choose|name: Text| !is_named(named, name) && name != "main"@
                    && self.session.named() == named.push((name, listed)) && self.session.alone()
                    == less.once.push(name) && #[trigger] refers(reference, name);
                let ghost more = names_of(*self);
            }
            let scalar = Term::scalar(all, "values");
            proof_decl! { let ghost bare_scalar = scalar.formal(); }
            let term = self.term_at(scalar, at);
            proof! {
                assert(has_all(more, less));
                let on = OnEmpty::Row.formal();
                assert(none.of() =~= Seq::empty());
                assert(each_pair(none.of())->List_0 =~= Seq::empty());
                assert(none.options() =~= Seq::empty());
                assert(each(held) == formal::Json::List(seq![count]));
                assert(seq![("input"@, from), ("keys"@, each_pair(none.of()))] + none.options()
                    + seq![("aggs"@, each(held))] + seq![("on_empty"@, on)] =~= seq![
                    ("input"@, from),
                    ("keys"@, formal::Json::List(Seq::empty())),
                    ("aggs"@, formal::Json::List(seq![count])),
                    ("on_empty"@, on),
                ]);
                assert(is_node(bare, "group"@, seq![
                    ("input"@, from),
                    ("keys"@, formal::Json::List(Seq::empty())),
                    ("aggs"@, formal::Json::List(seq![count])),
                    ("on_empty"@, on),
                ]));
                assert forall|x: means::Term| #[trigger] says_term(term.formal(), x) implies (
                    x matches means::Term::Scalar(p, c, params) && says_plan(reference, *p)
                    && c == "values"@ && params.len() == 0) by {
                    lemma_dressed_term(term.formal(), bare_scalar, x);
                }
                lemma_one_found(from, count, bare, listed, reference, term, given, name, less, more,
                    of, knows(known), within@[i as int], col, on);
            }
            found.push(term);
            proof_decl! { let ghost made = names_of(*self); }
            self.session.bound(
                "subquery values",
                Limit::by(From::Engine, MOST_VALUES),
                "SentinelOne tests more different values with a Bloom filter, which can match \
                 others",
            );
            proof! {
                assert(names_of(*self) == made);
                assert(has_all(made, start));
                assert forall|k: int| 0 <= k <= i implies found_one(#[trigger] found@[k],
                    names_of(*self), hunting(*self), within@[k]) by {
                    if k < i {
                        assert(found@[k] == before[k]);
                        lemma_found_more(before[k], start, made, of, within@[k]);
                    }
                }
            }
            i += 1;
        }
        proof! { lemma_finds(found@, names_of(*self), hunting(*self), within@); }
        found
    }

    /// `dataset 'name'` as the source: a table of the tenant. The module names
    /// the columns that the query reads of it.
    #[verus_spec(r =>
        ensures
            forall|start: Start| start matches Start::Table(of, _, all) && of@ == name@ && all@
                == columns@ ==> #[trigger] flows(r.formal(), names_of(*self), hunting(*self),
                new_table(true), from_start(start)),
    )]
    pub(super) fn table(&self, name: &str, columns: &[String], at: ByteSpan) -> Plan {
        // A table without a name is none that can be read.
        if name.is_empty() {
            let r = self.boxed_source("dataset", Why::Unresolved, at);
            proof! {
                assert forall|start: Start| start matches Start::Table(of, _, all) && of@ == name@
                    && all@ == columns@ implies #[trigger] flows(r.formal(), names_of(*self),
                    hunting(*self), new_table(true), from_start(start)) by {
                    assert(name@.len() == 0);
                    lemma_less(
                        r.formal(), names_of(*self), hunting(*self), new_table(true),
                        from_box(), from_start(start),
                    );
                }
            }
            return r;
        }
        let mut read_of: Vec<String> = Vec::with_capacity(columns.len());
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= columns@.len(),
                read_of@.len() == i,
                forall|k: int| 0 <= k < i ==> (#[trigger] read_of@[k])@ == columns@[k]@,
            decreases columns@.len() - i,
        ))]
        while i < columns.len() {
            read_of.push(columns[i].clone());
            i += 1;
        }
        proof_decl! { let ghost listed = each(read_of@); }
        let node = Plan::reference(name, read_of);
        proof_decl! { let ghost (bare, read) = (node.formal(), name@); }
        let r = node.at(self.session.place(at), self.session.via());
        proof! {
            assert(read.len() > 0);
            assert forall|start: Start| start matches Start::Table(of, _, all) && of@ == name@
                && all@ == columns@ implies #[trigger] flows(r.formal(), names_of(*self),
                hunting(*self), new_table(true), from_start(start)) by {
                let (names, of) = (names_of(*self), hunting(*self));
                lemma_dataset(bare, read, listed, names, of, start);
                lemma_placed_flows(r.formal(), bare, names, of, new_table(true), from_start(start));
            }
        }
        r
    }

    /// One query of a `join` or a `union`, giving its columns under the names they
    /// have after.
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    #[verus_spec(r =>
        requires
            read_hunt(of.hunt),
        ensures
            grows(*final(self), *old(self)),
            flows(r.formal(), names_of(*final(self)), hunting(*final(self)), new_table(true),
                given_by(*of, false)),
        decreases of, 5nat,
    )]
    fn branch(&mut self, of: &Branch, at: ByteSpan) -> Plan {
        let (plan, known) = self.pipeline(&of.hunt, false);
        self.renamed(plan, &known, of, false, at)
    }

    /// A query that a `join` takes the first match of: the columns of its order are
    /// beside its own.
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    #[verus_spec(r =>
        requires
            read_hunt(of.hunt),
            all_plain(given_names(*of)),
        ensures
            grows(*final(self), *old(self)),
            is_ranked(r.plan, r.order, r.names, names_of(*final(self)), hunting(*final(self)),
                *of, true),
        decreases of, 5nat,
    )]
    fn ranked(&mut self, of: &Branch, at: ByteSpan) -> Ranked {
        let (plan, mut known) = self.pipeline(&of.hunt, false);
        let has_order = match &known.keys {
            Keys::Columns(columns) => !columns.is_empty(),
            Keys::Grouped(keys) => !keys.is_empty(),
        };
        proof_decl! { let ghost k = knows(known); }
        let plan = self.renamed(plan, &known, of, has_order, at);
        proof_decl! { let ghost (made, plans, hunt) = (plan, names_of(*self), hunting(*self)); }
        proof! {
            if let Keys::Columns(columns) = &known.keys {
                assert forall|n: int| 0 <= n < columns@.len() implies neat_key(
                    (#[trigger] columns@[n]).0@, n) by {
                    let keys = columns@.map_values(|x: (String, Dir)| (x.0@, x.1));
                    assert(keys[n].0 == columns@[n].0@);
                }
            }
        }
        known.keys = Keys::Columns(carried_keys(&known.keys));
        let mut names: Vec<String> = Vec::with_capacity(of.columns.len());
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= of.columns@.len(),
                names@.len() == i,
                forall|j: int| 0 <= j < i ==> (#[trigger] names@[j])@ == of.columns@[j].name@,
            decreases of.columns@.len() - i,
        ))]
        while i < of.columns.len() {
            names.push(of.columns[i].name.clone());
            i += 1;
        }
        let order = self.order(&known, at);
        proof! {
            assert(texts_of(names@) =~= given_names(*of));
            assert(knows(known) == with_carried(k));
            assert(flows(made.formal(), plans, hunt, knows(known), given_by(*of, true)));
        }
        Ranked {
            plan,
            order,
            names: if has_order { Some(names) } else { None },
        }
    }

    /// The columns of a query under the names they have after, and those of its
    /// order where it is asked for. A time that is a number in the result is made the
    /// number it is. Each column is set, also one that keeps its name: a table may hold
    /// more columns than the query gives, and a list of one null is read as none.
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    #[verus_spec(r =>
        requires
            neat(knows(*known)),
            flows(plan.formal(), names_of(*self), hunting(*self), knows(*known),
                from_query(of.hunt, false)),
            ordered ==> all_plain(given_names(*of)),
        ensures
            !ordered ==> flows(r.formal(), names_of(*self), hunting(*self), new_table(true),
                given_by(*of, false)),
            ordered ==> flows(r.formal(), names_of(*self), hunting(*self),
                with_carried(knows(*known)), given_by(*of, true)),
            !ordered && key_count(knows(*known)) == 0 ==> flows(r.formal(), names_of(*self),
                hunting(*self), with_carried(knows(*known)), given_by(*of, true)),
    )]
    fn renamed(
        &self,
        plan: Plan,
        known: &Known,
        of: &Branch,
        ordered: bool,
        at: ByteSpan,
    ) -> Plan {
        proof_decl! {
            let ghost (from, names, hunt, k) =
                (plan.formal(), names_of(*self), hunting(*self), knows(*known));
        }
        let mut set: Vec<(String, Term)> = Vec::with_capacity(of.columns.len());
        let mut keep: Vec<String> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= of.columns@.len(),
                set@.len() == i,
                keep@.len() == 0,
                k == knows(*known),
                names == names_of(*self),
                hunt == hunting(*self),
                forall|j: int|
                    0 <= j < i ==> (#[trigger] set@[j]).0@ == of.columns@[j].name@
                        && column_read(hunt, *of, k, set@[j].1, j),
            decreases of.columns@.len() - i,
        ))]
        while i < of.columns.len() {
            let given = &of.columns[i];
            let column = known.column(&given.from);
            let field = Term::field(&column, None);
            proof_decl! { let ghost bare_field = field.formal(); }
            let read = self.term_at(field, at);
            proof! { lemma_field_read(read, bare_field, column@); }
            proof_decl! { let ghost plain_read = read; }
            let read = if given.counted {
                self.lower(&[]).computed(Some(Kind::Time), read, at)
            } else {
                read
            };
            proof! {
                let (col, counted) = (column@, of.columns@[i as int].counted);
                assert forall|w: World, here: Scope| #[trigger] worth(w, read, here,
                    taken_read(hunted(ground(w), hunt), counted, here.row, col)) by {
                    assert(worth(w, plain_read, here, one(cell(here.row, col))));
                }
                assert(col == read_at(k, of.columns@[i as int].from@));
            }
            set.push((given.name.clone(), read));
            i += 1;
        }
        proof_decl! { let ghost mine = set@; }
        if ordered {
            self.carried(known, &mut set, &mut keep, at);
        }
        proof_decl! { let ghost (all, keeps) = (set@, keep@); }
        proof! {
            let n = of.columns@.len() as int;
            assert(mine.len() == n);
            if ordered {
                assert(all.skip(mine.len() as int) == all.skip(n));
                assert(keeps.skip(0) =~= keeps);
                assert forall|j: int| 0 <= j < n implies #[trigger] all[j] == mine[j] by {
                    assert(all.take(n)[j] == mine[j]);
                }
            }
        }
        let made = plan.project(set, keep);
        proof_decl! { let ghost bare = made.formal(); }
        let r = made.at(self.session.place(at), self.session.via());
        proof! {
            if !ordered {
                lemma_renamed(r.formal(), bare, from, names, hunt, *of, all, keeps, k,
                    new_table(true), false, false);
            }
            if ordered || key_count(k) == 0 {
                lemma_renamed(r.formal(), bare, from, names, hunt, *of, all, keeps, k,
                    with_carried(k), ordered, true);
            }
        }
        r
    }

    /// `union (…), (…)`: the rows of every query.
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    #[verus_spec(r =>
        requires
            read_branches(queries@),
            flows(source.formal(), names_of(*old(self)), hunting(*old(self)),
                knows(*old(known)), from_events()),
        ensures
            grows(*final(self), *old(self)),
            neat(knows(*final(known))),
            forall|start: Start| start matches Start::Union(_, of) && of@ == queries@
                ==> #[trigger] flows(r.formal(), names_of(*final(self)), hunting(*final(self)),
                knows(*final(known)), from_start(start)),
        decreases queries@, 5nat,
    )]
    pub(super) fn union(
        &mut self,
        source: Plan,
        known: &mut Known,
        queries: &[Branch],
        at: ByteSpan,
    ) -> Plan {
        proof_decl! {
            let ghost (before, names, hunt, k) =
                (source.formal(), names_of(*self), hunting(*self), knows(*known));
        }
        if queries.is_empty() {
            let r = self.boxed_stage(source, known, "union", Why::Unsupported, at);
            proof! {
                assert(flows(before, names, hunt, k, from_events()));
                assert forall|start: Start| start matches Start::Union(_, of) && of@ == queries@
                    implies #[trigger] flows(r.formal(), names_of(*self), hunting(*self),
                    knows(*known), from_start(start)) by {
                    lemma_less(r.formal(), names_of(*self), hunting(*self), new_table(true),
                        box_after(from_events()), from_start(start));
                }
            }
            return r;
        }
        let mut plans: Vec<Plan> = Vec::with_capacity(queries.len());
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= queries@.len(),
                plans@.len() == i,
                read_branches(queries@),
                grows(*self, *old(self)),
                forall|j: int| 0 <= j < i ==> flows((#[trigger] plans@[j]).formal(),
                    names_of(*self), hunting(*self), new_table(true), given_by(queries@[j], false)),
            decreases queries@.len() - i,
        ))]
        while i < queries.len() {
            proof_decl! { let ghost (start, made) = (names_of(*self), plans@); }
            proof! { assert(read_hunt(queries@[i as int].hunt)); }
            plans.push(self.branch(&queries[i], at));
            proof! {
                assert forall|j: int| 0 <= j < i + 1 implies flows((#[trigger] plans@[j]).formal(),
                    names_of(*self), hunting(*self), new_table(true),
                    given_by(queries@[j], false)) by {
                    if j < i {
                        assert(plans@[j] == made[j]);
                        lemma_more_flows(made[j].formal(), start, names_of(*self), hunting(*self),
                            new_table(true), given_by(queries@[j], false));
                    }
                }
            }
            i += 1;
        }
        known.new_table();
        known.capped = true;
        proof_decl! { let ghost listed = plans@; }
        let node = Plan::union(plans);
        proof_decl! { let ghost bare = node.formal(); }
        let r = node.at(self.session.place(at), self.session.via());
        proof! {
            assert(knows(*known) == new_table(true));
            assert forall|start: Start| start matches Start::Union(_, of) && of@ == queries@
                implies #[trigger] flows(r.formal(), names_of(*self), hunting(*self),
                knows(*known), from_start(start)) by {
                lemma_union(r.formal(), bare, listed, names_of(*self), hunting(*self), queries@,
                    start);
            }
        }
        r
    }

    /// `join (…), (…) on x`.
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    #[verus_spec(r =>
        requires
            read_branches(of.queries@),
            flows(source.formal(), names_of(*old(self)), hunting(*old(self)),
                knows(*old(known)), from_events()),
        ensures
            grows(*final(self), *old(self)),
            neat(knows(*final(known))),
            flows(r.formal(), names_of(*final(self)), hunting(*final(self)),
                knows(*final(known)), from_start(Start::Join(*of))),
        decreases of, 5nat,
    )]
    pub(super) fn join(&mut self, source: Plan, known: &mut Known, of: &Join) -> Plan {
        let at = of.at;
        if of.queries.len() < 2 || of.on.len() != of.queries.len() || !keyed(of) {
            proof_decl! {
                let ghost (names, hunt) = (names_of(*self), hunting(*self));
                let ghost (before, from) = (knows(*known), source.formal());
            }
            let r = self.boxed_stage(source, known, "join", Why::Unsupported, at);
            proof! {
                assert(flows(from, names, hunt, before, from_events()));
                assert(join_is_box(*of));
                assert forall|s: Hunted, f: Flow| #[trigger] box_after(from_events())(s, f)
                    implies from_start(Start::Join(*of))(s, f) by {}
                lemma_less(r.formal(), names_of(*self), hunting(*self), new_table(true),
                    box_after(from_events()), from_start(Start::Join(*of)));
            }
            return r;
        }
        let mut left = self.branch(&of.queries[0], at);
        proof! {
            lemma_first_query(left.formal(), names_of(*self), hunting(*self), *of);
        }
        // The queries come before the names that putting them together gives.
        let mut rights: Vec<Ranked> = Vec::with_capacity(of.queries.len());
        let mut i = 1;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                1 <= i <= of.queries@.len(),
                rights@.len() == i - 1,
                grows(*self, *old(self)),
                !join_is_box(*of),
                read_branches(of.queries@),
                flows(left.formal(), names_of(*self), hunting(*self), new_table(true),
                    joined_by(*of, 1)),
                forall|j: int|
                    0 <= j < i - 1 ==> is_ranked((#[trigger] rights@[j]).plan, rights@[j].order,
                        rights@[j].names, names_of(*self), hunting(*self), of.queries@[j + 1],
                        !of.every),
            decreases of.queries@.len() - i,
        ))]
        while i < of.queries.len() {
            proof_decl! { let ghost (was, before) = (names_of(*self), rights@); }
            proof! {
                assert(read_hunt(of.queries@[i as int].hunt));
            }
            let right = if of.every {
                let plan = self.branch(&of.queries[i], at);
                proof! {
                    assert(flows(plan.formal(), names_of(*self), hunting(*self), new_table(true),
                        given_by(of.queries@[i as int], false)));
                }
                Ranked {
                    plan,
                    order: Order(Vec::new()),
                    names: None,
                }
            } else {
                proof! { lemma_join_names(*of, i as int); }
                self.ranked(&of.queries[i], at)
            };
            rights.push(right);
            proof! {
                lemma_more_flows(left.formal(), was, names_of(*self), hunting(*self),
                    new_table(true), joined_by(*of, 1));
                assert forall|j: int| 0 <= j < i implies is_ranked((#[trigger] rights@[j]).plan,
                    rights@[j].order, rights@[j].names, names_of(*self), hunting(*self),
                    of.queries@[j + 1], !of.every) by {
                    if j < i - 1 {
                        assert(rights@[j] == before[j]);
                        lemma_more_ranked(before[j].plan, before[j].order, before[j].names, was,
                            names_of(*self), hunting(*self), of.queries@[j + 1], !of.every);
                    }
                }
            }
            i += 1;
        }
        let mut i = 1;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                1 <= i <= of.queries@.len(),
                rights@.len() == of.queries@.len() - i,
                grows(*self, *old(self)),
                !join_is_box(*of),
                flows(left.formal(), names_of(*self), hunting(*self), new_table(true),
                    joined_by(*of, i as int)),
                forall|j: int|
                    0 <= j < of.queries@.len() - i ==> is_ranked((#[trigger] rights@[j]).plan,
                        rights@[j].order, rights@[j].names, names_of(*self), hunting(*self),
                        of.queries@[j + i], !of.every),
            decreases of.queries@.len() - i,
        ))]
        while i < of.queries.len() {
            proof_decl! { let ghost (was, before) = (names_of(*self), rights@); }
            let right = rights.remove(0);
            proof! { assert(right == before[0]); }
            left = self.pair(left, right, of, i);
            proof! {
                assert forall|j: int| 0 <= j < of.queries@.len() - (i + 1) implies is_ranked(
                    (#[trigger] rights@[j]).plan, rights@[j].order, rights@[j].names,
                    names_of(*self), hunting(*self), of.queries@[j + (i + 1)], !of.every) by {
                    assert(rights@[j] == before[j + 1]);
                    lemma_more_ranked(before[j + 1].plan, before[j + 1].order,
                        before[j + 1].names, was, names_of(*self), hunting(*self),
                        of.queries@[j + 1 + i], !of.every);
                }
            }
            i += 1;
        }
        known.new_table();
        known.capped = true;
        proof! { lemma_last_query(left.formal(), names_of(*self), hunting(*self), *of); }
        left
    }

    /// The rows so far joined with the query at `i` on their keys. Without `sql` a row
    /// takes the first that matches it.
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    #[verus_spec(r =>
        requires
            1 <= i < of.queries@.len(),
            !join_is_box(*of),
            flows(left.formal(), names_of(*old(self)), hunting(*old(self)), new_table(true),
                joined_by(*of, i as int)),
            is_ranked(right.plan, right.order, right.names, names_of(*old(self)),
                hunting(*old(self)), of.queries@[i as int], !of.every),
        ensures
            grows(*final(self), *old(self)),
            flows(r.formal(), names_of(*final(self)), hunting(*final(self)), new_table(true),
                joined_by(*of, i + 1)),
    )]
    fn pair(&mut self, left: Plan, right: Ranked, of: &Join, i: usize) -> Plan {
        let at = of.at;
        let every = of.every;
        proof! {
            assert(has_keys(*of, i as int));
            assert(has_keys(*of, 0));
        }
        let (left_keys, right_keys) = (&of.on[0], &of.on[i]);
        let kind = match of.keeps {
            Keeps::None => JoinKind::Inner,
            Keeps::Left => JoinKind::Left,
            Keeps::Both => JoinKind::Full,
        };
        // An outer join that takes one match still keeps each row of the right
        // that matches none.
        let outer = matches!(kind, JoinKind::Full) && !every;
        let Ranked {
            plan: right,
            order,
            names,
        } = right;
        proof_decl! {
            let ghost (before, hunt) = (names_of(*self), hunting(*self));
            let ghost (left_said, right_said) = (left.formal(), right.formal());
            let ghost branch = of.queries@[i as int];
            let ghost ordered = !every;
            let ghost known = choose|known: Knows| #[trigger]
                flows(right_said, before, hunt, known, given_by(branch, ordered))
                    && (!every ==> orders(order, before, hunt, known));
            let ghost mut mid = before;
            let ghost mut left_plan = Seq::<char>::empty();
            let ghost mut right_plan = Seq::<char>::empty();
        }
        let (left, right) = if outer {
            proof_decl! { let ghost was = self.session.named(); }
            let left = self.shared("join", left);
            proof! {
                mid = names_of(*self);
                left_plan = choose|name: Text| !is_named(was, name) && name != "main"@
                    && self.session.named() == was.push((name, left_said))
                    && self.session.alone() == before.once.push(name)
                    && #[trigger] refers(left.formal(), name);
            }
            proof_decl! { let ghost was = self.session.named(); }
            let right = self.shared("join", right);
            proof! {
                right_plan = choose|name: Text| !is_named(was, name) && name != "main"@
                    && self.session.named() == was.push((name, right_said))
                    && self.session.alone() == mid.once.push(name)
                    && #[trigger] refers(right.formal(), name);
            }
            (left, right)
        } else {
            (left, right)
        };
        proof_decl! {
            let ghost after = names_of(*self);
            let ghost (left_read, right_read) = (left.formal(), right.formal());
        }
        let (left_name, right_name) = (reference(&left), reference(&right));
        let listed = match &names {
            Some(names) => Some(names.as_slice()),
            None => None,
        };
        proof_decl! { let ghost columns = listed_of(listed); }
        let right = if every {
            right
        } else {
            self.first_of(right, order, listed, right_keys, at)
        };
        let kind = if outer { JoinKind::Left } else { kind };
        let on = self.on(left_keys, right_keys, at);
        proof_decl! { let ghost (keyed_on, first) = (on, right.formal()); }
        let joined = Plan::join(kind, left, right, on);
        proof_decl! { let ghost joined_bare = joined.formal(); }
        let joined = joined.at(self.session.place(at), self.session.via());
        let (Some(left_name), Some(right_name), true) = (left_name, right_name, outer) else {
            proof! {
                assert(!outer);
                if every {
                    lemma_every_case(joined.formal(), joined_bare, left_said, right_said,
                        keyed_on, before, hunt, *of, i as int, known);
                } else {
                    lemma_first_case(joined.formal(), joined_bare, left_said, right_said, first,
                        order, columns, keyed_on, before, hunt, *of, i as int, known);
                }
            }
            return joined;
        };
        let on = self.on(right_keys, left_keys, at);
        proof_decl! { let ghost back = on; }
        let right = Plan::named(&right_name);
        proof_decl! { let ghost right_bare = right.formal(); }
        let right = right.at(self.session.place(at), self.session.via());
        proof_decl! { let ghost again = right.formal(); }
        let rest = self.without_order(right, listed, at);
        proof_decl! { let ghost rest_said = rest.formal(); }
        let other = Plan::named(&left_name);
        proof_decl! { let ghost left_bare = other.formal(); }
        let other = other.at(self.session.place(at), self.session.via());
        proof_decl! { let ghost left_again = other.formal(); }
        let alone = Plan::join(JoinKind::Anti, rest, other, on);
        proof_decl! { let ghost alone_bare = alone.formal(); }
        let alone = alone.at(self.session.place(at), self.session.via());
        proof_decl! { let ghost (one, two) = (joined.formal(), alone.formal()); }
        let parts = vec![joined, alone];
        proof! { assert(each(parts@)->List_0 =~= seq![one, two]); }
        let node = Plan::union(parts);
        proof_decl! { let ghost bare = node.formal(); }
        let r = node.at(self.session.place(at), self.session.via());
        proof! {
            let o = Outer {
                left: left_said,
                right: right_said,
                left_ref: left_read,
                right_ref: right_read,
                first,
                joined: one,
                joined_bare,
                right_again: again,
                right_alone: rest_said,
                left_again,
                alone: two,
                alone_bare,
            };
            assert(refers(left_bare, left_plan));
            assert(refers(right_bare, right_plan));
            assert(refers_placed(left_again, left_plan));
            assert(refers_placed(again, right_plan));
            assert(unites(r.formal(), one, two));
            assert(has_all(mid, before));
            assert(has_all(after, mid));
            lemma_more_flows(right_said, before, mid, hunt, known, given_by(branch, true));
            lemma_more_orders(order, before, after, hunt, known);
            lemma_outer_case(r.formal(), o, left_plan, right_plan, order, columns, keyed_on, back,
                before, mid, after, hunt, *of, i as int, known);
        }
        r
    }

    /// Of each value of the keys the first row of a table, in its order, without the columns
    /// of that order.
    #[verus_spec(r =>
        ensures
            first_says(r.formal(), right.formal(), order, listed_of(names), keys@),
    )]
    fn first_of(
        &self,
        right: Plan,
        order: Order,
        names: Option<&[String]>,
        keys: &[String],
        at: ByteSpan,
    ) -> Plan {
        let mut per: Vec<Term> = Vec::with_capacity(keys.len());
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= keys@.len(),
                per@.len() == i,
                forall|k: int| 0 <= k < i ==> reads_column(#[trigger] per@[k], keys@[k]@),
            decreases keys@.len() - i,
        ))]
        while i < keys.len() {
            let field = Term::field(&keys[i], None);
            proof_decl! { let ghost bare = field.formal(); }
            let read = self.term_at(field, at);
            proof! { lemma_field_read(read, bare, keys@[i as int]@); }
            per.push(read);
            i += 1;
        }
        let by: Per<Term> = Per::by(per, MissingKey::Same);
        proof_decl! { let ghost (from, said) = (right.formal(), by); }
        let node = right.keep(Limit::by(From::Engine, 1), by, order);
        proof_decl! { let ghost bare = node.formal(); }
        let first = node.at(self.session.place(at), self.session.via());
        proof_decl! { let ghost kept = first.formal(); }
        proof! {
            assert(per_says(said, keys@));
            assert(is_node(bare, "keep"@, keep_members(from, said, order)));
            assert(keeps_first(kept, from, order, keys@));
        }
        self.without_order(first, names, at)
    }

    /// A table with these columns alone, without those of its order.
    #[verus_spec(r =>
        ensures
            without_says(r.formal(), plan.formal(), listed_of(names)),
    )]
    fn without_order(&self, plan: Plan, names: Option<&[String]>, at: ByteSpan) -> Plan {
        let Some(names) = names else {
            return plan;
        };
        let mut keep: Vec<String> = Vec::with_capacity(names.len());
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= names@.len(),
                keep@.len() == i,
                forall|k: int| 0 <= k < i ==> (#[trigger] keep@[k])@ == names@[k]@,
            decreases names@.len() - i,
        ))]
        while i < names.len() {
            keep.push(names[i].clone());
            i += 1;
        }
        let set: Vec<(String, Term)> = Vec::new();
        proof_decl! { let ghost (from, listed, none) = (plan.formal(), keep@, set@); }
        let node = plan.project(set, keep);
        proof_decl! { let ghost bare = node.formal(); }
        let r = node.at(self.session.place(at), self.session.via());
        proof! {
            assert(none =~= Seq::<(String, Term)>::empty());
            assert(each(listed)->List_0 =~= each(names@)->List_0);
            assert(each(listed) == each(names@));
        }
        r
    }

    #[verus_spec(r =>
        requires
            left@.len() == right@.len(),
        ensures
            on_says(r, left@, right@),
    )]
    fn on(&self, left: &[String], right: &[String], at: ByteSpan) -> Per<(Term, Term)> {
        let mut pairs: Vec<(Term, Term)> = Vec::with_capacity(left.len());
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= left@.len(),
                left@.len() == right@.len(),
                pairs@.len() == i,
                forall|k: int|
                    0 <= k < i ==> reads_column((#[trigger] pairs@[k]).0, left@[k]@)
                        && reads_column(pairs@[k].1, right@[k]@),
            decreases left@.len() - i,
        ))]
        while i < left.len() && i < right.len() {
            let field = Term::field(&left[i], None);
            proof_decl! { let ghost bare = field.formal(); }
            let one = self.term_at(field, at);
            proof! { lemma_field_read(one, bare, left@[i as int]@); }
            let field = Term::field(&right[i], None);
            proof_decl! { let ghost bare = field.formal(); }
            let other = self.term_at(field, at);
            proof! { lemma_field_read(other, bare, right@[i as int]@); }
            pairs.push((one, other));
            i += 1;
        }
        if pairs.is_empty() {
            return Per::None;
        }
        // A key is a column of a table, which holds one value.
        Per::By(
            pairs,
            Choice::of(MissingKey::Same),
            Some(Choice::of(ListKey::Whole)),
        )
    }

    /// What a `lookup` passes in of a row of the query, the test of a row of the table, and
    /// its order.
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    #[verus_spec(r =>
        requires
            by@.len() > 0,
        ensures
            goes_on(*final(self), *old(self)),
            r.0@.len() == by@.len(),
            forall|k: int| 0 <= k < by@.len() ==> (#[trigger] r.0@[k]).0@ == param(k),
            forall|k: int|
                0 <= k < by@.len() ==> gives_value(*final(self), found@, (#[trigger] r.0@[k]).1,
                    by@[k].value),
            meets_rows(names_of(*final(self)), hunting(*final(self)), by@, r.1),
            ranged_by(r.2, by@, by@.len() as int),
    )]
    fn lookup_keys(
        &mut self,
        by: &[Key],
        found: &[Term],
        at: ByteSpan,
    ) -> (Vec<(String, Term)>, Predicate, Order) {
        proof_decl! { let ghost (all_names, hunt) = (names_of(*self), hunting(*self)); }
        let mut params: Vec<(String, Term)> = Vec::new();
        let mut tests: Vec<Predicate> = Vec::new();
        let mut order = Order(Vec::new());
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= by@.len(),
                params@.len() == i,
                tests@.len() == i,
                goes_on(*self, *old(self)),
                names_of(*self) == all_names,
                hunting(*self) == hunt,
                forall|k: int| 0 <= k < i ==> (#[trigger] params@[k]).0@ == param(k),
                forall|k: int|
                    0 <= k < i ==> gives_value(*self, found@, (#[trigger] params@[k]).1,
                        by@[k].value),
                forall|k: int|
                    0 <= k < i ==> key_told(all_names, hunt, by@[k], param(k),
                        #[trigger] tests@[k]),
                ranged_by(order, by@, i as int),
            decreases by@.len() - i,
        ))]
        while i < by.len() {
            let key: &Key = &by[i];
            let param = numbered("k", i);
            proof_decl! { let ghost (was, before, tested) = (*self, params@, tests@); }
            params.push((param.clone(), self.computed(&key.value, found)));
            let is_string = matches!(kind_of(&key.value), Some(Kind::Text));
            let test = self.key_test(&key.column, key.how, &param, is_string, at);
            proof! {
                assert forall|w: World, here: Scope, v: Value|
                    #![trigger carries(w, all_names), here.params.contains_pair(param@, v)]
                    carries(w, all_names) && plain(here) && here.params.contains_pair(param@, v)
                        implies true_when(w, test, here, code_key(hunted(ground(w), hunt), key.how,
                            is_string, case_of(on(hunted(ground(w), hunt), here.row,
                            Seq::empty()), false), v, cell(here.row, key.column@))) by {
                    assert(carries(w, names_of(*self)));
                }
                lemma_key_told(test, all_names, hunt, by@[i as int], param@, is_string);
            }
            tests.push(test);
            if matches!(key.how, How::Cidr) {
                order = self.longest_prefix(&key.column, at);
                proof! { assert(longest(order, by@[i as int].column@)); }
            }
            proof! {
                assert forall|k: int| 0 <= k < i + 1 implies gives_value(*self, found@,
                    (#[trigger] params@[k]).1, by@[k].value) by {
                    if k < i {
                        assert(params@[k] == before[k]);
                        assert(gives_value(was, found@, before[k].1, by@[k].value));
                    }
                }
            }
            i += 1;
        }
        proof_decl! { let ghost listed = tests@; }
        let one = if tests.len() == 1 { tests.pop() } else { None };
        let meets = match one {
            Some(one) => {
                proof! { lemma_meets_one(all_names, hunt, by@, one); }
                one
            }
            None => {
                let every = Predicate::all(tests);
                proof_decl! { let ghost bare = every; }
                let r = self.pred_at(every, at);
                proof! { lemma_meets_all(all_names, hunt, by@, listed, bare, r); }
                r
            }
        };
        (params, meets, order)
    }

    /// The columns that a `lookup` takes, under hidden names and then their own.
    #[verus_spec(r =>
        ensures
            r.names@.len() == taken@.len(),
            r.cleared@.len() == taken@.len(),
            r.held@.len() == taken@.len(),
            r.out@.len() == taken@.len(),
            forall|k: int| 0 <= k < taken@.len() ==> (#[trigger] r.names@[k])@ == taken@[k].1@,
            forall|k: int|
                0 <= k < taken@.len() ==> (#[trigger] r.cleared@[k]).0@ == hidden(k)
                    && worth_missing(r.cleared@[k].1),
            forall|k: int|
                0 <= k < taken@.len() ==> (#[trigger] r.held@[k]).0@ == hidden(k)
                    && reads_column(r.held@[k].1, taken@[k].0@),
            forall|k: int|
                0 <= k < taken@.len() ==> (#[trigger] r.out@[k]).0@ == taken@[k].1@
                    && reads_column(r.out@[k].1, hidden(k)),
    )]
    fn taken_columns(&self, taken: &[(String, String)], at: ByteSpan) -> Taken {
        let mut held: Vec<(String, Term)> = Vec::new();
        let mut out: Vec<(String, Term)> = Vec::new();
        let mut names: Vec<String> = Vec::new();
        // The hidden columns keep their values where a row of the query takes none or a null
        // one, and a `lookup` before this one wrote the same names: they start as null.
        let mut cleared: Vec<(String, Term)> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= taken@.len(),
                held@.len() == i,
                out@.len() == i,
                names@.len() == i,
                cleared@.len() == i,
                forall|k: int| 0 <= k < i ==> (#[trigger] names@[k])@ == taken@[k].1@,
                forall|k: int|
                    0 <= k < i ==> (#[trigger] cleared@[k]).0@ == hidden(k)
                        && worth_missing(cleared@[k].1),
                forall|k: int|
                    0 <= k < i ==> (#[trigger] held@[k]).0@ == hidden(k)
                        && reads_column(held@[k].1, taken@[k].0@),
                forall|k: int|
                    0 <= k < i ==> (#[trigger] out@[k]).0@ == taken@[k].1@
                        && reads_column(out@[k].1, hidden(k)),
            decreases taken@.len() - i,
        ))]
        while i < taken.len() {
            let column = &taken[i].0;
            let name = &taken[i].1;
            let hidden = numbered("$lookup", i);
            let null = Term::constant(Constant::Missing);
            proof_decl! { let ghost bare_null = null; }
            let null = self.term_at(null, at);
            proof! { lemma_null(null, bare_null); }
            cleared.push((hidden.clone(), null));
            let field = Term::field(column, None);
            proof_decl! { let ghost bare_held = field.formal(); }
            let read = self.term_at(field, at);
            proof! { lemma_field_read(read, bare_held, column@); }
            held.push((hidden.clone(), read));
            let field = Term::field(&hidden, None);
            proof_decl! { let ghost bare_out = field.formal(); }
            let read = self.term_at(field, at);
            proof! { lemma_field_read(read, bare_out, hidden@); }
            out.push((name.clone(), read));
            names.push(name.clone());
            i += 1;
        }
        Taken {
            cleared,
            held,
            out,
            names,
        }
    }

    /// `lookup a, b from table by key = value`: the columns of the first row of
    /// the table that matches, null where none does.
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    #[verus_spec(r =>
        requires
            neat(knows(*old(known))),
            read_stage(*stage),
            stage.does == Does::Lookup(*of),
        ensures
            goes_on(*final(self), *old(self)),
            match r {
                Ok(made) => {
                    &&& forall|before: Flow| !is_box(*stage, before)
                    &&& neat(knows(*final(known)))
                    &&& neat(after_knows(knows(*final(known)), stage.does))
                    &&& makes(made.formal(), plan.formal(), names_of(*final(self)), found@,
                        commands(hunting(*final(self)), *stage, knows(*old(known)),
                            after_knows(knows(*final(known)), stage.does)))
                },
                Err((same, _, _)) => {
                    &&& same == plan
                    &&& knows(*final(known)) == knows(*old(known))
                    &&& forall|before: Flow| is_box(*stage, before)
                },
            },
    )]
    pub(super) fn lookup(
        &mut self,
        plan: Plan,
        known: &mut Known,
        stage: &Stage,
        of: &Lookup,
        found: &[Term],
    ) -> Result<Plan, Refused> {
        let at = stage.at;
        let mut names: Vec<String> = Vec::with_capacity(of.taken.len());
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= of.taken@.len(),
                names@.len() == i,
                forall|k: int| 0 <= k < i ==> (#[trigger] names@[k])@ == of.taken@[k].1@,
            decreases of.taken@.len() - i,
        ))]
        while i < of.taken.len() {
            names.push(of.taken[i].1.clone());
            i += 1;
        }
        proof! { assert(names@.map_values(|n: String| n@) =~= new_names(*of)); }
        if of.by.is_empty() || !named_once(&names) {
            return Err((plan, "lookup", Why::Unsupported));
        }
        proof_decl! { let ghost (from, k) = (plan.formal(), knows(*known)); }
        let plan = self.windowed(plan, known, stage, found);
        proof_decl! {
            let ghost (wide, l) = (plan.formal(), knows(*known));
            let ghost (all_names, hunt) = (names_of(*self), hunting(*self));
        }
        let columns = read_columns(&of.by, &of.taken);
        let (params, meets, order) = self.lookup_keys(&of.by, found, at);
        let Taken {
            cleared,
            held,
            out,
            names,
        } = self.taken_columns(&of.taken, at);
        proof_decl! { let ghost (emptied, taken_held, given) = (cleared@, held@, out@); }
        proof! {
            assert forall|j: int| 0 <= j < names@.len() implies is_plain((#[trigger] names@[j])@)
                by {
                lemma_usable_taken(*of, j);
            }
        }
        let plan = self.shield(plan, known, &names, at);
        proof_decl! { let ghost (shielded, m) = (plan.formal(), knows(*known)); }
        let made = plan.map(cleared);
        proof_decl! { let ghost cleared_bare = made.formal(); }
        let plan = made.at(self.session.place(at), self.session.via());
        proof_decl! { let ghost (cleared_j, listed_columns) = (plan.formal(), columns@); }
        let node = Plan::reference(&of.table, columns);
        proof_decl! { let ghost ref_bare = node.formal(); }
        let node = node.at(self.session.place(at), self.session.via());
        proof_decl! { let ghost (ref_j, passing) = (node.formal(), meets); }
        let node = node.filter(meets);
        proof_decl! { let ghost filt_bare = node.formal(); }
        let node = node.at(self.session.place(at), self.session.via());
        proof_decl! { let ghost (filt_j, ordered) = (node.formal(), order); }
        let most = Limit::by(From::Engine, 1);
        proof_decl! { let ghost count = most.formal(); }
        let node = node.keep(most, Per::None, order);
        proof_decl! { let ghost keep_bare = node.formal(); }
        proof! {
            let none_of = Seq::<Term>::empty();
            assert(Per::<Term>::None.of() =~= none_of);
            assert(Per::<Term>::None.options() =~= Seq::empty());
            assert(seq![("input"@, filt_j), ("n"@, count), ("per"@, made::each(none_of))]
                + Seq::empty() + seq![("order"@, ordered.formal())] =~= seq![("input"@, filt_j),
                ("n"@, count), ("per"@, made::each(none_of)), ("order"@, ordered.formal())]);
        }
        let node = node.at(self.session.place(at), self.session.via());
        proof_decl! { let ghost keep_j = node.formal(); }
        let empty: Vec<String> = Vec::new();
        proof_decl! { let ghost none = empty@; }
        let node = node.project(held, empty);
        proof_decl! { let ghost proj_bare = node.formal(); }
        let row = node.at(self.session.place(at), self.session.via());
        proof_decl! { let ghost (proj_j, passed) = (row.formal(), params@); }
        let node = plan.apply(params, row, true);
        proof_decl! { let ghost app_bare = node.formal(); }
        let node = node.at(self.session.place(at), self.session.via());
        proof_decl! { let ghost app_j = node.formal(); }
        let node = node.map(out);
        proof_decl! { let ghost out_bare = node.formal(); }
        let r = node.at(self.session.place(at), self.session.via());
        proof! {
            lemma_count_set(1, From::Engine, count);
            lemma_lookup(r.formal(), out_bare, app_j, app_bare, cleared_j, cleared_bare,
                shielded, wide, from, all_names, found@, hunt, *stage, *of, k, l, m, names@,
                listed_columns, passed, passing, ordered, emptied, taken_held, given, none, count,
                ref_bare, ref_j, filt_bare, filt_j, keep_bare, keep_j, proj_bare, proj_j);
        }
        Ok(r)
    }

    /// Whether a row of the table is one for the value, which may be known to be
    /// a text.
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    #[verus_spec(r =>
        ensures
            forall|w: World, here: Scope, v: Value|
                #![trigger carries(w, names_of(*self)), here.params.contains_pair(param@, v)]
                carries(w, names_of(*self)) && plain(here) && here.params.contains_pair(param@, v)
                    ==> true_when(w, r, here, code_key(hunted(ground(w), hunting(*self)), how,
                        is_string, case_of(on(hunted(ground(w), hunting(*self)), here.row,
                        Seq::empty()), false), v, cell(here.row, column@))),
    )]
    #[expect(clippy::too_many_lines, reason = "most of the lines are its proof")]
    fn key_test(
        &self,
        column: &str,
        how: How,
        param: &str,
        is_string: bool,
        at: ByteSpan,
    ) -> Predicate {
        let field = Term::field(column, None);
        proof_decl! { let ghost bare_held = field.formal(); }
        let held = self.term_at(field, at);
        let passed = Term::param(param);
        proof_decl! { let ghost bare_value = passed.formal(); }
        let value = self.term_at(passed, at);
        proof_decl! {
            let ghost (h, v_term, names) = (held, value, names_of(*self));
            let ghost of = hunting(*self);
        }
        proof! {
            lemma_field_read(h, bare_held, column@);
            lemma_passed_read(v_term, bare_value, param@);
        }
        match how {
            How::Exact if is_string => {
                let values = vec![value];
                proof_decl! { let ghost listed = values@; }
                let test = Predicate::test(held, Op::Eq(None), values, Truth::False);
                proof_decl! { let ghost first = test.formal(); }
                proof! {
                    assert(made::each(listed)->List_0 =~= seq![v_term.formal()]);
                }
                let test = test.elements(Elements::Whole);
                // Measured and documented: null matches null.
                proof_decl! { let ghost whole = test.formal(); }
                let both = test.both_missing(Truth::True);
                proof_decl! { let ghost made = both.formal(); }
                let r = self.pred_at(both, at);
                proof! {
                    lemma_key_text(r, first, whole, made, h, v_term, names, of, param@, column@);
                }
                r
            }
            How::Exact => {
                // A table of a CSV file holds texts.
                let why = self.session.unknown("lookup-key-type");
                let of_held = vec![held.again()];
                proof_decl! { let ghost held_args = of_held@; }
                let call = Term::call("cast", of_held);
                proof_decl! { let ghost call_held = call.formal(); }
                let made_held = call.with("to", "string");
                proof_decl! { let ghost bare_held_text = made_held; }
                proof_decl! { let ghost made_held_json = made_held.formal(); }
                let held_text = self.term_at(made_held, at);
                let of_value = vec![value.again()];
                proof_decl! { let ghost value_args = of_value@; }
                let call = Term::call("cast", of_value);
                proof_decl! { let ghost call_value = call.formal(); }
                let made_value = call.with("to", "string");
                proof_decl! { let ghost made_value_json = made_value.formal(); }
                proof_decl! { let ghost bare_value_text = made_value; }
                let value_text = self.term_at(made_value, at);
                proof_decl! { let ghost (ht, vt) = (held_text, value_text); }
                let strict = self.both_or_equal(held, value, at);
                let loose = self.both_or_equal(held_text, value_text, at);
                proof_decl! { let ghost (a, b) = (strict, loose); }
                let open = Predicate::open(&why, strict, loose);
                proof_decl! { let ghost made = open.formal(); }
                let r = self.pred_at(open, at);
                proof! {
                    assert forall|w: World| #[trigger] carries(w, names) implies why.name()
                        == "powerquery"@ + seq![':'] + "lookup-key-type"@ by {
                        assert((names.given)(ground(w)));
                    }
                    lemma_key_either(r, made, why, a, b, h, v_term, ht, vt, bare_held_text,
                        call_held, held_args, bare_value_text, call_value, value_args, names, of,
                        param@, column@);
                }
                r
            }
            How::Anycase => {
                let lower = self.lower(&[]);
                let case = lower.folding(false);
                proof_decl! { let ghost cased = case; }
                let op = Op::Eq(Some(case));
                proof_decl! { let ghost o = op; }
                let values = vec![value];
                proof_decl! { let ghost listed = values@; }
                let test = Predicate::test(held, op, values, Truth::False);
                proof_decl! { let ghost first = test.formal(); }
                proof! {
                    assert(made::each(listed)->List_0 =~= seq![v_term.formal()]);
                }
                let test = test.elements(Elements::Whole);
                proof! { lemma_made_whole(test.formal(), h.formal(), o, v_term.formal()); }
                proof_decl! { let ghost made = test.formal(); }
                let r = self.number_as_text(test, None, is_string, at);
                proof! {
                    assert forall|w: World, here: Scope, c: means::Choice<Case>|
                        #![trigger carries(w, names), taken(w.env, c), here.row]
                        carries(w, names) && plain(here)
                            && opentide_semantics::form::option::<Case>(cased.formal()) == Some(c)
                            implies taken(w.env, c)
                            == case_of(on(hunted(ground(w), of), here.row, Seq::empty()), false)
                    by {
                        lemma_asked(lower, of, w, here, Seq::empty());
                        assert(lower.fits(on(hunted(ground(w), of), here.row, Seq::empty()), w,
                            here));
                    }
                    lemma_key_anycase(r, cased.formal(), o, made, h, v_term, names, of, is_string,
                        param@, column@);
                }
                r
            }
            How::Wildcard => {
                // The pattern is the table's: `%` and `_`, and a `\` is itself.
                let why = self.session.unknown("wildcard-key-case");
                let case = Choice::open(&why, Case::Exact, Case::Ascii);
                let op = Op::Glob(case, Wildcards::Sql);
                proof_decl! { let ghost o = op; }
                let copy = held.again();
                proof_decl! { let ghost given = copy; }
                let pattern = self.pattern(copy, at);
                proof_decl! { let ghost p_term = pattern; }
                let values = vec![pattern];
                proof_decl! { let ghost listed = values@; }
                let test = Predicate::test(value.again(), op, values, Truth::False);
                proof_decl! { let ghost first = test.formal(); }
                proof! {
                    assert(made::each(listed)->List_0 =~= seq![p_term.formal()]);
                }
                let test = test.elements(Elements::Whole);
                proof! { lemma_made_whole(test.formal(), v_term.formal(), o, p_term.formal()); }
                proof_decl! {
                    let ghost made = test.formal();
                    let ghost mut made_loose = made;
                    let ghost mut o2 = o;
                    let ghost mut l_term = p_term;
                }
                let texts = if is_string {
                    None
                } else {
                    let case = Choice::open(&why, Case::Exact, Case::Ascii);
                    let op = Op::Glob(case, Wildcards::Sql);
                    let pattern = self.text_pattern(held, at);
                    proof! {
                        o2 = op;
                        l_term = pattern;
                    }
                    let values = vec![pattern];
                    proof_decl! { let ghost listed = values@; }
                    let test = Predicate::test(value, op, values, Truth::False);
                    proof_decl! { let ghost first = test.formal(); }
                    proof! {
                        assert(made::each(listed)->List_0 =~= seq![l_term.formal()]);
                    }
                    let test = test.elements(Elements::Whole);
                    proof! {
                        lemma_made_whole(test.formal(), v_term.formal(), o2, l_term.formal());
                        made_loose = test.formal();
                    }
                    Some(test)
                };
                let r = self.number_as_text(test, texts, is_string, at);
                proof! {
                    assert forall|w: World| #[trigger] carries(w, names) implies why.name()
                        == "powerquery"@ + seq![':'] + "wildcard-key-case"@ by {
                        assert((names.given)(ground(w)));
                    }
                    assert forall|w: World, here: Scope| #[trigger] worth(w, p_term, here,
                        strict_pattern(value::one(cell(here.row, column@)))) by {
                        opentide_semantics::value::lemma_one_is_settled(cell(here.row, column@));
                        assert(worth(w, h, here, value::one(cell(here.row, column@))));
                        assert(worth(w, given, here, value::one(cell(here.row, column@))));
                    }
                    if !is_string {
                        assert forall|w: World, here: Scope| #[trigger] worth(w, l_term, here,
                            loose_pattern(value::one(cell(here.row, column@)))) by {
                            opentide_semantics::value::lemma_one_is_settled(
                                cell(here.row, column@));
                            assert(worth(w, h, here, value::one(cell(here.row, column@))));
                        }
                    }
                    lemma_key_glob(r, why, o, o2, made, made_loose, h, v_term, p_term, l_term,
                        names, of, is_string, param@, column@);
                }
                r
            }
            How::Cidr => {
                let values = vec![held];
                proof_decl! { let ghost listed = values@; }
                let test = Predicate::test(value, Op::Cidr, values, Truth::False);
                proof_decl! { let ghost first = test.formal(); }
                proof! {
                    assert(made::each(listed)->List_0 =~= seq![h.formal()]);
                }
                let test = test.elements(Elements::Whole);
                proof_decl! { let ghost made = test.formal(); }
                let r = self.pred_at(test, at);
                proof! {
                    lemma_key_cidr(r, first, made, h, v_term, names, of, is_string, param@,
                        column@);
                }
                r
            }
        }
    }

    #[verus_spec(r =>
        ensures
            forall|w: World, at: Scope, x: Value, y: Value|
                #![trigger worth(w, held, at, x), worth(w, value, at, y)]
                worth(w, held, at, x) && worth(w, value, at, y) ==> true_when(w, r, at,
                    truth(w.env, w.module.tokenizers, means::Op::Eq, Case::Exact, false, x, y)),
    )]
    fn both_or_equal(&self, held: Term, value: Term, at: ByteSpan) -> Predicate {
        proof_decl! { let ghost (h, v) = (held, value); }
        let values = vec![value];
        proof_decl! { let ghost listed = values@; }
        let test = Predicate::test(held, Op::Eq(None), values, Truth::False);
        proof_decl! { let ghost first = test.formal(); }
        proof! {
            assert(made::each(listed)->List_0 =~= seq![v.formal()]);
        }
        let test = test.elements(Elements::Whole);
        proof_decl! { let ghost whole = test.formal(); }
        let both = test.both_missing(Truth::True);
        proof_decl! { let ghost made = both.formal(); }
        let r = self.pred_at(both, at);
        proof! {
            assert forall|w: World, at: Scope, x: Value, y: Value|
                #![trigger worth(w, h, at, x), worth(w, v, at, y)]
                worth(w, h, at, x) && worth(w, v, at, y) implies true_when(w, r, at,
                    truth(w.env, w.module.tokenizers, means::Op::Eq, Case::Exact, false, x, y))
            by {
                lemma_exact_reads(w);
                lemma_whole_predicate(w, r, first, whole, made, made, h, Op::Eq(None), v, at, x,
                    y, means::Op::Eq, Case::Exact, false);
            }
        }
        r
    }

    /// A test of a key's text, where the event may have a number: whether that
    /// is matched by its digits, or by nothing, no page says. Null matches null.
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    #[verus_spec(r =>
        ensures
            answers_texts(r, names_of(*self), test.formal(), match &texts {
                Some(texts) => texts.formal(),
                None => test.formal(),
            }, is_string),
    )]
    fn number_as_text(
        &self,
        test: Predicate,
        texts: Option<Predicate>,
        is_string: bool,
        at: ByteSpan,
    ) -> Predicate {
        proof_decl! {
            let ghost whole = test.formal();
            let ghost whole_loose = match &texts {
                Some(texts) => texts.formal(),
                None => whole,
            };
            let ghost names = names_of(*self);
        }
        let strict = test.both_missing(Truth::True);
        proof_decl! { let ghost made = strict.formal(); }
        if is_string {
            let r = self.pred_at(strict, at);
            proof! {
                assert forall|
                    w: World, at: Scope, of: Term, op: Op, value: Term, x: Value, y: Value,
                    of2: Term, op2: Op, value2: Term, x2: Value, y2: Value, m: means::Op, c: Case,
                |
                    #![trigger text_asked(w, names, whole, of, op, value, at, x, y, m, c),
                        text_asked(w, names, whole_loose, of2, op2, value2, at, x2, y2, m, c)]
                    text_asked(w, names, whole, of, op, value, at, x, y, m, c) && text_asked(w,
                        names, whole_loose, of2, op2, value2, at, x2, y2, m, c)
                    implies true_when(w, r, at, if loose_run(w.env, is_string) {
                        truth(w.env, w.module.tokenizers, m, c, true, x2, y2)
                    } else {
                        truth(w.env, w.module.tokenizers, m, c, false, x, y)
                    }) by {
                    let first = choose_first(whole, of.formal(), op, value.formal());
                    lemma_whole_predicate(w, r, first, whole, made, made, of, op, value, at, x, y,
                        m, c, false);
                }
            }
            return r;
        }
        let why = self.session.unknown("lookup-key-type");
        let other = match texts {
            Some(texts) => texts.both_missing(Truth::True),
            None => strict.again(),
        };
        proof_decl! { let ghost made_other = other.formal(); }
        let converted = other.converted(As::Str);
        proof_decl! { let ghost made_loose = converted.formal(); }
        let loose = self.pred_at(converted, at);
        let strict = self.pred_at(strict, at);
        proof_decl! { let ghost (a, b) = (strict, loose); }
        let open = Predicate::open(&why, strict, loose);
        proof_decl! { let ghost opened = open.formal(); }
        let r = self.pred_at(open, at);
        proof! {
            assert forall|
                w: World, at: Scope, of: Term, op: Op, value: Term, x: Value, y: Value,
                of2: Term, op2: Op, value2: Term, x2: Value, y2: Value, m: means::Op, c: Case,
            |
                #![trigger text_asked(w, names, whole, of, op, value, at, x, y, m, c),
                    text_asked(w, names, whole_loose, of2, op2, value2, at, x2, y2, m, c)]
                text_asked(w, names, whole, of, op, value, at, x, y, m, c) && text_asked(w,
                    names, whole_loose, of2, op2, value2, at, x2, y2, m, c)
                implies true_when(w, r, at, if loose_run(w.env, is_string) {
                    truth(w.env, w.module.tokenizers, m, c, true, x2, y2)
                } else {
                    truth(w.env, w.module.tokenizers, m, c, false, x, y)
                }) by {
                assert((names.given)(ground(w)));
                let first = choose_first(whole, of.formal(), op, value.formal());
                let first2 = choose_first(whole_loose, of2.formal(), op2, value2.formal());
                lemma_whole_predicate(w, a, first, whole, made, made, of, op, value, at, x, y, m,
                    c, false);
                lemma_whole_predicate(w, b, first2, whole_loose, made_other, made_loose, of2, op2,
                    value2, at, x2, y2, m, c, true);
                lemma_open_text(w, r, opened, why, a.formal(), b.formal(), a, b, at,
                    truth(w.env, w.module.tokenizers, m, c, false, x, y),
                    truth(w.env, w.module.tokenizers, m, c, true, x2, y2));
            }
        }
        r
    }

    /// The text with each `\` doubled, which the definition's glob reads as the one: the
    /// page's patterns have no escape.
    #[verus_spec(r =>
        ensures
            forall|w: World, here: Scope, v: Value|
                #![trigger worth(w, held, here, v)]
                worth(w, held, here, v) && v == value::one(v)
                    ==> worth(w, r, here, doubled_value(v)),
    )]
    fn doubled(&self, held: Term, at: ByteSpan) -> Term {
        let one = Term::text("\\");
        proof_decl! { let ghost bare_by = one; }
        let by = self.term_at(one, at);
        proof_decl! { let ghost (h, by_term) = (held, by); }
        let of = vec![held, by];
        proof_decl! { let ghost cut_args = of@; }
        let call = Term::call("split", of);
        proof_decl! { let ghost cut_made = call; }
        let cut = self.term_at(call, at);
        let two = Term::text("\\\\");
        proof_decl! { let ghost bare_two = two; }
        let two = self.term_at(two, at);
        proof_decl! { let ghost (cut_term, two_term) = (cut, two); }
        let of = vec![cut, two];
        proof_decl! { let ghost join_args = of@; }
        let call = Term::call("join", of);
        proof_decl! { let ghost join_made = call; }
        let r = self.term_at(call, at);
        proof! {
            assert forall|w: World, here: Scope, v: Value|
                #![trigger worth(w, h, here, v)]
                worth(w, h, here, v) && v == value::one(v)
                    implies worth(w, r, here, doubled_value(v)) by {
                lemma_text_worth(w, bare_by, here, "\\"@);
                lemma_dressed_worth(w, by_term, bare_by, here, Value::Str("\\"@));
                lemma_text_worth(w, bare_two, here, "\\\\"@);
                lemma_dressed_worth(w, two_term, bare_two, here, Value::Str("\\\\"@));
                assert forall|x: means::Term| #[trigger] says_term(cut_made.formal(), x)
                    implies (x matches means::Term::Call(g, xs, false) && terms_say(
                        made::each(cut_args), xs) && g == means::Function::Split) by {
                    lemma_plain_functions(made::each(cut_args), x->Call_0);
                }
                lemma_cut_comes(w.env, v);
                lemma_called_worth(w, cut_term, cut_made, cut_args, means::Function::Split, here,
                    seq![v, Value::Str("\\"@)], cut_value(v));
                assert forall|x: means::Term| #[trigger] says_term(join_made.formal(), x)
                    implies (x matches means::Term::Call(g, xs, false) && terms_say(
                        made::each(join_args), xs) && g == means::Function::Join) by {
                    lemma_plain_functions(made::each(join_args), x->Call_0);
                }
                lemma_join_comes(w.env, v);
                lemma_called_worth(w, r, join_made, join_args, means::Function::Join, here,
                    seq![cut_value(v), Value::Str("\\\\"@)], doubled_value(v));
            }
        }
        r
    }

    /// The pattern for values as they are: a text of the table with each `\` doubled, and
    /// what is no text as it is, which `split` would print.
    #[verus_spec(r =>
        ensures
            forall|w: World, here: Scope, v: Value|
                #![trigger worth(w, held, here, v)]
                worth(w, held, here, v) && v == value::one(v)
                    ==> worth(w, r, here, strict_pattern(v)),
    )]
    fn pattern(&self, held: Term, at: ByteSpan) -> Term {
        proof_decl! { let ghost h = held; }
        let of = vec![held.again()];
        proof_decl! { let ghost kind_args = of@; }
        let call = Term::call("type_of", of);
        proof_decl! { let ghost kind_made = call; }
        let kind = self.term_at(call, at);
        let word = Term::text("string");
        proof_decl! { let ghost bare_word = word; }
        let word = self.term_at(word, at);
        proof_decl! { let ghost (kind_term, word_term) = (kind, word); }
        let words = vec![word];
        proof_decl! { let ghost listed = words@; }
        let test = Predicate::test(kind, Op::Eq(None), words, Truth::False);
        proof_decl! { let ghost made = test.formal(); }
        proof! { assert(made::each(listed)->List_0 =~= seq![word_term.formal()]); }
        let is = self.pred_at(test, at);
        let copy = held.again();
        proof_decl! { let ghost given = copy; }
        let doubled = self.doubled(copy, at);
        proof_decl! { let ghost (is_term, doubled_term) = (is, doubled); }
        let cases = vec![(is, doubled)];
        proof_decl! { let ghost said = cases@; }
        let choice = Term::choose(cases, Some(held));
        proof_decl! { let ghost chosen = choice; }
        let r = self.term_at(choice, at);
        proof! {
            assert forall|w: World, here: Scope, v: Value|
                #![trigger worth(w, h, here, v)]
                worth(w, h, here, v) && v == value::one(v)
                    implies worth(w, r, here, strict_pattern(v)) by {
                assert forall|x: means::Term| #[trigger] says_term(kind_made.formal(), x)
                    implies (x matches means::Term::Call(g, xs, false) && terms_say(
                        made::each(kind_args), xs) && g == means::Function::TypeOf) by {
                    lemma_plain_functions(made::each(kind_args), x->Call_0);
                }
                lemma_type_comes(w.env, v);
                lemma_called_worth(w, kind_term, kind_made, kind_args, means::Function::TypeOf,
                    here, seq![v], kind_value(v));
                lemma_text_worth(w, bare_word, here, "string"@);
                lemma_dressed_worth(w, word_term, bare_word, here, Value::Str("string"@));
                lemma_type_test(w, is_term, made, kind_term, word_term, here, v);
                assert(worth(w, given, here, v));
                assert(worth(w, doubled_term, here, doubled_value(v)));
                lemma_chosen_worth(w, chosen, said, h, here, v is Str, doubled_value(v), v,
                    strict_pattern(v));
                lemma_dressed_worth(w, r, chosen, here, strict_pattern(v));
            }
        }
        r
    }

    /// The pattern for values read as texts: what the table prints, each `\` doubled, and
    /// what prints as nothing as it is.
    #[verus_spec(r =>
        ensures
            forall|w: World, here: Scope, v: Value|
                #![trigger worth(w, held, here, v)]
                worth(w, held, here, v) && v == value::one(v)
                    ==> worth(w, r, here, loose_pattern(v)),
    )]
    fn text_pattern(&self, held: Term, at: ByteSpan) -> Term {
        proof_decl! { let ghost h = held; }
        let copy = held.again();
        proof_decl! { let ghost given = copy; }
        let doubled = self.doubled(copy, at);
        proof_decl! { let ghost doubled_term = doubled; }
        let of = vec![doubled, held];
        proof_decl! { let ghost args = of@; }
        let call = Term::call("coalesce", of);
        proof_decl! { let ghost made_call = call; }
        let r = self.term_at(call, at);
        proof! {
            assert forall|w: World, here: Scope, v: Value|
                #![trigger worth(w, h, here, v)]
                worth(w, h, here, v) && v == value::one(v)
                    implies worth(w, r, here, loose_pattern(v)) by {
                let coalesce = means::Function::Coalesce { empty: means::Choice::Set(false) };
                assert(worth(w, given, here, v));
                assert(worth(w, doubled_term, here, doubled_value(v)));
                assert forall|x: means::Term| #[trigger] says_term(made_call.formal(), x)
                    implies (x matches means::Term::Call(g, xs, false) && terms_say(
                        made::each(args), xs) && g == coalesce) by {
                    lemma_plain_functions(made::each(args), x->Call_0);
                }
                lemma_either_comes(w.env, doubled_value(v), v);
                lemma_called_worth(w, r, made_call, args, coalesce, here,
                    seq![doubled_value(v), v], loose_pattern(v));
            }
        }
        r
    }

    /// The range with the longest prefix comes first. An address without one is a range of
    /// itself alone, which none is narrower than.
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    #[verus_spec(r =>
        ensures
            r.0@.len() == 1,
            r.0@[0].1.formal() == Dir::Desc.formal(),
            r.0@[0].2.formal() == Place::Last.formal(),
            forall|w: World, here: Scope|
                is_range(value::one(cell(here.row, column@)))
                    ==> #[trigger] worth(w, r.0@[0].0, here,
                        Value::Int(prefix_length(cell(here.row, column@)))),
    )]
    fn longest_prefix(&self, column: &str, at: ByteSpan) -> Order {
        let field = Term::field(column, None);
        proof_decl! { let ghost bare_range = field.formal(); }
        let range = self.term_at(field, at);
        let text = Term::text("/");
        proof_decl! { let ghost bare_slash = text; }
        let slash = self.term_at(text, at);
        proof_decl! { let ghost (range_term, slash_term) = (range, slash); }
        let of = vec![range, slash];
        proof_decl! { let ghost split_args = of@; }
        let call = Term::call("split", of);
        proof_decl! { let ghost split_made = call; }
        let parts = self.term_at(call, at);
        let number = Term::constant(Constant::Int(1));
        proof_decl! { let ghost bare_one = number; }
        let one = self.term_at(number, at);
        proof_decl! { let ghost (parts_term, one_term) = (parts, one); }
        let of = vec![parts, one];
        proof_decl! { let ghost get_args = of@; }
        let call = Term::call("get", of);
        proof_decl! { let ghost get_made = call; }
        let bits = self.term_at(call, at);
        proof_decl! { let ghost bits_term = bits; }
        let of = vec![bits];
        proof_decl! { let ghost int_args = of@; }
        let call = Term::call("cast", of);
        proof_decl! { let ghost int_call = call.formal(); }
        let bits = call.with("to", "int");
        proof_decl! { let ghost int_made = bits; }
        let bits = self.term_at(bits, at);
        let number = Term::constant(Constant::Int(128));
        proof_decl! { let ghost bare_all = number; }
        let all = self.term_at(number, at);
        proof_decl! { let ghost (number_term, all_term) = (bits, all); }
        let of = vec![bits, all];
        proof_decl! { let ghost last_args = of@; }
        let call = Term::call("coalesce", of);
        proof_decl! { let ghost last_made = call; }
        let bits = self.term_at(call, at);
        proof_decl! { let ghost last = bits; }
        let r = Order(vec![(bits, Choice::of(Dir::Desc), Choice::of(Place::Last))]);
        proof! {
            lemma_field_read(range_term, bare_range, column@);
            reveal_strlit("int");
            assert forall|w: World, here: Scope|
                is_range(value::one(cell(here.row, column@)))
                    implies #[trigger] worth(w, last, here,
                        Value::Int(prefix_length(cell(here.row, column@)))) by {
                let range = value::one(cell(here.row, column@));
                lemma_range_one(cell(here.row, column@));
                assert(worth(w, range_term, here, range));
                lemma_text_worth(w, bare_slash, here, "/"@);
                lemma_dressed_worth(w, slash_term, bare_slash, here, Value::Str("/"@));
                let parts = parts_of(range);
                assert forall|x: means::Term| #[trigger] says_term(split_made.formal(), x)
                    implies (x matches means::Term::Call(g, xs, false) && terms_say(
                        made::each(split_args), xs) && g == means::Function::Split) by {
                    lemma_plain_functions(made::each(split_args), x->Call_0);
                }
                lemma_split_comes(w.env, range);
                lemma_called_worth(w, parts_term, split_made, split_args, means::Function::Split,
                    here, seq![range, Value::Str("/"@)], parts);
                lemma_constant_worth(w, Constant::Int(1), bare_one, here);
                lemma_dressed_worth(w, one_term, bare_one, here, Value::Int(1));
                assert forall|x: means::Term| #[trigger] says_term(get_made.formal(), x)
                    implies (x matches means::Term::Call(g, xs, false) && terms_say(
                        made::each(get_args), xs) && g == means::Function::Get) by {
                    lemma_plain_functions(made::each(get_args), x->Call_0);
                }
                let second_part = function::get(parts, Value::Int(1));
                lemma_get_comes(w.env, parts);
                lemma_called_worth(w, bits_term, get_made, get_args, means::Function::Get, here,
                    seq![parts, Value::Int(1)], second_part);
                let cast_int = casting(Type::Int);
                assert forall|x: means::Term| #[trigger] says_term(int_made.formal(), x)
                    implies (x matches means::Term::Call(g, xs, false) && terms_say(
                        made::each(int_args), xs) && g == cast_int) by {
                    Type::Int.lemma_reads();
                    lemma_cast_made(int_call, int_made.formal(), made::each(int_args), Type::Int,
                        x);
                }
                lemma_int_comes(w.env, second_part);
                lemma_called_worth(w, number_term, int_made, int_args, cast_int, here,
                    seq![second_part], number_of(range));
                lemma_constant_worth(w, Constant::Int(128), bare_all, here);
                lemma_dressed_worth(w, all_term, bare_all, here, Value::Int(128));
                let coalesce = means::Function::Coalesce { empty: means::Choice::Set(false) };
                assert forall|x: means::Term| #[trigger] says_term(last_made.formal(), x)
                    implies (x matches means::Term::Call(g, xs, false) && terms_say(
                        made::each(last_args), xs) && g == coalesce) by {
                    lemma_plain_functions(made::each(last_args), x->Call_0);
                }
                lemma_either_comes(w.env, number_of(range), Value::Int(128));
                lemma_prefix_steps(range);
                lemma_called_worth(w, last, last_made, last_args, coalesce, here,
                    seq![number_of(range), Value::Int(128)],
                    Value::Int(prefix_length(cell(here.row, column@))));
            }
        }
        r
    }
}

/// The columns of the table that a `lookup` reads.
#[verus_verify]
fn read_columns(by: &[Key], taken: &[(String, String)]) -> Vec<String> {
    let mut columns: Vec<String> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= by@.len(),
        decreases by@.len() - i,
    ))]
    while i < by.len() {
        add(&mut columns, &by[i].column);
        i += 1;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= taken@.len(),
        decreases taken@.len() - i,
    ))]
    while i < taken.len() {
        add(&mut columns, &taken[i].0);
        i += 1;
    }
    columns
}

/// Adds a name that is not yet there.
#[verus_spec(
    ensures
        (exists|k: int| 0 <= k < old(columns)@.len() && (#[trigger] old(columns)@[k])@ == name@)
            ==> final(columns)@ == old(columns)@,
        !(exists|k: int| 0 <= k < old(columns)@.len() && (#[trigger] old(columns)@[k])@ == name@)
            ==> final(columns)@.len() == old(columns)@.len() + 1 && final(columns)@.drop_last()
            == old(columns)@ && final(columns)@.last()@ == name@,
)]
fn add(columns: &mut Vec<String>, name: &str) {
    if !has(columns, name) {
        columns.push(name.to_owned());
        proof! {
            assert(columns@.drop_last() =~= old(columns)@);
        }
    }
}

/// Whether each query of a `join` gives its keys, as many as the first has, and has a name for
/// every column. The reader of a hunt makes no other.
#[verus_spec(r =>
    requires
        of.queries@.len() >= 2,
        of.on@.len() == of.queries@.len(),
    ensures
        r == !join_is_box(*of),
)]
fn keyed(of: &Join) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of.on@.len(),
            of.queries@.len() >= 2,
            of.on@.len() == of.queries@.len(),
            forall|n: int| 0 <= n < i ==> #[trigger] has_keys(*of, n),
        decreases of.on@.len() - i,
    ))]
    while i < of.on.len() {
        let (keys, columns) = (&of.on[i], &of.queries[i].columns);
        if keys.len() != of.on[0].len() {
            proof! { assert(!has_keys(*of, i as int)); }
            return false;
        }
        let mut k = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i < of.on@.len(),
                of.queries@.len() >= 2,
                of.on@.len() == of.queries@.len(),
                k <= keys@.len(),
                keys@ == of.on@[i as int]@,
                columns@ == of.queries@[i as int].columns@,
                forall|n: int| 0 <= n < k ==> given_names(of.queries@[i as int]).contains(
                    (#[trigger] keys@[n])@),
            decreases keys@.len() - k,
        ))]
        while k < keys.len() {
            proof_decl! { let ghost names = given_names(of.queries@[i as int]); }
            if !gives(columns, &keys[k]) {
                proof! {
                    assert(!names.contains(keys@[k as int]@)) by {
                        if names.contains(keys@[k as int]@) {
                            let j = choose|j: int| 0 <= j < names.len()
                                && names[j] == keys@[k as int]@;
                            assert(columns@[j].name@ == keys@[k as int]@);
                        }
                    }
                    assert(!has_keys(*of, i as int));
                }
                return false;
            }
            proof! {
                let j = choose|j: int| 0 <= j < columns@.len()
                    && (#[trigger] columns@[j]).name@ == keys@[k as int]@;
                assert(names[j] == keys@[k as int]@);
            }
            k += 1;
        }
        let mut j = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i < of.on@.len(),
                of.queries@.len() >= 2,
                of.on@.len() == of.queries@.len(),
                j <= columns@.len(),
                columns@ == of.queries@[i as int].columns@,
                forall|n: int| 0 <= n < j ==> {
                    let name = #[trigger] given_names(of.queries@[i as int])[n];
                    name.len() > 0 && name[0] != '$'
                },
            decreases columns@.len() - j,
        ))]
        while j < columns.len() {
            if columns[j].name.is_empty() || columns[j].name.as_str().get_char(0) == '$' {
                proof! {
                    let name = given_names(of.queries@[i as int])[j as int];
                    assert(name == columns@[j as int].name@);
                    assert(!has_keys(*of, i as int));
                }
                return false;
            }
            j += 1;
        }
        proof! { assert(has_keys(*of, i as int)); }
        i += 1;
    }
    true
}

/// Whether one of the columns has the name.
#[verus_spec(r =>
    ensures
        r == exists|j: int| 0 <= j < columns@.len() && (#[trigger] columns@[j]).name@ == name@,
)]
fn gives(columns: &[Given], name: &str) -> bool {
    let mut j = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            j <= columns@.len(),
            forall|n: int| 0 <= n < j ==> (#[trigger] columns@[n]).name@ != name@,
        decreases columns@.len() - j,
    ))]
    while j < columns.len() {
        if columns[j].name.as_str() == name {
            return true;
        }
        j += 1;
    }
    false
}

/// The name of the plan a `ref` reads.
#[verus_spec(r =>
    ensures
        forall|name: Text| #[trigger] refers(of.formal(), name) ==> (r matches Some(said)
            && said@ == name),
)]
fn reference(of: &Plan) -> Option<String> {
    proof! {
        assert forall|name: Text| #[trigger] refers(of.formal(), name) implies get(of.formal(),
            "plan"@) == Some(formal::Json::Str(name)) by {
            reveal_strlit("node");
            reveal_strlit("plan");
            assert("node"@[0] != "plan"@[0]);
            let members = seq![("plan"@, formal::Json::Str(name))];
            lemma_node(of.formal(), "ref"@, members);
            assert(members[0].0 == "plan"@);
        }
    }
    match &under(of.draft(), "plan")?.kind {
        opentide_mir::Kind::Str(name) => Some(name.clone()),
        _ => None,
    }
}
