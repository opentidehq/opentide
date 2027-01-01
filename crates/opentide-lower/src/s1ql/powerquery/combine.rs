//! What puts two queries together: `join`, `union`, `lookup`, `dataset` and a
//! subquery.

use opentide_core::ByteSpan;
use opentide_s1ql::hunt::{Branch, How, Join, Keeps, Key, Lookup, Stage, Within};
use opentide_s1ql::reading::Part;

use crate::form::{
    Agg, Aggregate, Choice, From, Keys as Per, Limit, Op, Order, Plan, Predicate, Term, Why, under,
};
use crate::words::{
    As, Case, Dir, Elements, JoinKind, ListKey, MissingKey, OnEmpty, Place, Truth, Wildcards,
};

use super::super::kind::{Kind, kind_of};
use super::order::{carried_keys, has, numbered};
use super::rows::named_once;
use super::{Keys, Known, Making, Refused};
#[cfg(verus_keep_ghost)]
use super::flows::{
    after_knows, commands, flows, goes_on, hunting, knows, makes, names_of, neat, new_table,
};
#[cfg(verus_keep_ghost)]
use super::found_told::{
    found_one, lemma_dataset, lemma_finds, lemma_found_more, lemma_one_found, taken_read,
};
#[cfg(verus_keep_ghost)]
use super::flows::{has_all, hunted};
#[cfg(verus_keep_ghost)]
use super::meaning::cell;
#[cfg(verus_keep_ghost)]
use super::order_told::lemma_field_read;
#[cfg(verus_keep_ghost)]
use super::whole::read_hunt;
#[cfg(verus_keep_ghost)]
use crate::made::each_pair;
#[cfg(verus_keep_ghost)]
use crate::made::nodes::is_node;
#[cfg(verus_keep_ghost)]
use crate::made::{lemma_dressed_term, says_plan, says_term};
#[cfg(verus_keep_ghost)]
use crate::session::{is_named, refers};
#[cfg(verus_keep_ghost)]
use crate::told::plans::ground;
#[cfg(verus_keep_ghost)]
use crate::told::worth;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, one};
#[cfg(verus_keep_ghost)]
use super::flows::lemma_placed_flows;
#[cfg(verus_keep_ghost)]
use super::meaning::{Flow, is_box};
#[cfg(verus_keep_ghost)]
use crate::made::each;
#[cfg(verus_keep_ghost)]
use super::whole::{
    finds, from_box, from_events, from_start, grows, lemma_less, read_branches, read_stage,
    read_within,
};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use opentide_s1ql::hunt::{Does, Start};
use vstd::prelude::*;

/// The different values a subquery gives before SentinelOne tests them with a
/// Bloom filter.
#[verus_verify]
const MOST_VALUES: u32 = 5_000;

/// A query that a `join` takes the first match of.
struct Ranked {
    plan: Plan,
    /// The order of its rows.
    order: Order,
    /// Its columns, where those of its order are beside them.
    names: Option<Vec<String>>,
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
    // unproved(pending #5731): a hunt's stages come next
    #[cfg_attr(verus_keep_ghost, verifier::external)]
    fn branch(&mut self, of: &Branch, at: ByteSpan) -> Plan {
        let (plan, known) = self.pipeline(&of.hunt, false);
        self.renamed(plan, &known, of, false, at)
    }

    /// A query that a `join` takes the first match of: the columns of its order are
    /// beside its own.
    // unproved(pending #5731): a hunt's stages come next
    #[cfg_attr(verus_keep_ghost, verifier::external)]
    fn ranked(&mut self, of: &Branch, at: ByteSpan) -> Ranked {
        let (plan, mut known) = self.pipeline(&of.hunt, false);
        let has_order = match &known.keys {
            Keys::Columns(columns) => !columns.is_empty(),
            Keys::Grouped(keys) => !keys.is_empty(),
        };
        let plan = self.renamed(plan, &known, of, has_order, at);
        known.keys = Keys::Columns(carried_keys(&known.keys));
        let names = of.columns.iter().map(|given| given.name.clone()).collect();
        Ranked {
            plan,
            order: self.order(&known, at),
            names: has_order.then_some(names),
        }
    }

    /// The columns of a query under the names they have after, and those of its
    /// order where it is asked for.
    // unproved(pending #5731): a hunt's stages come next
    #[cfg_attr(verus_keep_ghost, verifier::external)]
    fn renamed(
        &self,
        mut plan: Plan,
        known: &Known,
        of: &Branch,
        ordered: bool,
        at: ByteSpan,
    ) -> Plan {
        // A query of events gives only the columns that are asked of it.
        if !known.fresh {
            let mut set = Vec::new();
            let mut keep = Vec::new();
            for given in &of.columns {
                if has(&known.defined, &given.from) && given.from == given.name {
                    keep.push(given.name.clone());
                } else {
                    let read = known.column(&given.from);
                    let read = self.term_at(Term::field(&read, None), at);
                    set.push((given.name.clone(), read));
                }
            }
            if ordered {
                self.carried(known, &mut set, &mut keep, at);
            }
            plan = plan
                .project(set, keep)
                .at(self.session.place(at), self.session.via());
            return self.times(plan, of, false, at);
        }
        let plan = self.times(plan, of, true, at);
        let mut set = Vec::new();
        let mut keep = Vec::new();
        for given in &of.columns {
            if given.from == given.name {
                keep.push(given.name.clone());
            } else {
                let read = self.term_at(Term::field(&given.from, None), at);
                set.push((given.name.clone(), read));
            }
        }
        if ordered {
            self.carried(known, &mut set, &mut keep, at);
        }
        if set.is_empty() && !ordered {
            return plan;
        }
        plan.project(set, keep)
            .at(self.session.place(at), self.session.via())
    }

    /// Makes those times of a query that are a number in the result the numbers
    /// they are, under the names they have before or after it is renamed.
    // unproved(pending #5731): a hunt's stages come next
    #[cfg_attr(verus_keep_ghost, verifier::external)]
    fn times(&self, plan: Plan, of: &Branch, before: bool, at: ByteSpan) -> Plan {
        let mut set = Vec::new();
        for given in &of.columns {
            if given.counted {
                let name = if before { &given.from } else { &given.name };
                let read = self.term_at(Term::field(name, None), at);
                set.push((
                    name.clone(),
                    self.lower(&[]).computed(Some(Kind::Time), read, at),
                ));
            }
        }
        if set.is_empty() {
            return plan;
        }
        plan.map(set).at(self.session.place(at), self.session.via())
    }

    /// `union (…), (…)`: the rows of every query.
    // unproved(pending #5731): a hunt's stages come next
    #[verus_verify(external_body)] // TEMP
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
        if queries.is_empty() {
            return self.boxed_stage(source, known, "union", Why::Unsupported, at);
        }
        let mut plans = Vec::with_capacity(queries.len());
        let mut i = 0;
        while i < queries.len() {
            plans.push(self.branch(&queries[i], at));
            i += 1;
        }
        known.new_table();
        known.capped = true;
        Plan::union(plans).at(self.session.place(at), self.session.via())
    }

    /// `join (…), (…) on x`.
    // unproved(pending #5731): a hunt's stages come next
    #[verus_verify(external_body)] // TEMP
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
        if of.queries.len() < 2 || of.on.len() != of.queries.len() {
            return self.boxed_stage(source, known, "join", Why::Unsupported, at);
        }
        let kind = match of.keeps {
            Keeps::None => JoinKind::Inner,
            Keeps::Left => JoinKind::Left,
            Keeps::Both => JoinKind::Full,
        };
        let mut left = self.branch(&of.queries[0], at);
        let mut rights = Vec::with_capacity(of.queries.len());
        let mut i = 1;
        while i < of.queries.len() {
            rights.push(if of.every {
                Ranked {
                    plan: self.branch(&of.queries[i], at),
                    order: Order::default(),
                    names: None,
                }
            } else {
                self.ranked(&of.queries[i], at)
            });
            i += 1;
        }
        for (i, right) in rights.into_iter().enumerate() {
            left = self.pair(left, right, &of.on[0], &of.on[i + 1], kind, of.every, at);
        }
        known.new_table();
        known.capped = true;
        left
    }

    /// Two queries joined on their keys. Without `sql` a row takes the first
    /// that matches it.
    // unproved(pending #5731): a hunt's stages come next
    #[expect(clippy::too_many_arguments, reason = "the parts of one join")]
    #[cfg_attr(verus_keep_ghost, verifier::external)]
    fn pair(
        &mut self,
        left: Plan,
        right: Ranked,
        left_keys: &[String],
        right_keys: &[String],
        kind: JoinKind,
        every: bool,
        at: ByteSpan,
    ) -> Plan {
        // An outer join that takes one match still keeps each row of the right
        // that matches none.
        let outer = matches!(kind, JoinKind::Full) && !every;
        let Ranked {
            plan: right,
            order,
            names,
        } = right;
        let (left, right) = if outer {
            (self.shared("join", left), self.shared("join", right))
        } else {
            (left, right)
        };
        let (left_name, right_name) = (reference(&left), reference(&right));
        let right = if every {
            right
        } else {
            let mut per = Vec::with_capacity(right_keys.len());
            let mut i = 0;
            while i < right_keys.len() {
                per.push(self.term_at(Term::field(&right_keys[i], None), at));
                i += 1;
            }
            let first = right
                .keep(
                    Limit::by(From::Engine, 1),
                    Per::by(per, MissingKey::Same),
                    order,
                )
                .at(self.session.place(at), self.session.via());
            self.without_order(first, names.as_deref(), at)
        };
        let kind = if outer { JoinKind::Left } else { kind };
        let on = self.on(left_keys, right_keys, at);
        let joined =
            Plan::join(kind, left, right, on).at(self.session.place(at), self.session.via());
        let (Some(left_name), Some(right_name), true) = (left_name, right_name, outer) else {
            return joined;
        };
        let on = self.on(right_keys, left_keys, at);
        let right = Plan::named(&right_name).at(self.session.place(at), self.session.via());
        let alone = Plan::join(
            JoinKind::Anti,
            self.without_order(right, names.as_deref(), at),
            Plan::named(&left_name).at(self.session.place(at), self.session.via()),
            on,
        )
        .at(self.session.place(at), self.session.via());
        Plan::union(vec![joined, alone]).at(self.session.place(at), self.session.via())
    }

    /// A table with these columns alone, without those of its order.
    // unproved(pending #5731): a hunt's stages come next
    #[cfg_attr(verus_keep_ghost, verifier::external)]
    fn without_order(&self, plan: Plan, names: Option<&[String]>, at: ByteSpan) -> Plan {
        let Some(names) = names else {
            return plan;
        };
        plan.project(Vec::new(), names.to_vec())
            .at(self.session.place(at), self.session.via())
    }

    // unproved(pending #5731): a hunt's stages come next
    #[cfg_attr(verus_keep_ghost, verifier::external)]
    fn on(&self, left: &[String], right: &[String], at: ByteSpan) -> Per<(Term, Term)> {
        let mut pairs = Vec::with_capacity(left.len());
        let mut i = 0;
        while i < left.len() && i < right.len() {
            let one = self.term_at(Term::field(&left[i], None), at);
            let other = self.term_at(Term::field(&right[i], None), at);
            pairs.push((one, other));
            i += 1;
        }
        if pairs.is_empty() {
            return Per::None;
        }
        // A key is a column of a table, which holds one value.
        Per::By(
            pairs,
            MissingKey::Same.into(),
            Some(Choice::of(ListKey::Whole)),
        )
    }

    /// `lookup a, b from table by key = value`: the columns of the first row of
    /// the table that matches, null where none does.
    // unproved(pending #5731): a hunt's stages come next
    #[verus_verify(external_body)] // TEMP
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
        let mut names = Vec::with_capacity(of.taken.len());
        for (_, name) in &of.taken {
            names.push(name.clone());
        }
        if of.by.is_empty() || !named_once(&names) {
            return Err((plan, "lookup", Why::Unsupported));
        }
        let plan = self.windowed(plan, known, stage, found);
        let mut columns = Vec::new();
        for key in &of.by {
            add(&mut columns, &key.column);
        }
        for (column, _) in &of.taken {
            add(&mut columns, column);
        }
        let mut params = Vec::new();
        let mut tests = Vec::new();
        let mut order = Order::default();
        let mut i = 0;
        while i < of.by.len() {
            let key: &Key = &of.by[i];
            let param = format!("k{i}");
            params.push((param.clone(), self.computed(&key.value, found)));
            let is_string = matches!(kind_of(&key.value), Some(Kind::Text));
            tests.push(self.key_test(&key.column, key.how, &param, is_string, at));
            if matches!(key.how, How::Cidr) {
                order = self.longest_prefix(&key.column, at);
            }
            i += 1;
        }
        let one = if tests.len() == 1 { tests.pop() } else { None };
        let meets = match one {
            Some(one) => one,
            None => self.pred_at(Predicate::all(tests), at),
        };
        let mut held = Vec::new();
        let mut out = Vec::new();
        let mut names = Vec::new();
        let mut i = 0;
        while i < of.taken.len() {
            let (column, name) = &of.taken[i];
            let hidden = numbered("$lookup", i);
            held.push((hidden.clone(), self.term_at(Term::field(column, None), at)));
            out.push((name.clone(), self.term_at(Term::field(&hidden, None), at)));
            names.push(name.clone());
            i += 1;
        }
        let plan = self.shield(plan, known, &names, at);
        let row = Plan::reference(&of.table, columns)
            .at(self.session.place(at), self.session.via())
            .filter(meets)
            .at(self.session.place(at), self.session.via())
            .keep(Limit::by(From::Engine, 1), Per::None, order)
            .at(self.session.place(at), self.session.via())
            .project(held, Vec::new())
            .at(self.session.place(at), self.session.via());
        Ok(plan
            .apply(params, row, true)
            .at(self.session.place(at), self.session.via())
            .map(out)
            .at(self.session.place(at), self.session.via()))
    }

    /// Whether a row of the table is one for the value, which may be known to be
    /// a text.
    // unproved(pending #5731): a hunt's stages come next
    #[cfg_attr(verus_keep_ghost, verifier::external)]
    fn key_test(
        &self,
        column: &str,
        how: How,
        param: &str,
        is_string: bool,
        at: ByteSpan,
    ) -> Predicate {
        let held = self.term_at(Term::field(column, None), at);
        let value = self.term_at(Term::param(param), at);
        match how {
            How::Exact if is_string => {
                let test = Predicate::test(held, Op::Eq(None), vec![value], Truth::False)
                    .elements(Elements::Whole);
                // Measured and documented: null matches null.
                self.pred_at(test.both_missing(Truth::True), at)
            }
            How::Exact => {
                // A table of a CSV file holds texts.
                let why = self.session.unknown("lookup-key-type");
                let held_text = Term::call("cast", vec![held.again()]).with("to", "string");
                let held_text = self.term_at(held_text, at);
                let value_text = Term::call("cast", vec![value.again()]).with("to", "string");
                let value_text = self.term_at(value_text, at);
                let strict = self.both_or_equal(held, value, at);
                let loose = self.both_or_equal(held_text, value_text, at);
                self.pred_at(Predicate::open(&why, strict, loose), at)
            }
            How::Anycase => {
                let case = self.lower(&[]).folding(false);
                let test = Predicate::test(held, Op::Eq(Some(case)), vec![value], Truth::False)
                    .elements(Elements::Whole);
                self.number_as_text(test, is_string, at)
            }
            How::Wildcard => {
                // The pattern is the table's: `%` and `_`.
                let why = self.session.unknown("wildcard-key-case");
                let case = Choice::open(&why, Case::Exact, Case::Ascii);
                let op = Op::Glob(case, Wildcards::Sql);
                let test = Predicate::test(value, op, vec![held], Truth::False)
                    .elements(Elements::Whole);
                self.number_as_text(test, is_string, at)
            }
            How::Cidr => {
                let test = Predicate::test(value, Op::Cidr, vec![held], Truth::False);
                self.pred_at(test, at)
            }
        }
    }

    // unproved(no-decision): it writes the one test of a pair of keys
    #[cfg_attr(verus_keep_ghost, verifier::external)]
    fn both_or_equal(&self, held: Term, value: Term, at: ByteSpan) -> Predicate {
        let test = Predicate::test(held, Op::Eq(None), vec![value], Truth::False)
            .elements(Elements::Whole);
        self.pred_at(test.both_missing(Truth::True), at)
    }

    /// A test of a key's text, where the event may have a number: whether that
    /// is matched by its digits, or by nothing, no page says. Null matches null.
    // unproved(pending #5731): a hunt's stages come next
    #[cfg_attr(verus_keep_ghost, verifier::external)]
    fn number_as_text(&self, test: Predicate, is_string: bool, at: ByteSpan) -> Predicate {
        let strict = test.both_missing(Truth::True);
        if is_string {
            return self.pred_at(strict, at);
        }
        let why = self.session.unknown("lookup-key-type");
        let loose = self.pred_at(strict.again().converted(As::Str), at);
        let strict = self.pred_at(strict, at);
        self.pred_at(Predicate::open(&why, strict, loose), at)
    }

    /// The range with the longest prefix comes first. An address without one is a range of
    /// itself alone, which none is narrower than.
    // unproved(pending #5731): a hunt's stages come next
    #[cfg_attr(verus_keep_ghost, verifier::external)]
    fn longest_prefix(&self, column: &str, at: ByteSpan) -> Order {
        let range = self.term_at(Term::field(column, None), at);
        let slash = self.term_at(Term::text("/"), at);
        let parts = self.term_at(Term::call("split", vec![range, slash]), at);
        let one = self.term_at(Term::constant(crate::form::Constant::Int(1)), at);
        let bits = self.term_at(Term::call("get", vec![parts, one]), at);
        let bits = Term::call("cast", vec![bits]).with("to", "int");
        let bits = self.term_at(bits, at);
        let all = self.term_at(Term::constant(crate::form::Constant::Int(128)), at);
        let bits = self.term_at(Term::call("coalesce", vec![bits, all]), at);
        Order(vec![(bits, Choice::of(Dir::Desc), Choice::of(Place::Last))])
    }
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

/// The name of the plan a `ref` reads.
// unproved(no-decision): the name of a plan
fn reference(of: &Plan) -> Option<String> {
    match &under(of.draft(), "plan")?.kind {
        opentide_mir::Kind::Str(name) => Some(name.clone()),
        _ => None,
    }
}
