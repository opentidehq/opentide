//! The plan of a hunt, made of what `opentide_s1ql::hunt` reads: each command makes
//! a plan of the plan before it, and changes what is known of its table. The
//! expressions are lowered as a rule body's are.

#[cfg(verus_keep_ghost)]
mod agg_numbers_told;
#[cfg(verus_keep_ghost)]
mod agg_picked_told;
#[cfg(verus_keep_ghost)]
mod agg_told;
#[cfg(verus_keep_ghost)]
mod boxed_told;
#[cfg(verus_keep_ghost)]
mod by_told;
#[cfg(verus_keep_ghost)]
mod capture_told;
mod combine;
#[cfg(verus_keep_ghost)]
mod distinct_told;
#[cfg(verus_keep_ghost)]
mod draft_told;
#[cfg(verus_keep_ghost)]
mod ends_told;
#[cfg(verus_keep_ghost)]
mod flows;
#[cfg(verus_keep_ghost)]
mod found_told;
#[cfg(verus_keep_ghost)]
mod group_told;
#[cfg(verus_keep_ghost)]
mod grouped_told;
mod groups;
#[cfg(verus_keep_ghost)]
mod groups_told;
#[cfg(verus_keep_ghost)]
mod join_told;
#[cfg(verus_keep_ghost)]
mod lookup_arms_told;
#[cfg(verus_keep_ghost)]
mod lookup_body_told;
#[cfg(verus_keep_ghost)]
mod lookup_pattern_told;
#[cfg(verus_keep_ghost)]
mod lookup_read_told;
#[cfg(verus_keep_ghost)]
mod lookup_told;
#[cfg(verus_keep_ghost)]
pub mod meaning;
#[cfg(verus_keep_ghost)]
mod named_told;
#[cfg(verus_keep_ghost)]
mod node_told;
#[cfg(verus_keep_ghost)]
mod numbers_told;
mod order;
#[cfg(verus_keep_ghost)]
mod order_told;
#[cfg(verus_keep_ghost)]
mod picked_told;
mod rows;
#[cfg(verus_keep_ghost)]
mod rows_told;
#[cfg(verus_keep_ghost)]
mod said_told;
#[cfg(verus_keep_ghost)]
mod scored_told;
#[cfg(test)]
mod tests;
#[cfg(verus_keep_ghost)]
mod top_told;
#[cfg(verus_keep_ghost)]
mod union_told;
#[cfg(verus_keep_ghost)]
mod whole;
#[cfg(verus_keep_ghost)]
mod windows_told;

use opentide_core::ByteSpan;
use opentide_s1ql::hunt::{Does, Hunt, Stage, Start};
use rows::MOST_RESULTS;
use vstd::prelude::*;

use crate::form::{Argument, Boxed, From, Keys as Per, Limit, Plan, Predicate, Term, Why};
use crate::session::{Lowered, Refused as NotLowered, Session};
use crate::words::{BoxRows, Dir};

use super::kind::{Kind, kind_of};
#[cfg(verus_keep_ghost)]
use super::meaning::source_at;
use super::{SOURCE, place};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use crate::made::{dressed, each, lemma_dressed_plainly, lemma_dressed_term, says_term};
#[cfg(verus_keep_ghost)]
use crate::session::{is_named, refers};
#[cfg(verus_keep_ghost)]
use boxed_told::{has_one, is_text, lemma_has_one};
#[cfg(verus_keep_ghost)]
use flows::{
    Hunting, Knows, Ordering, after_knows, carried, does_so, flows, given_of, goes_on, hunting,
    knows, lemma_commands, lemma_eased, lemma_itself, lemma_more_flows, lemma_placed, names,
    names_of, neat, neat_key, new_table, nth_name, score_keys, session_of,
};
#[cfg(verus_keep_ghost)]
use meaning::rows::set_names;
#[cfg(verus_keep_ghost)]
use meaning::{
    Flow, Hunted, is_nested, lemma_none_yet, limits, most_rows, says_how_many, spreads,
    spreads_late,
};
#[cfg(verus_keep_ghost)]
use named_told::{lemma_box_over, lemma_box_source, lemma_not_main};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value};
use order::{carried_keys, has};
#[cfg(verus_keep_ghost)]
use order_told::{
    firsts, lemma_count_set, lemma_defined, lemma_kept_in_order, lemma_named, lemma_union, named,
    ordering_of,
};
#[cfg(verus_keep_ghost)]
use whole::{
    box_after, from_box, from_events, from_query, from_run, from_start, grows, hunts,
    lemma_all_rows, lemma_boxed_stage, lemma_events, lemma_first_filter, lemma_hunts, lemma_less,
    lemma_most_rows, lemma_next, lemma_stage, lemma_written, read_hunt, read_stage, read_start,
    sole, then_stage,
};

/// The rows a query with no `limit` and no `group` gives.
#[verus_verify]
const MOST_ROWS: u32 = 1_000;

/// The keys of the order of a table.
#[verus_verify]
pub(super) enum Keys {
    /// Columns, and whether each descends; none where the table has no order.
    Columns(Vec<(String, Dir)>),
    /// The keys of a `group` and what each holds, which are not written yet.
    Grouped(Vec<(String, Option<Kind>)>),
}

/// What is known of the table that the commands have made so far.
#[verus_verify]
pub(super) struct Known {
    /// A command made the table: no column of it is the event's.
    pub fresh: bool,
    /// The columns that commands have set since.
    pub defined: Vec<String>,
    /// The keys of its order.
    pub keys: Keys,
    /// A `sort` or a `top` set that order.
    pub sorted: bool,
    /// Rows are not the events: a `group`, `sort` or `limit` has passed.
    pub capped: bool,
}

#[verus_verify]
impl Known {
    /// The table of the events.
    #[verus_spec(r =>
        ensures
            knows(r) == (Knows {
                fresh: false,
                defined: Set::empty(),
                keys: Ordering::By(Seq::empty()),
                sorted: false,
                capped: false,
            }),
    )]
    fn events() -> Self {
        let r = Self {
            fresh: false,
            defined: Vec::new(),
            keys: Keys::Columns(Vec::new()),
            sorted: false,
            capped: false,
        };
        proof! {
            assert(knows(r).defined =~= Set::empty());
            assert(knows(r).keys->By_0 =~= Seq::empty());
        }
        r
    }

    /// The column that a table of this query holds under a name: an event's
    /// `timestamp` is its time.
    #[verus_spec(r =>
        ensures
            r@ == if name@ == "timestamp"@ && !knows(*self).fresh && !knows(*self).defined.contains(
                "timestamp"@,
            ) {
                "$time"@
            } else {
                name@
            },
    )]
    pub(super) fn column(&self, name: &str) -> String {
        proof! { lemma_named(self.defined@, name@); }
        if name == "timestamp" && !self.fresh && !has(&self.defined, name) {
            return "$time".to_string();
        }
        name.to_string()
    }

    /// The columns that a command made are all there are.
    #[verus_spec(
        ensures
            knows(*final(self)) == new_table(old(self).capped),
    )]
    fn new_table(&mut self) {
        self.fresh = true;
        self.defined.clear();
        self.keys = Keys::Columns(Vec::new());
        self.sorted = false;
        proof! {
            assert(knows(*self).defined =~= Set::empty());
            assert(knows(*self).keys->By_0 =~= Seq::empty());
        }
    }

    /// The rows are no longer the events', and nothing is known of their columns.
    #[verus_spec(
        ensures
            knows(*final(self)) == new_table(true),
    )]
    fn opaque(&mut self) {
        self.new_table();
        self.capped = true;
    }

    /// The names that a command sets beside the others.
    #[verus_spec(
        ensures
            knows(*final(self)) == (Knows {
                defined: knows(*old(self)).defined.union(
                    names@.map_values(|n: String| n@).to_set(),
                ),
                ..knows(*old(self))
            }),
    )]
    fn define(&mut self, names: Vec<String>) {
        proof_decl! {
            let ghost given = names@;
            let ghost old_names = self.defined@;
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
            invariant
                iter.seq() == given,
                self.fresh == old(self).fresh,
                self.keys == old(self).keys,
                self.sorted == old(self).sorted,
                self.capped == old(self).capped,
                forall|t: Text| #[trigger] named(self.defined@, t) <==> named(old_names, t)
                    || named(
                    given.take(iter.index()),
                    t,
                ),
        ))]
        for name in names {
            proof_decl! { let ghost (before, done) = (self.defined@, iter.index()); }
            if !has(&self.defined, &name) {
                self.defined.push(name);
            }
            proof! { lemma_defined(before, self.defined@, old_names, given, done); }
        }
        proof! {
            assert(given.take(given.len() as int) =~= given);
            lemma_union(self.defined@, old_names, given);
        }
    }
}

/// What is known after a command that is lowered.
#[verus_spec(r =>
    requires
        neat(knows(known)),
    ensures
        knows(r) == after_knows(knows(known), stage.does),
)]
#[expect(clippy::too_many_lines, reason = "most of the lines are its proof")]
pub(super) fn after(known: Known, stage: &Stage) -> Known {
    let mut known = known;
    proof_decl! { let ghost was = knows(known); }
    match &stage.does {
        Does::Filter(_) | Does::Unlimited => {}
        Does::Columns(sets) => {
            proof! {
                if let Keys::Columns(columns) = &known.keys {
                    assert forall|n: int| 0 <= n < columns@.len() implies neat_key(
                        (#[trigger] columns@[n]).0@,
                        n,
                    ) by {
                        assert(neat_key(was.keys->By_0[n].0, n));
                    }
                }
                assert(ordering_of(known.keys) == was.keys);
            }
            let keys = carried_keys(&known.keys);
            let sorted = known.sorted;
            known.new_table();
            known.keys = Keys::Columns(keys);
            known.sorted = sorted;
            proof_decl! { let ghost made = knows(known); }
            known.define(rows::names(sets));
            proof! {
                assert(made.keys->By_0 =~= carried(was.keys));
                assert(knows(known).defined =~= set_names(sets@).to_set());
            }
        }
        Does::Let(sets, _) => known.define(rows::names(sets)),
        Does::Group(group) => {
            known.new_table();
            let mut keys: Vec<(String, Option<Kind>)> = Vec::with_capacity(group.by.len());
            let mut i = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    i <= group.by@.len(),
                    keys@.len() == i,
                    forall|n: int| 0 <= n < i ==> (#[trigger] keys@[n]).0@ == group.by@[n].name@
                        && keys@[n].1 == crate::s1ql::meaning::kind_of(group.by@[n].value),
                decreases group.by@.len() - i,
            ))]
            while i < group.by.len() {
                let key = &group.by[i];
                keys.push((key.name.clone(), kind_of(&key.value)));
                i += 1;
            }
            known.keys = Keys::Grouped(keys);
            known.capped = true;
            proof! {
                assert(knows(known).keys->Grouped_0 =~= after_knows(
                    was,
                    stage.does,
                ).keys->Grouped_0);
            }
        }
        Does::Top(top) => {
            known.new_table();
            known.keys = Keys::Columns(groups::score_order(top));
            known.sorted = true;
            known.capped = true;
            proof! { assert(knows(known).keys->By_0 =~= score_keys(*top)); }
        }
        Does::Sort(keys) => {
            let mut columns: Vec<(String, Dir)> = Vec::with_capacity(keys.len());
            let mut i = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    i <= keys@.len(),
                    columns@.len() == i,
                    forall|n: int| 0 <= n < i ==> (#[trigger] columns@[n]).0@ == nth_name(
                        "$sort"@,
                        n as nat,
                    ) && columns@[n].1 == if keys@[n].1 {
                        Dir::Desc
                    } else {
                        Dir::Asc
                    },
                decreases keys@.len() - i,
            ))]
            while i < keys.len() {
                let dir = if keys[i].1 { Dir::Desc } else { Dir::Asc };
                columns.push((order::numbered("$sort", i), dir));
                i += 1;
            }
            known.keys = Keys::Columns(columns);
            known.sorted = true;
            known.capped = true;
            proof! {
                assert(knows(known).keys->By_0 =~= after_knows(was, stage.does).keys->By_0);
            }
        }
        Does::Limit(_) => known.capped = true,
        Does::Parse(_, pieces) => known.define(rows::captured(pieces)),
        Does::Lookup(lookup) => {
            let mut names: Vec<String> = Vec::with_capacity(lookup.taken.len());
            let mut i = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    i <= lookup.taken@.len(),
                    names@.len() == i,
                    forall|n: int| 0 <= n < i ==> (#[trigger] names@[n])@ == lookup.taken@[n].1@,
                decreases lookup.taken@.len() - i,
            ))]
            while i < lookup.taken.len() {
                names.push(lookup.taken[i].1.clone());
                i += 1;
            }
            proof! {
                assert(names@.map_values(|n: String| n@) =~= lookup.taken@.map_values(
                    |x: (String, String)| x.1@,
                ));
            }
            known.define(names);
        }
        Does::Save(_) | Does::Unread(_) => known.opaque(),
    }
    known
}

/// The module of a hunt that is read: in every run its plan gives a table that the meaning
/// allows the query to give.
#[verus_spec(r =>
    requires
        read_hunt(*hunt),
        session.named().len() == 0,
    ensures
        r matches Ok(it) ==> it.as_drafted && it.unread@.len() == 0 && session.speaks()
            == "powerquery"@ ==> hunts(it.module@, query@, *hunt),
)]
pub(super) fn module<'q>(
    mut session: Session<'q>,
    query: &'q str,
    hunt: &Hunt,
) -> Result<Lowered, NotLowered> {
    proof_decl! { let ghost of = Hunting { query: query@, nolimit: hunt.unlimited }; }
    let (main, _known) = plan(&mut session, query, hunt);
    proof_decl! {
        let ghost names = names(session);
        let ghost (j, k) = (main.formal(), knows(_known));
        let ghost named = session.named();
    }
    let r = session.finish_boxing(main);
    proof! {
        if r is Ok && r->Ok_0.as_drafted && r->Ok_0.unread@.len() == 0 && names.given
            == given_of("powerquery"@) {
            lemma_hunts(r->Ok_0.module@, named, j, names, of, k, *hunt);
        }
    }
    r
}

/// The plan of a hunt, in a session that has the plans it refers to.
#[verus_spec(r =>
    requires
        read_hunt(*hunt),
    ensures
        final(session).speaks() == old(session).speaks(),
        sole(old(session).named()) ==> sole(final(session).named()),
        flows(r.0.formal(), names(*final(session)),
            Hunting { query: query@, nolimit: hunt.unlimited }, knows(r.1),
            from_query(*hunt, false)),
)]
fn plan<'q>(session: &mut Session<'q>, query: &'q str, hunt: &Hunt) -> (Plan, Known) {
    let mut making = Making {
        session,
        query,
        nolimit: hunt.unlimited,
    };
    making.pipeline(hunt, false)
}

/// Whether a command says how many rows there are after it: a `limit`, a `group` or a `top`, also
/// one that a module does not say.
#[verus_spec(r => ensures r == limits(*stage))]
fn limited(stage: &Stage) -> bool {
    match &stage.does {
        Does::Limit(_) | Does::Group(_) | Does::Top(_) => true,
        Does::Unread(of) => of.name == "limit" || of.name == "group" || of.name == "top",
        _ => false,
    }
}

/// Whether a command gives a row for each element of a list.
#[verus_spec(r => ensures r == spreads(*stage))]
fn expands(stage: &Stage) -> bool {
    match &stage.does {
        Does::Let(_, expand) => !expand.is_empty(),
        _ => false,
    }
}

/// The most rows that a query gives, where its commands do not keep to them: it says how many
/// by a `limit`, a `group` or a `top`, and an `expand` after one may still give more than
/// SentinelOne returns.
#[verus_spec(r =>
    ensures
        most_rows(*hunt) == match r {
            Some(n) => Some(n as nat),
            None => None,
        },
        r matches Some(n) ==> n <= 100_000,
)]
fn most(hunt: &Hunt) -> Option<u32> {
    let mut i = 0;
    let mut says = false;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= hunt.stages@.len(),
            says == exists|k: int| 0 <= k < i && limits(#[trigger] hunt.stages@[k]),
            forall|k: int, j: int| 0 <= k < j < i ==> !(limits(#[trigger] hunt.stages@[k])
                && spreads(#[trigger] hunt.stages@[j])),
        decreases hunt.stages@.len() - i,
    ))]
    while i < hunt.stages.len() {
        let stage = &hunt.stages[i];
        if says && expands(stage) {
            proof! {
                let k = choose|k: int| 0 <= k < i && limits(#[trigger] hunt.stages@[k]);
                assert(limits(hunt.stages@[k]) && spreads(hunt.stages@[i as int]));
                assert(says_how_many(*hunt) && spreads_late(*hunt));
            }
            return Some(MOST_RESULTS);
        }
        if limited(stage) {
            says = true;
            proof! { assert(limits(hunt.stages@[i as int])); }
        }
        i += 1;
    }
    if says { None } else { Some(MOST_ROWS) }
}

/// What makes the plans of one hunt.
#[verus_verify]
pub(super) struct Making<'s, 'q> {
    pub session: &'s mut Session<'q>,
    /// The text of the query.
    pub query: &'q str,
    /// The query has `nolimit`.
    pub nolimit: bool,
}

#[verus_verify]
impl<'q> Making<'_, 'q> {
    /// What lowers an expression of a command, whose subqueries found these.
    #[verus_spec(r =>
        ensures
            *r.s == session_of(*self),
            r.query@ == self.query@,
            r.language@ == "powerquery"@,
            r.found@ == found@,
    )]
    pub(super) fn lower<'l>(&'l self, found: &'l [Term]) -> place::Lower<'l, 'q> {
        place::Lower {
            s: &*self.session,
            query: self.query,
            language: "powerquery",
            found,
        }
    }

    /// Says where a part is in the query.
    #[verus_spec(r => ensures dressed(r.formal(), of.formal()))]
    pub(super) fn term_at(&self, of: Term, at: ByteSpan) -> Term {
        of.at(self.session.place(at), self.session.via())
    }

    /// Says where a part is in the query.
    #[verus_spec(r => ensures dressed(r.formal(), of.formal()))]
    pub(super) fn pred_at(&self, of: Predicate, at: ByteSpan) -> Predicate {
        of.at(self.session.place(at), self.session.via())
    }

    /// The text at a place.
    #[verus_spec(r => ensures r@ == source_at(self.query@, at))]
    pub(super) fn text_of(&self, at: ByteSpan) -> &'q str {
        place::source(self.query, at)
    }

    /// The text at a place, as the argument of a box.
    #[verus_spec(r => ensures is_text(r, source_at(self.query@, at)))]
    pub(super) fn argument(&self, at: ByteSpan) -> Argument {
        let text = self.text_of(at);
        proof_decl! { let ghost said = text@; }
        let text = Term::text(text);
        proof_decl! { let ghost bare = text.formal(); }
        let of = self.term_at(text, at);
        let r = Argument::Of(of);
        proof! {
            lemma_dressed_plainly(of.formal(), bare);
            assert forall|x: means::Term| #[trigger] says_term(of.formal(), x) implies x
                == means::Term::Const(Value::Str(said)) by {
                lemma_dressed_term(of.formal(), bare, x);
            }
            assert(is_text(r, said));
        }
        r
    }

    /// A box for the value of an aggregate that is at a place: what it gives of a group goes by the
    /// group, which is the row it is asked on.
    #[verus_spec(r => ensures has_one(names_of(*self), r, source_at(self.query@, at)))]
    pub(super) fn box_term(&self, name: &str, why: Why, at: ByteSpan) -> Term {
        let arg = self.argument(at);
        proof_decl! { let ghost given = arg; }
        let boxed = Boxed::new(name, why, vec![arg, Argument::Row]);
        proof_decl! { let ghost said = boxed; }
        let term = Term::boxed(boxed);
        proof_decl! { let ghost bare = term; }
        let r = self.term_at(term, at);
        proof! {
            assert(said.args@ =~= seq![given, Argument::Row]);
            let text = source_at(self.query@, at);
            lemma_has_one(names_of(*self), r, bare, said, given, text, self.session.speaks());
        }
        r
    }

    /// A command that is not lowered: the engine's answer, made from the table before it.
    #[verus_spec(r =>
        ensures
            goes_on(*final(self), *old(self)),
            knows(*final(known)) == new_table(true),
            forall|k: Knows, may: spec_fn(Hunted, Flow) -> bool| #[trigger]
                flows(plan.formal(), names_of(*old(self)), hunting(*old(self)), k, may)
                    ==> flows(r.formal(), names_of(*final(self)), hunting(*final(self)),
                        new_table(true), box_after(at, may)),
    )]
    pub(super) fn boxed_stage(
        &mut self,
        plan: Plan,
        known: &mut Known,
        name: &str,
        why: Why,
        at: ByteSpan,
    ) -> Plan {
        proof_decl! {
            let ghost (from, names, of) = (plan.formal(), names_of(*self), hunting(*self));
        }
        let arg = self.argument(at);
        proof_decl! { let ghost given = arg; }
        let boxed = Boxed::new(name, why, vec![arg]);
        proof_decl! { let ghost said = boxed; }
        known.opaque();
        let inputs = vec![plan];
        proof! { assert(each(inputs@)->List_0 =~= seq![from]); }
        let node = Plan::boxed(boxed, inputs, BoxRows::Any);
        proof_decl! { let ghost bare = node.formal(); }
        let r = node.at(self.session.place(at), self.session.via());
        proof! {
            assert(said.args@ =~= seq![given]);
            assert(names_of(*self) == names && hunting(*self) == of);
            assert forall|k: Knows, may: spec_fn(Hunted, Flow) -> bool| #[trigger]
                flows(from, names, of, k, may) implies flows(r.formal(), names, of,
                new_table(true), box_after(at, may)) by {
                lemma_box_over(r.formal(), bare, from, said, given, at, names, of, k, may);
            }
        }
        r
    }

    /// Rows that no table gives: the engine's answer.
    #[verus_spec(r =>
        ensures
            flows(r.formal(), names_of(*self), hunting(*self), new_table(true), from_box(at)),
    )]
    fn boxed_source(&self, name: &str, why: Why, at: ByteSpan) -> Plan {
        let arg = self.argument(at);
        proof_decl! { let ghost given = arg; }
        let boxed = Boxed::new(name, why, vec![arg]);
        proof_decl! { let ghost said = boxed; }
        let inputs: Vec<Plan> = Vec::new();
        proof! { assert(each(inputs@)->List_0 =~= Seq::empty()); }
        let node = Plan::boxed(boxed, inputs, BoxRows::Any);
        proof_decl! { let ghost bare = node.formal(); }
        let r = node.at(self.session.place(at), self.session.via());
        proof! {
            assert(said.args@ =~= seq![given]);
            lemma_box_source(r.formal(), bare, said, given, at, names_of(*self), hunting(*self));
        }
        r
    }

    /// A plan under a name of its own, which is evaluated once.
    // It ends: each turn tries another name, and the session has finitely many, far fewer than
    // `usize::MAX`. That bound on a `Vec` is not in vstd.
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[verus_spec(r =>
        ensures
            *final(final(self).session) == *final(old(self).session),
            final(self).query == old(self).query,
            final(self).nolimit == old(self).nolimit,
            final(self).session.speaks() == old(self).session.speaks(),
            exists|name: Text| !is_named(old(self).session.named(), name) && name != "main"@
                && final(self).session.named() == old(self).session.named().push(
                    (name, plan.formal())) && final(self).session.alone()
                == old(self).session.alone().push(name) && #[trigger] refers(r.formal(), name),
    )]
    pub(super) fn shared(&mut self, what: &str, plan: Plan) -> Plan {
        let mut index: usize = 1;
        let mut name = part(what, index);
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                *self == *old(self),
                name@ == nth_name(what@ + "::"@, index as nat),
        ))]
        while self.session.has_plan(&name) {
            index = index.saturating_add(1);
            name = part(what, index);
        }
        proof! {
            lemma_not_main(what@, index as nat);
        }
        self.session.plan(&name, plan, true)
    }

    /// One query: where its rows come from, and its commands in turn. `whole` is a
    /// query whose rows SentinelOne gives all of.
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    #[verus_spec(r =>
        requires
            read_hunt(*hunt),
        ensures
            grows(*final(self), *old(self)),
            neat(knows(r.1)),
            flows(r.0.formal(), names_of(*final(self)), hunting(*final(self)), knows(r.1),
                from_query(*hunt, whole)),
        decreases hunt, 4nat,
    )]
    pub(super) fn pipeline(&mut self, hunt: &Hunt, whole: bool) -> (Plan, Known) {
        // One that is inside of too many gives any rows, all of them.
        #[expect(clippy::collapsible_if, reason = "Verus reads no chain of `let`")]
        if let Start::Unread(of, _) = &hunt.start {
            if of.name == "nesting" {
                let mut known = Known::events();
                known.opaque();
                let plan = self.boxed_source("nesting", Why::Unsupported, hunt.at);
                proof! {
                    assert(is_nested(*hunt));
                    lemma_less(
                        plan.formal(), names_of(*self), hunting(*self), new_table(true),
                        from_box(hunt.at), from_query(*hunt, whole),
                    );
                }
                return (plan, known);
            }
        }
        let (mut plan, mut known) = self.start(&hunt.start);
        proof! {
            assert(!is_nested(*hunt));
            assert forall|s: Hunted, f: Flow| #[trigger] from_start(hunt.start)(s, f)
                implies from_run(*hunt, 0)(s, f) by {
                lemma_none_yet(s, *hunt, f);
            }
            lemma_less(
                plan.formal(), names_of(*self), hunting(*self), knows(known),
                from_start(hunt.start), from_run(*hunt, 0),
            );
        }
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= hunt.stages@.len(),
                read_hunt(*hunt),
                grows(*self, *old(self)),
                neat(knows(known)),
                flows(plan.formal(), names_of(*self), hunting(*self), knows(known),
                    from_run(*hunt, i as nat)),
            decreases hunt.stages@.len() - i,
        ))]
        while i < hunt.stages.len() {
            proof_decl! { let ghost may = from_run(*hunt, i as nat); }
            let (made, next) = self.stage(plan, known, &hunt.stages[i]);
            plan = made;
            known = next;
            proof! {
                lemma_next(
                    plan.formal(), names_of(*self), hunting(*self), knows(known), *hunt, i as nat,
                );
            }
            proof_decl! { let ghost (from, was) = (plan.formal(), *self.session); }
            plan = self.session.eased(plan);
            proof! {
                lemma_eased(
                    from, plan.formal(), was, *self.session, hunting(*self), knows(known),
                    from_run(*hunt, (i + 1) as nat),
                );
            }
            i += 1;
        }
        let most = if whole || self.nolimit {
            None
        } else {
            most(hunt)
        };
        if let Some(most) = most {
            proof_decl! { let ghost (from, k) = (plan.formal(), knows(known)); }
            let at = hunt.at;
            plan = self.ordered(plan, &mut known, at);
            proof_decl! { let ghost (wide, l) = (plan.formal(), knows(known)); }
            let order = self.order(&known, at);
            proof_decl! { let ghost by = order; }
            let first = Limit::by(From::Default, most);
            proof_decl! { let ghost count = first.formal(); }
            let node = plan.keep(first, Per::None, order);
            proof_decl! { let ghost bare = node.formal(); }
            plan = node.at(self.session.place(at), self.session.via());
            proof! {
                lemma_count_set(most, From::Default, count);
                let (names, of, n) = (names_of(*self), hunting(*self), most as nat);
                lemma_kept_in_order(bare, wide, names, of, l, count, n, by);
                lemma_placed(
                    plan.formal(), bare, wide, names, Seq::empty(), firsts(of, l, n),
                );
                lemma_most_rows(plan.formal(), wide, from, names, of, k, l, *hunt, most);
            }
            return (plan, known);
        }
        proof! {
            assert(whole || self.nolimit || most_rows(*hunt) is None);
            lemma_all_rows(
                plan.formal(), names_of(*self), hunting(*self), knows(known), *hunt, whole,
            );
        }
        (plan, known)
    }

    /// Where the rows of a query come from.
    #[verus_spec(r =>
        requires
            read_start(*start),
            !(start matches Start::Unread(of, _) && of.name@ == "nesting"@),
        ensures
            grows(*final(self), *old(self)),
            neat(knows(r.1)),
            flows(r.0.formal(), names_of(*final(self)), hunting(*final(self)), knows(r.1),
                from_start(*start)),
        decreases start, 3nat,
    )]
    fn start(&mut self, start: &Start) -> (Plan, Known) {
        let mut known = Known::events();
        let source = Plan::source(&[SOURCE.to_owned()]);
        proof! {
            lemma_events(source.formal(), names_of(*self), hunting(*self), knows(known));
        }
        let plan = match start {
            Start::Events(None, _) => {
                proof! {
                    lemma_less(
                        source.formal(), names_of(*self), hunting(*self), knows(known),
                        from_events(), from_start(*start),
                    );
                }
                return (source, known);
            }
            Start::Events(Some(part), within) => {
                proof_decl! { let ghost (from, was) = (source.formal(), names_of(*self)); }
                let found = self.found(within);
                let meets = self.condition(part, true, &found);
                proof_decl! { let ghost test = meets; }
                let made = source.filter(meets);
                proof_decl! { let ghost bare = made.formal(); }
                let plan = made.at(self.session.place(part.at), self.session.via());
                proof! {
                    let (names, of, k) = (names_of(*self), hunting(*self), knows(known));
                    lemma_more_flows(from, was, names, of, k, from_events());
                    lemma_first_filter(
                        plan.formal(), bare, from, names, of, found@, test, *part, within@,
                        *start, k,
                    );
                }
                return (plan, known);
            }
            Start::Table(name, at, columns) => {
                known.opaque();
                self.table(name, columns, *at)
            }
            Start::Join(join) => self.join(source, &mut known, join),
            Start::Union(at, queries) => self.union(source, &mut known, queries, *at),
            Start::Unread(of, at) => {
                let why = why(of.closed);
                if of.name == "datasource" {
                    known.opaque();
                    let plan = self.boxed_source(of.name, why, *at);
                    proof! {
                        lemma_less(
                            plan.formal(), names_of(*self), hunting(*self), new_table(true),
                            from_box(*at), from_start(*start),
                        );
                    }
                    plan
                } else {
                    proof_decl! { let ghost (k, n, h) = (knows(known), names_of(*self), hunting(*self)); }
                    let plan = self.boxed_stage(source, &mut known, of.name, why, *at);
                    proof! {
                        assert(flows(source.formal(), n, h, k, from_events()));
                        lemma_less(
                            plan.formal(), names_of(*self), h, new_table(true),
                            box_after(*at, from_events()), from_start(*start),
                        );
                    }
                    plan
                }
            }
        };
        proof_decl! { let ghost (from, was) = (plan.formal(), *self.session); }
        let plan = self.session.eased(plan);
        proof! {
            lemma_eased(
                from, plan.formal(), was, *self.session, hunting(*self), knows(known),
                from_start(*start),
            );
        }
        (plan, known)
    }

    /// One command.
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    #[verus_spec(r =>
        requires
            read_stage(*stage),
            neat(knows(known)),
        ensures
            grows(*final(self), *old(self)),
            neat(knows(r.1)),
            forall|may: spec_fn(Hunted, Flow) -> bool| #[trigger]
                flows(plan.formal(), names_of(*old(self)), hunting(*old(self)), knows(known), may)
                    ==> flows(r.0.formal(), names_of(*final(self)), hunting(*final(self)),
                        knows(r.1), then_stage(may, *stage)),
        decreases stage, 3nat,
    )]
    fn stage(&mut self, plan: Plan, mut known: Known, stage: &Stage) -> (Plan, Known) {
        let at = stage.at;
        proof_decl! { let ghost (from, k, less) = (plan.formal(), knows(known), names_of(*self)); }
        let found = self.found(&stage.within);
        proof_decl! { let ghost (names, of) = (names_of(*self), hunting(*self)); }
        let made = match &stage.does {
            Does::Filter(part) => Ok(self.filter(plan, &mut known, stage, part, &found)),
            Does::Columns(sets) => self.columns(plan, &mut known, stage, sets, &found),
            Does::Let(sets, expand) => self.assign(plan, &mut known, stage, sets, expand, &found),
            Does::Group(group) => self.group(plan, &mut known, stage, group, &found),
            Does::Top(top) => self.top(plan, &mut known, stage, top, &found),
            Does::Sort(keys) => Ok(self.sort(plan, &mut known, stage, keys, &found)),
            Does::Limit(number) => {
                let plan = self.windowed(plan, &mut known, stage, &found);
                proof_decl! { let ghost (wide, l) = (plan.formal(), knows(known)); }
                let made = self.limit(plan, &mut known, *number, at);
                proof! {
                    assert(stage.does == Does::Limit(*number));
                    assert(names_of(*self) == names && hunting(*self) == of);
                    lemma_commands(
                        made.formal(), wide, from, names, found@, of, *stage, k, l,
                        after_knows(knows(known), stage.does),
                    );
                }
                Ok(made)
            }
            Does::Unlimited => {
                self.session
                    .leave_out(at, "nolimit only raises the limits of the query");
                let plan = self.windowed(plan, &mut known, stage, &found);
                proof! {
                    let l = knows(known);
                    lemma_itself(plan.formal(), names, found@, does_so(of, stage.does, l, l));
                    lemma_commands(
                        plan.formal(), plan.formal(), from, names, found@, of, *stage, k, l, l,
                    );
                }
                Ok(plan)
            }
            Does::Parse(source, pieces) => {
                self.parse(plan, &mut known, stage, source, pieces, &found)
            }
            Does::Lookup(lookup) => self.lookup(plan, &mut known, stage, lookup, &found),
            Does::Save(name) => {
                let made = plan.write(name);
                proof_decl! { let ghost bare = made.formal(); }
                let plan = made.at(self.session.place(at), self.session.via());
                proof! {
                    lemma_written(
                        from, bare, plan.formal(), opentide_semantics::json::Json::Str(name@),
                        names, of, k,
                    );
                }
                // It returns a row of its own that says what it saved.
                Err((plan, "savelookup", Why::Closed))
            }
            Does::Unread(of) => Err((plan, of.name, why(of.closed))),
        };
        match made {
            Ok(plan) => {
                let r = after(known, stage);
                proof! {
                    assert forall|may: spec_fn(Hunted, Flow) -> bool| #[trigger]
                        flows(from, less, of, k, may) implies flows(plan.formal(), names, of,
                        knows(r), then_stage(may, *stage)) by {
                        lemma_more_flows(from, less, names, of, k, may);
                        lemma_stage(
                            plan.formal(), from, names, of, found@, *stage, k, knows(r), may,
                        );
                    }
                }
                (plan, r)
            }
            Err((plan, name, why)) => {
                proof_decl! { let ghost same = plan.formal(); }
                proof! { assert(names_of(*self) == names && hunting(*self) == of); }
                let plan = self.boxed_stage(plan, &mut known, name, why, at);
                proof! {
                    assert(names_of(*self) == names && hunting(*self) == of);
                    assert forall|may: spec_fn(Hunted, Flow) -> bool| #[trigger]
                        flows(from, less, of, k, may) implies flows(plan.formal(), names, of,
                        new_table(true), then_stage(may, *stage)) by {
                        lemma_more_flows(from, less, names, of, k, may);
                        assert(flows(same, names, of, k, may));
                        lemma_boxed_stage(
                            plan.formal(), names, of, new_table(true), *stage, may,
                        );
                    }
                }
                (plan, known)
            }
        }
    }
}

/// The name of a plan that a hunt shares: what it is of, and a number.
// unproved(library): how a number is written is the standard library's
#[verus_verify(external_body)]
#[verus_spec(r => ensures r@ == nth_name(what@ + "::"@, index as nat))]
fn part(what: &str, index: usize) -> String {
    format!("{what}::{index}")
}

/// A command that is not lowered after all: the plan before it, the name of its
/// box, and why.
pub(super) type Refused = (Plan, &'static str, Why);

/// Why a command that is not said is not.
#[verus_spec]
const fn why(closed: bool) -> Why {
    if closed {
        Why::Closed
    } else {
        Why::Unsupported
    }
}
