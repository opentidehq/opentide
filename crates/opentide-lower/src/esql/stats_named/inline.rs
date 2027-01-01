//! `INLINE STATS`: each row with what the aggregates give of its groups.
//!
//! Where a key may be a list, a row is in a group for each of its values. The `STATS` of the
//! same fields ([`Lower::split_stats`]) gives the groups, and each row takes those whose keys
//! are among its own.
//!
//! Verus: pending #5242
#[cfg(verus_keep_ghost)]
mod found;
#[cfg(verus_keep_ghost)]
mod given;
#[cfg(verus_keep_ghost)]
mod looked;
#[cfg(verus_keep_ghost)]
mod written;

use opentide_core::ByteSpan;
use opentide_esql::reading::{Field, Says, Stats};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
use vstd::prelude::*;

use super::super::expr::{Column, Columns, Env, Lower, Stands};
#[cfg(verus_keep_ghost)]
use super::super::value::doubled;
use super::super::value::{Val, stored};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Agg, Aggregate, Keys, Op, Plan, Predicate, Term};
#[cfg(verus_keep_ghost)]
use crate::made::nodes::says_aggregate;
#[cfg(verus_keep_ghost)]
use crate::made::{says, says_plan, says_term};
use crate::words::{OnEmpty, Truth};

/// A key of an `INLINE STATS`.
#[verus_verify]
struct KeyOf {
    /// The column that it is.
    name: String,
    /// What it is, on a row as it comes.
    value: Val,
    /// Whether it is the column of its own name, which is there already.
    own: bool,
}

impl Lower<'_> {
    /// `INLINE STATS`, of the fields that nothing shadows.
    pub(in crate::esql) fn inline_stats(
        &mut self,
        plan: Plan,
        stats: &Stats,
        at: ByteSpan,
    ) -> Option<Plan> {
        if self.env.series || self.aggs.is_some() {
            return None;
        }
        let kept = self.unshadowed(stats)?;
        if kept.by.len() != stats.by.len() || kept.gives.len() != stats.gives.len() {
            self.say_shadowed(stats, &kept);
        }
        let keys = self.inline_keys(&kept.by)?;
        if keys.iter().all(|key| key.value.one) {
            return self.inline_window(plan, &kept, at);
        }
        self.inline_lists(plan, &kept, keys, at)
    }

    /// The keys, each read on the rows as they come.
    fn inline_keys(&mut self, by: &[Field]) -> Option<Vec<KeyOf>> {
        let mut keys = Vec::new();
        for field in by {
            let asked = self.asked(field)?;
            let own = match &field.value.says {
                Says::Name(Some(name)) => {
                    *name == asked.name && self.env.column(name).stored == stored(name)
                }
                _ => false,
            };
            let name = asked.name;
            let value = self.value(&field.value, Stands::default());
            keys.push(KeyOf { name, value, own });
        }
        Some(keys)
    }

    /// An `INLINE STATS` of which a key may be a list.
    fn inline_lists(
        &mut self,
        plan: Plan,
        stats: &Stats,
        keys: Vec<KeyOf>,
        at: ByteSpan,
    ) -> Option<Plan> {
        let env = same_env(&self.env);
        self.named += 1;
        let n = self.named;
        let rows = self.s.plan(&once_name("rows", n), plan, true);
        let groups = self.split_stats(rows.again(), stats, at)?;
        let groups = self.s.plan(&once_name("groups", n), groups, true);
        let found = std::mem::replace(&mut self.env, env);
        let names = self.names_of(&stats.gives)?;
        for name in &names {
            let ty = found.column(name).ty;
            let column = Column::made(name, ty, false);
            self.env.columns.insert(name.clone(), column);
        }
        for key in &keys {
            let column = Column::made(&key.name, key.value.ty, key.value.one);
            self.env.columns.insert(key.name.clone(), column);
        }
        let place = self.s.place(at);
        let base = match keys_set(&keys) {
            Some(set) => rows.map(set).at(place, self.s.via()),
            None => rows,
        };
        let base = base.without(all_stored(&names)).at(place, self.s.via());
        let found = finding(groups, &keys, &names);
        Some(
            base.apply(params(&keys), found, true)
                .at(place, self.s.via()),
        )
    }

    /// The names of some fields.
    fn names_of(&self, of: &[Field]) -> Option<Vec<String>> {
        let mut names = Vec::new();
        for field in of {
            names.push(self.asked(field)?.name);
        }
        Some(names)
    }
}

/// The same columns.
fn same_env(of: &Env) -> Env {
    let mut columns = Vec::new();
    for (name, column) in &of.columns.0 {
        let same = Column {
            stored: column.stored.clone(),
            ty: column.ty,
            one: column.one,
        };
        columns.push((name.clone(), same));
    }
    Env {
        columns: Columns(columns),
        open: of.open,
        ecs: of.ecs,
        clock: of.clock,
        series: of.series,
    }
}

/// The name of a plan that is evaluated once, by `format!`.
fn once_name(what: &str, n: usize) -> String {
    format!("{what}::{n}")
}

/// The names of the module for some columns.
fn all_stored(names: &[String]) -> Vec<String> {
    names.iter().map(|name| stored(name)).collect()
}

/// The keys that are no columns of the rows yet; none where each is.
fn keys_set(keys: &[KeyOf]) -> Option<Vec<(String, Term)>> {
    let mut set = Vec::new();
    for key in keys {
        if !key.own {
            set.push((stored(&key.name), key.value.term.again()));
        }
    }
    if set.is_empty() { None } else { Some(set) }
}

/// What the plan of the groups is asked with: the keys of a row.
#[verus_spec(r =>
    ensures
        r@.len() == keys@.len(),
        forall|k: int| 0 <= k < keys@.len() ==> (#[trigger] r@[k]).0@ == doubled(keys@[k].name@),
        forall|k: int, x: means::Term|
            0 <= k < keys@.len() && #[trigger] says_term(r@[k].1.formal(), x) ==> x
                == means::Term::Field(doubled(keys@[k].name@), None),
)]
fn params(keys: &[KeyOf]) -> Vec<(String, Term)> {
    let mut all: Vec<(String, Term)> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= keys@.len(),
            all@.len() == i,
            forall|k: int| 0 <= k < i ==> (#[trigger] all@[k]).0@ == doubled(keys@[k].name@),
            forall|k: int, x: means::Term|
                0 <= k < i && #[trigger] says_term(all@[k].1.formal(), x) ==> x
                    == means::Term::Field(doubled(keys@[k].name@), None),
        decreases keys@.len() - i,
    ))]
    while i < keys.len() {
        let name = stored(&keys[i].name);
        let field = Term::field(&name, None);
        all.push((name, field));
        i += 1;
    }
    all
}

/// Whether a group is one of the row: each of its keys is among the row's, and a null is one
/// like another.
#[verus_spec(r =>
    ensures
        r@.len() == keys@.len(),
        forall|k: int, p: means::Predicate|
            0 <= k < keys@.len() && #[trigger] says(r@[k].formal(), p) ==> found::is_key_test(
                p,
                doubled(keys@[k].name@),
            ),
)]
fn meets(keys: &[KeyOf]) -> Vec<Predicate> {
    let mut all: Vec<Predicate> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= keys@.len(),
            all@.len() == i,
            forall|k: int, p: means::Predicate|
                0 <= k < i && #[trigger] says(all@[k].formal(), p) ==> found::is_key_test(
                    p,
                    doubled(keys@[k].name@),
                ),
        decreases keys@.len() - i,
    ))]
    while i < keys.len() {
        let name = stored(&keys[i].name);
        let field = Term::field(&name, None);
        let passed = Term::param(&name);
        proof_decl! { let ghost (of, with) = (field, passed); }
        let values = vec![passed];
        proof_decl! { let ghost list = values@; }
        let same = Predicate::test(field, Op::Eq(None), values, Truth::False);
        proof_decl! { let ghost first = same; }
        let test = same.both_missing(Truth::True);
        proof! {
            assert(list =~= seq![with]);
            assert forall|p: means::Predicate| #[trigger]
                says(test.formal(), p) implies found::is_key_test(p, name@) by {
                written::lemma_key_test(of, with, list, first, test, name@, p);
            }
        }
        all.push(test);
        i += 1;
    }
    all
}

/// What each of some columns has in the groups of a row, each value of a list.
#[verus_spec(r =>
    ensures
        r@.len() == names@.len(),
        forall|k: int, a: means::Aggregate|
            0 <= k < names@.len() && #[trigger] says_aggregate(r@[k].formal(), a)
                ==> found::is_gathering(a, doubled(names@[k]@)),
)]
fn gathered(names: &[String]) -> Vec<Aggregate> {
    let mut all: Vec<Aggregate> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= names@.len(),
            all@.len() == i,
            forall|k: int, a: means::Aggregate|
                0 <= k < i && #[trigger] says_aggregate(all@[k].formal(), a)
                    ==> found::is_gathering(a, doubled(names@[k]@)),
        decreases names@.len() - i,
    ))]
    while i < names.len() {
        let name = stored(&names[i]);
        let field = Term::field(&name, None);
        proof_decl! { let ghost of = field; }
        let list = Agg::List(field);
        let first = Aggregate::new(&name, list);
        proof_decl! { let ghost one = first; }
        let second = first.with("elements", "each");
        proof_decl! { let ghost two = second; }
        let third = second.with("empty", "missing");
        proof! {
            assert forall|a: means::Aggregate| #[trigger]
                says_aggregate(third.formal(), a) implies found::is_gathering(a, name@) by {
                written::lemma_gathering(of, one, two, third, name@, a);
            }
        }
        all.push(third);
        i += 1;
    }
    all
}

verus! {

/// The names of the module for some columns.
spec fn module_names(names: Seq<String>) -> Seq<Text> {
    Seq::new(names.len(), |k: int| doubled(names[k]@))
}

/// The same of the keys.
spec fn key_names(keys: Seq<KeyOf>) -> Seq<Text> {
    Seq::new(keys.len(), |k: int| doubled(keys[k].name@))
}

} // verus!

/// The plan that finds the groups of a row.
#[verus_spec(r =>
    ensures
        forall|p: means::Plan| #[trigger]
            says_plan(r.formal(), p) ==> exists|q: means::Plan| #[trigger]
                found::is_finding(
                    p,
                    q,
                    key_names(keys@),
                    module_names(names@),
                ) && says_plan(groups.formal(), q),
)]
fn finding(groups: Plan, keys: &[KeyOf], names: &[String]) -> Plan {
    proof_decl! { let ghost input = groups; }
    let tests = meets(keys);
    proof_decl! { let ghost each_test = tests@; }
    let condition = Predicate::all(tests);
    proof_decl! { let ghost all = condition; }
    let among = groups.filter(condition);
    proof_decl! { let ghost filtered = among; }
    let aggs = gathered(names);
    proof_decl! { let ghost each_agg = aggs@; }
    let found = among.group(Keys::None, aggs, OnEmpty::Row);
    proof! {
        assert(crate::made::nodes::is_node(
            found.formal(),
            "group"@,
            seq![
                ("input"@, filtered.formal()),
                ("keys"@, crate::made::each_pair(Seq::empty())),
                ("aggs"@, crate::made::each(each_agg)),
                ("on_empty"@, OnEmpty::Row.formal()),
            ],
        )) by {
            let none = Seq::<(Seq<char>, opentide_semantics::json::Json)>::empty();
            assert(seq![
                ("input"@, filtered.formal()),
                ("keys"@, crate::made::each_pair(Seq::empty())),
            ] + none + seq![("aggs"@, crate::made::each(each_agg))] + seq![
                ("on_empty"@, OnEmpty::Row.formal()),
            ] =~= seq![
                ("input"@, filtered.formal()),
                ("keys"@, crate::made::each_pair(Seq::empty())),
                ("aggs"@, crate::made::each(each_agg)),
                ("on_empty"@, OnEmpty::Row.formal()),
            ]);
        }
        let stored_keys = key_names(keys@);
        let stored_names = module_names(names@);
        assert forall|p: means::Plan| #[trigger]
            says_plan(found.formal(), p) implies exists|q: means::Plan| #[trigger]
            found::is_finding(p, q, stored_keys, stored_names) && says_plan(input.formal(), q) by {
            written::lemma_finding_read(
                input,
                each_test,
                all,
                filtered,
                each_agg,
                found,
                stored_keys,
                stored_names,
                p,
            );
        }
    }
    found
}
