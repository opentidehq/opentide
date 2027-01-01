//! `INLINE STATS`: each row with what the aggregates give of its groups.
//!
//! Where a key may be a list, a row is in a group for each of its values. The `STATS` of the
//! same fields ([`Lower::split_stats`]) gives the groups, and each row takes those whose keys
//! are among its own.
//!
//! Verus: pending #5242
#[cfg(verus_keep_ghost)]
mod composed;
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
use crate::form::{Agg, Aggregate, Keys, Op, Plan, Predicate, Term, Via};
#[cfg(verus_keep_ghost)]
use crate::made::lemma_dressed_plan;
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
        Some(joined(rows, groups, &keys, &names, place, self.s.via()))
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
#[verus_spec(r =>
    ensures
        r@.len() == names@.len(),
        forall|k: int| 0 <= k < names@.len() ==> (#[trigger] r@[k])@ == doubled(names@[k]@),
)]
fn all_stored(names: &[String]) -> Vec<String> {
    let mut all: Vec<String> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= names@.len(),
            all@.len() == i,
            forall|k: int| 0 <= k < i ==> (#[trigger] all@[k])@ == doubled(names@[k]@),
        decreases names@.len() - i,
    ))]
    while i < names.len() {
        all.push(stored(&names[i]));
        i += 1;
    }
    all
}

verus! {

/// Whether a set has the keys at `places`, which are those that are no columns of their own.
spec fn sets_keys(set: Seq<(String, Term)>, keys: Seq<KeyOf>, places: Seq<int>) -> bool {
    &&& places.len() == set.len()
    &&& forall|i: int, j: int|
        0 <= i < j < places.len() ==> #[trigger] places[i] < #[trigger] places[j]
    &&& forall|j: int|
        0 <= j < places.len() ==> {
            &&& 0 <= #[trigger] places[j] < keys.len()
            &&& !keys[places[j]].own
            &&& set[j].0@ == doubled(keys[places[j]].name@)
            &&& set[j].1.formal() == keys[places[j]].value.term.formal()
        }
    &&& forall|k: int| 0 <= k < keys.len() && !(#[trigger] keys[k]).own ==> places.contains(k)
}

} // verus!
/// The keys that are no columns of the rows yet; none where each is.
#[verus_spec(r =>
    ensures
        r matches Some(set) ==> exists|places: Seq<int>|
            #[trigger] sets_keys(set@, keys@, places),
        r is None ==> forall|k: int| 0 <= k < keys@.len() ==> (#[trigger] keys@[k]).own,
)]
fn keys_set(keys: &[KeyOf]) -> Option<Vec<(String, Term)>> {
    let mut set: Vec<(String, Term)> = Vec::new();
    let mut i = 0;
    proof_decl! { let ghost mut places = Seq::<int>::empty(); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= keys@.len(),
            places.len() == set@.len(),
            forall|a: int, b: int|
                0 <= a < b < places.len() ==> #[trigger] places[a] < #[trigger] places[b],
            forall|j: int|
                0 <= j < places.len() ==> {
                    &&& 0 <= #[trigger] places[j] < i
                    &&& !keys@[places[j]].own
                    &&& set@[j].0@ == doubled(keys@[places[j]].name@)
                    &&& set@[j].1.formal() == keys@[places[j]].value.term.formal()
                },
            forall|k: int| 0 <= k < i && !(#[trigger] keys@[k]).own ==> places.contains(k),
        decreases keys@.len() - i,
    ))]
    while i < keys.len() {
        if !keys[i].own {
            proof_decl! { let ghost before = places; }
            set.push((stored(&keys[i].name), keys[i].value.term.again()));
            proof! {
                places = places.push(i as int);
                assert forall|k: int| 0 <= k <= i && !(#[trigger] keys@[k]).own implies places
                    .contains(k) by {
                    if k < i {
                        let j = choose|j: int| 0 <= j < before.len() && before[j] == k;
                        assert(places[j] == k);
                    } else {
                        assert(places[places.len() - 1] == k);
                    }
                }
            }
        }
        i += 1;
    }
    let r = if set.is_empty() {
        proof! {
            assert forall|k: int| 0 <= k < keys@.len() implies (#[trigger] keys@[k]).own by {
                if !keys@[k].own {
                    assert(places.contains(k));
                }
            }
        }
        None
    } else {
        Some(set)
    };
    proof! {
        if r is Some {
            assert(sets_keys(r->0@, keys@, places));
        }
    }
    r
}

/// Each row with what its groups have: the keys set and the names that are given gone, and
/// the groups found for each.
#[verus_spec(r =>
    ensures
        forall|p: means::Plan| #[trigger]
            says_plan(r.formal(), p) ==> composed::is_joined(
                p,
                rows.formal(),
                groups.formal(),
                key_names(keys@),
                owns(keys@),
                key_terms(keys@),
                module_names(names@),
            ),
)]
fn joined(
    rows: Plan,
    groups: Plan,
    keys: &[KeyOf],
    names: &[String],
    place: ByteSpan,
    via: &[Via],
) -> Plan {
    proof_decl! { let ghost (read, grouped) = (rows, groups); }
    let set = keys_set(keys);
    proof_decl! { let ghost given = set; }
    let keyed = match set {
        Some(set) => {
            proof_decl! { let ghost all = set@; }
            let map = rows.map(set);
            proof_decl! { let ghost made = map; }
            let keyed = map.at(place, via);
            proof! {
                assert forall|m: means::Plan| #[trigger]
                    says_plan(keyed.formal(), m) implies composed::sets_over(
                    m,
                    read.formal(),
                    key_names(keys@),
                    owns(keys@),
                    key_terms(keys@),
                ) by {
                    lemma_dressed_plan(keyed.formal(), made.formal(), m);
                    let places = choose|places: Seq<int>| #[trigger]
                        sets_keys(all, keys@, places);
                    composed::lemma_sets_read(
                        read,
                        all,
                        made,
                        key_names(keys@),
                        owns(keys@),
                        key_terms(keys@),
                        places,
                        m,
                    );
                }
            }
            keyed
        }
        None => rows,
    };
    let stored_names = all_stored(names);
    proof_decl! { let ghost (below, gone) = (keyed, stored_names@); }
    let dropped = keyed.without(stored_names);
    proof_decl! { let ghost made = dropped; }
    let base = dropped.at(place, via);
    let found = finding(groups, keys, names);
    let passed = params(keys);
    proof_decl! { let ghost (finds, sent) = (found, passed@); }
    let apply = base.apply(passed, found, true);
    proof_decl! { let ghost applied = apply; }
    let r = apply.at(place, via);
    proof! {
        assert forall|p: means::Plan| #[trigger]
            says_plan(r.formal(), p) implies composed::is_joined(
            p,
            read.formal(),
            grouped.formal(),
            key_names(keys@),
            owns(keys@),
            key_terms(keys@),
            module_names(names@),
        ) by {
            lemma_dressed_plan(r.formal(), applied.formal(), p);
            composed::lemma_apply_read(base, sent, finds, applied, key_names(keys@), p);
            let input = *p->Apply_input;
            lemma_dressed_plan(base.formal(), made.formal(), input);
            composed::lemma_drop_read(below, gone, made, module_names(names@), input);
            let m = *input->Map_input;
            let q = choose|q: means::Plan| #[trigger]
                found::is_finding(*p->Apply_plan, q, key_names(keys@), module_names(names@))
                    && says_plan(grouped.formal(), q);
            if given is None {
                assert forall|k: int| 0 <= k < keys@.len() implies #[trigger] owns(keys@)[k] by {
                    assert(keys@[k].own);
                }
            }
        }
    }
    r
}

verus! {

/// Which keys are columns of their own.
spec fn owns(keys: Seq<KeyOf>) -> Seq<bool> {
    Seq::new(keys.len(), |k: int| keys[k].own)
}

/// What each key is written as.
spec fn key_terms(keys: Seq<KeyOf>) -> Seq<opentide_semantics::json::Json> {
    Seq::new(keys.len(), |k: int| keys[k].value.term.formal())
}

} // verus!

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
