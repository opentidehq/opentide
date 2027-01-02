//! `GROUP-BY`, `DISTINCT` and the functions of rows: a row for each group.
//!
//! What is proved: there is a row for each different key, with the columns that `results`
//! says, and what a later `LIMIT` sorts it by.
use opentide_core::ByteSpan;
use opentide_exabeam::statements::{Function, Selected, Shows, Statement};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::admits;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
use vstd::prelude::*;

use super::column::{Column, Holds};
#[cfg(verus_keep_ghost)]
use super::given::{How, May, given, known_by, knows, lemma_given_wider, lowers, sorts, then};
use super::glyphs::{is, lower, starts};
#[cfg(verus_keep_ghost)]
use super::grouped_columns::{
    agg_places, all_keys, asked_shown, counted_name, has_column_name, is_listed, is_made_agg,
    lemma_listed_new, lemma_listed_same, listed_names, made_name, names_apart,
};
#[cfg(verus_keep_ghost)]
use super::grouped_keys::{any_places, grouped_as, has_such_name, is_any_made};
#[cfg(verus_keep_ghost)]
use super::grouped_made::{is_extended, lemma_carried, lemma_extended_more, lemma_listed_apart};
use super::grouped_own::{counted_as, grouped_name, has_column_like, has_group_name, holds_list};
#[cfg(verus_keep_ghost)]
use super::grouped_runs::are_aggregates;
#[cfg(verus_keep_ghost)]
use super::grouped_sorted::{is_sorted_from, is_sorter, lemma_sorter_grows};
#[cfg(verus_keep_ghost)]
use super::grouped_told::{
    apart, is_aggregate, is_group_of, key_term, lemma_cased_key, lemma_found_key, lemma_group_made,
    lemma_known_key, lemma_new_key, lemma_one_more, read_of_group, reads_fields,
};
#[cfg(verus_keep_ghost)]
use super::grouped_whole::{Made, is_made, is_map_over, lemma_grouped, selects};
#[cfg(verus_keep_ghost)]
use super::meaning::{self, Asked, Named, field_of};
use super::names::{group_fields, groups};
use super::place::{Lower, unknown};
#[cfg(verus_keep_ghost)]
use super::results::{self, Known, Row, Setting, asked_names};
use super::select::{Listed, called};
#[cfg(verus_keep_ghost)]
use super::select::{listed_from, none_beside, projected};
#[cfg(verus_keep_ghost)]
use super::select_node_told::{renamed, renaming};
#[cfg(verus_keep_ghost)]
use crate::form::Unknown;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Agg, Aggregate, Choice, Keys, Plan, Term};
#[cfg(verus_keep_ghost)]
use crate::made::nodes::aggregate_json;
#[cfg(verus_keep_ghost)]
use crate::made::{dressed, lemma_dressed_plan, says_plan};
#[cfg(verus_keep_ghost)]
use crate::told::worth;
use crate::words::{ListKey, MissingKey, OnEmpty};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Value;

/// The place of the column of this name among some, in any case, where there is one.
#[verus_spec(r =>
    ensures
        match r {
            Some(i) => i < all@.len() && meaning::lower(all@[i as int].name@) == meaning::lower(name@),
            None => forall|j: int| 0 <= j < all@.len() ==> meaning::lower((#[trigger] all@[j]).name@) != meaning::lower(name@),
        },
)]
fn place_in(all: &[Column], name: &str) -> Option<usize> {
    let small = lower(name);
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= all@.len(),
            small@ == meaning::lower(name@),
            forall|j: int| 0 <= j < i ==> meaning::lower((#[trigger] all@[j]).name@) != small@,
        decreases all@.len() - i,
    ))]
    while i < all.len() {
        if is(&all[i].name, &small) {
            return Some(i);
        }
        i += 1;
    }
    None
}

/// What a function of a group makes of its field.
#[verus_spec(r =>
    ensures
        is_aggregate(r, function, match field {
            Some(of) => Some(of.means()),
            None => None,
        }),
)]
fn aggregated(function: Function, field: Option<&Column>) -> Agg {
    match field {
        None => Agg::Rows,
        Some(of) => {
            let read = of.term();
            match function {
                Function::Count => Agg::Count(read),
                Function::Min => Agg::Min(read),
                Function::Max => Agg::Max(read),
                Function::Sum => Agg::Sum(read),
                Function::Avg => Agg::Avg(read),
            }
        }
    }
}

/// What a row is grouped by, of a field: no page says whether the case of a text counts.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope| admits(w.module, w.env) ==> #[trigger] worth(w, r, at, key_term(w.env, key.means(), at.row)),
)]
fn grouping(key: &Column) -> Term {
    match key.holds {
        Holds::Text | Holds::Unknown | Holds::List => {
            let why = unknown("group_case");
            let read = key.term();
            let args = vec![key.term()];
            proof_decl! { let ghost (first, given) = (read, args@); }
            let call = Term::call("lower", args);
            proof_decl! { let ghost made = call.formal(); }
            let cased = call.with("case", "simple");
            proof_decl! { let ghost with_case = cased.formal(); }
            // A text of each value of a list, as `results` has it: without this a
            // list of several would have no key.
            let lowered = cased.with("lists", "each");
            proof_decl! { let ghost each_one = lowered; }
            let r = Term::open(&why, read, lowered);
            proof! {
                lemma_cased_key(*key, why, first, given, seq![made, with_case, each_one.formal()], each_one, r);
            }
            r
        }
        _ => key.term(),
    }
}

/// The columns of the result of a group.
#[verus_verify]
struct Parts {
    /// Those that show a field of the group, read by the name that the group has it by.
    out: Vec<Listed>,
    /// The names of the functions.
    counted: Vec<String>,
    /// The functions.
    aggs: Vec<Aggregate>,
}

#[verus_verify]
impl Lower<'_, '_> {
    /// The fields that a statement puts rows together by, each once.
    #[verus_spec(r =>
        ensures
            apart(sorts(r@)),
            forall|k: Known| #[trigger] knows(*self.shown, k)
                && (results::groups(*of) || reads_fields(columns@))
                ==> sorts(r@) == results::keys_of(asked_names(k), *of, columns@),
    )]
    fn keys(&self, of: &Statement, columns: &[Selected]) -> Vec<Column> {
        let mut keys: Vec<Column> = Vec::new();
        let mut i = 0;
        proof_decl! {
            let ghost q = asked_names(known_by(*self.shown, None, None));
        }
        proof! { assert(sorts(keys@) =~= Seq::<Named>::empty()); }
        if groups(of) {
            let fields = group_fields(of);
            proof_decl! {
                let ghost read = fields@.map_values(|field: String| meaning::field_of(q, field@));
            }
            proof! { assert(read.take(0) =~= Seq::<Named>::empty()); }
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    i <= fields@.len(),
                    q == asked_names(known_by(*self.shown, None, None)),
                    read == fields@.map_values(|field: String| meaning::field_of(q, field@)),
                    apart(sorts(keys@)),
                    sorts(keys@) == results::each_once(read.take(i as int)),
                decreases fields@.len() - i,
            ))]
            while i < fields.len() {
                let key = self.shown.column(&fields[i]);
                proof! {
                    assert(key.means() == read[i as int]);
                    lemma_one_more(read, i as int);
                }
                let is_new = place_in(&keys, &key.name).is_none();
                proof! {
                    if is_new {
                        lemma_new_key(keys@, key);
                    } else {
                        lemma_known_key(keys@, key);
                    }
                }
                if is_new {
                    keys.push(key);
                }
                i += 1;
            }
            proof! { assert(read.take(fields@.len() as int) =~= read); }
        } else {
            proof_decl! {
                let ghost read = columns@.map_values(|column: Selected| results::read_by(q, column));
            }
            proof! { assert(read.take(0) =~= Seq::<Named>::empty()); }
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    i <= columns@.len(),
                    q == asked_names(known_by(*self.shown, None, None)),
                    read == columns@.map_values(|column: Selected| results::read_by(q, column)),
                    apart(sorts(keys@)),
                    reads_fields(columns@) ==> sorts(keys@) == results::each_once(read.take(i as int)),
                decreases columns@.len() - i,
            ))]
            while i < columns.len() {
                let listed = self.column_of(columns, i);
                let key = listed.from;
                proof! {
                    if reads_fields(columns@) {
                        assert(columns@[i as int].shows is Field || !(columns@[i as int].shows is Star)
                            && columns@[i as int].alias is Some);
                        assert(listed_from(q, columns@, i as int, listed.name@) == read[i as int]);
                        assert(key.means() == read[i as int]);
                    }
                    lemma_one_more(read, i as int);
                }
                let is_new = place_in(&keys, &key.name).is_none();
                proof! {
                    if is_new {
                        lemma_new_key(keys@, key);
                    } else {
                        lemma_known_key(keys@, key);
                    }
                }
                if is_new {
                    keys.push(key);
                }
                i += 1;
            }
            proof! { assert(read.take(columns@.len() as int) =~= read); }
        }
        proof! {
            assert forall|k: Known| #[trigger] knows(*self.shown, k) implies asked_names(k) == q by {}
        }
        keys
    }

    /// A field as a column of the result of the group.
    #[verus_spec(r =>
        ensures
            match r {
                Some(column) => results::is_among(sorts(keys@), from.means())
                    && read_of_group(sorts(keys@), from.means(), column.means()),
                None => !results::is_among(sorts(keys@), from.means()),
            },
    )]
    fn of_group(&self, keys: &[Column], from: Column) -> Option<Column> {
        let found = place_in(keys, &from.name);
        proof! { lemma_found_key(keys@, from, found); }
        match found {
            Some(i) => Some(Column::new(keys[i].name.clone(), from.holds)),
            None => None,
        }
    }

    /// The columns that a `SELECT` has of the result of the group.
    #[verus_spec(r =>
        ensures
            r.counted@.len() == agg_places(columns@, columns@.len() as int).len(),
            r.aggs@.len() == r.counted@.len(),
            forall|n: int| #![trigger r.counted@[n]] 0 <= n < r.counted@.len() ==> {
                let place = agg_places(columns@, columns@.len() as int)[n];
                &&& r.counted@[n]@ == counted_name(asked_shown(*self.shown), sorts(keys@), columns@, place)
                &&& is_made_agg(asked_shown(*self.shown), columns@[place], r.counted@[n]@, r.aggs@[n].formal())
            },
            names_apart(listed_names(r.out@)),
            all_keys(asked_shown(*self.shown), sorts(keys@), columns@)
                ==> is_listed(asked_shown(*self.shown), sorts(keys@), columns@, columns@.len() as int, listed_names(r.out@)),
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(clippy::too_many_lines, reason = "most of them are its proof")
    )]
    fn parts(&self, columns: &[Selected], keys: &[Column], at: ByteSpan) -> Parts {
        let mut parts = Parts {
            out: Vec::new(),
            counted: Vec::new(),
            aggs: Vec::new(),
        };
        let mut i = 0;
        proof_decl! {
            let ghost q = asked_shown(*self.shown);
            let ghost read = sorts(keys@);
        }
        proof! { assert(listed_names(parts.out@) =~= Seq::empty()); }
        let long = has_column_like(keys);
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= columns@.len(),
                q == asked_shown(*self.shown),
                read == sorts(keys@),
                long == has_column_name(read),
                parts.counted@.len() == agg_places(columns@, i as int).len(),
                parts.aggs@.len() == parts.counted@.len(),
                forall|n: int| #![trigger parts.counted@[n]] 0 <= n < parts.counted@.len() ==> {
                    let place = agg_places(columns@, i as int)[n];
                    &&& parts.counted@[n]@ == counted_name(q, read, columns@, place)
                    &&& is_made_agg(q, columns@[place], parts.counted@[n]@, parts.aggs@[n].formal())
                },
                names_apart(listed_names(parts.out@)),
                all_keys(q, read, columns@) ==> is_listed(q, read, columns@, i as int, listed_names(parts.out@)),
            decreases columns@.len() - i,
        ))]
        while i < columns.len() {
            let one = self.column_of(columns, i);
            proof! {
                assert(knows(*self.shown, known_by(*self.shown, None, None)));
                assert(one.name@ == made_name(q, columns@, i as int));
                if !(columns@[i as int].shows is Aggregate) && all_keys(q, read, columns@) {
                    assert(listed_from(q, columns@, i as int, one.name@) == one.from.means());
                    assert(one.from.means() == results::read_by(q, columns@[i as int]));
                }
            }
            proof_decl! { let ghost (names, out, aggs_before) = (parts.counted@, listed_names(parts.out@), parts.aggs@); }
            if let Shows::Aggregate(function, field) = &columns[i].shows {
                let agg = match field {
                    Some(field) => aggregated(*function, Some(&self.shown.column(field))),
                    None => aggregated(*function, None),
                };
                proof_decl! { let ghost asked = agg; }
                let name = counted_as(keys, &one.name, long);
                proof! { assert(name@ == counted_name(q, read, columns@, i as int)); }
                let agg = Aggregate::new(&name, agg);
                proof_decl! { let ghost bare = agg.formal(); }
                let agg = agg.at(self.s.place(at), self.s.via());
                proof! {
                    assert(dressed(agg.formal(), aggregate_json(name@, asked)));
                    assert(is_made_agg(q, columns@[i as int], name@, agg.formal()));
                }
                parts.aggs.push(agg);
                parts.counted.push(name);
                proof! {
                    assert(agg_places(columns@, i + 1) == agg_places(columns@, i as int).push(i as int));
                    assert forall|n: int| #![trigger parts.counted@[n]] 0 <= n < parts.counted@.len() implies {
                        let place = agg_places(columns@, i + 1)[n];
                        &&& parts.counted@[n]@ == counted_name(q, read, columns@, place)
                        &&& is_made_agg(q, columns@[place], parts.counted@[n]@, parts.aggs@[n].formal())
                    } by {
                        if n < names.len() {
                            assert(parts.counted@[n] == names[n]);
                            assert(parts.aggs@[n] == aggs_before[n]);
                        }
                    }
                    if all_keys(q, read, columns@) {
                        lemma_listed_same(q, read, columns@, i as int, out);
                    }
                }
            } else {
                proof! { assert(agg_places(columns@, i + 1) == agg_places(columns@, i as int)); }
                if called(&parts.out, &one.name).is_none() {
                    proof! {
                        assert forall|e: int| 0 <= e < out.len() implies meaning::lower((#[trigger] out[e]).0) != meaning::lower(one.name@) by {
                            assert(out[e].0 == parts.out@[e].name@);
                        }
                    }
                    // `unread` has every other column show a field of the group.
                    if let Some(from) = self.of_group(keys, one.from) {
                        proof_decl! { let ghost read_from = from.means(); }
                        proof! { lemma_listed_new(q, read, columns@, i as int, out, read_from); }
                        parts.out.push(Listed {
                            name: one.name,
                            from,
                        });
                        proof! { assert(listed_names(parts.out@) =~= out.push((made_name(q, columns@, i as int), read_from))); }
                    }
                } else {
                    proof! {
                        let e = choose|e: int| 0 <= e < parts.out@.len() && meaning::lower((#[trigger] parts.out@[e]).name@) == meaning::lower(one.name@);
                        assert(out[e].0 == parts.out@[e].name@);
                        if all_keys(q, read, columns@) {
                            lemma_listed_same(q, read, columns@, i as int, out);
                        }
                    }
                }
            }
            i += 1;
        }
        parts
    }

    /// The rows of a statement that groups them, or shows each different one once, and
    /// the columns that `ORDER-BY` sorts them by. `shown` has the names of the
    /// extractions.
    #[verus_spec(r =>
        ensures
            r.1@.len() == results::order_fields(*of).len(),
            forall|how: How, by: Seq<Named>, may: May, k: Known|
                #![trigger given(plan.formal(), how, by, may), knows(*self.shown, k)]
                given(plan.formal(), how, by, may) && knows(*self.shown, k) && lowers(*self, how)
                    && results::listed_columns(*of) == Some(columns@)
                    && (results::groups(*of) || (of.select matches Some(select) && select.distinct))
                    && !results::clash(asked_names(k), columns@) && !results::has_own_name(asked_names(k), columns@)
                    && (results::groups(*of) ==> results::groups_plainly(asked_names(k), *of, columns@))
                    && (!results::groups(*of) ==> !results::shows_all(columns@) && !results::takes_nameless(columns@))
                    ==> given(r.0.formal(), how, sorts(r.1@), then(may, |s: Setting, before: Seq<Row>, out: Seq<Row>|
                        results::is_selected(s, k, *of, columns@, Seq::empty(), before, out))),
    )]
    #[expect(clippy::too_many_lines, reason = "most of them are its proof")]
    pub fn grouped(
        &self,
        plan: Plan,
        of: &Statement,
        columns: &[Selected],
        at: ByteSpan,
    ) -> (Plan, Vec<Column>) {
        proof_decl! {
            let ghost input = plan.formal();
            let ghost q = asked_shown(*self.shown);
            let ghost order_by = results::order_fields(*of);
        }
        let keys = self.keys(of, columns);
        let parts = self.parts(columns, &keys, at);
        proof! {
            assert(knows(*self.shown, known_by(*self.shown, None, None)));
            lemma_listed_apart(parts.out@);
        }
        let mut made = self.made(&parts.out, false);
        proof_decl! {
            let ghost key_columns = sorts(keys@);
            let ghost named = listed_names(parts.out@);
            let ghost counted = parts.counted@.map_values(|name: String| name@);
            let ghost aggs = parts.aggs@.map_values(|one: Aggregate| one.formal());
            let ghost (base, keep0) = (made.set@, made.keep@);
            let ghost wants = choose|wants: Seq<spec_fn(Asked) -> Value>| #[trigger]
                projected(*self, parts.out@, none_beside(parts.out@.len()),
                    parts.out@.len() as int, base, wants, keep0);
        }
        proof! {
            assert(are_aggregates(q, key_columns, columns@, counted, aggs)) by {
                assert forall|n: int| #![trigger counted[n]] 0 <= n < counted.len() implies {
                    let place = agg_places(columns@, columns@.len() as int)[n];
                    &&& counted[n] == counted_name(q, key_columns, columns@, place)
                    &&& is_made_agg(q, columns@[place], counted[n], aggs[n])
                } by {
                    assert(counted[n] == parts.counted@[n]@);
                    assert(aggs[n] == parts.aggs@[n].formal());
                }
            }
            assert(made.set@.take(base.len() as int) =~= base);
        }
        let mut by: Vec<Column> = Vec::new();
        if let Some((order, _)) = &of.order {
            let mut n = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    n <= order@.len(),
                    order@ == order_by,
                    by@.len() == n,
                    q == asked_shown(*self.shown),
                    key_columns == sorts(keys@),
                    named == listed_names(parts.out@),
                    counted == parts.counted@.map_values(|name: String| name@),
                    made.keep@ == keep0,
                    is_extended(*self, base, made.set@, n as int),
                    forall|j: int| 0 <= j < n ==> is_sorter(*self, q, key_columns, named, counted,
                        order_by[j].0@, j as nat, (#[trigger] by@[j]).means(), made.set@),
                decreases order@.len() - n,
            ))]
            while n < order.len() {
                let name = &order[n].0;
                proof_decl! { let ghost (set_before, by_before) = (made.set@, by@); }
                if let Some(i) = counted_in_query(&parts.counted, name) {
                    by.push(Column::new(parts.counted[i].clone(), Holds::Number));
                    proof! {
                        assert(counted[i as int] == parts.counted@[i as int]@);
                        assert(is_sorter(*self, q, key_columns, named, counted, order_by[n as int].0@,
                            n as nat, by@[n as int].means(), made.set@));
                    }
                } else if let Some(i) = called(&parts.out, name) {
                    by.push(Column::new(parts.out[i].name.clone(), Holds::Unknown));
                    proof! {
                        assert(named[i as int].0 == parts.out@[i as int].name@);
                        assert forall|c: int| 0 <= c < counted.len() && !meaning::starts(name@, "$"@) implies
                            meaning::lower(#[trigger] counted[c]) != meaning::lower(name@) by {
                            assert(counted[c] == parts.counted@[c]@);
                        }
                        assert(is_sorter(*self, q, key_columns, named, counted, order_by[n as int].0@,
                            n as nat, by@[n as int].means(), made.set@));
                    }
                } else {
                    let shown = self.shown.column(name);
                    proof! { assert(shown.means() == field_of(q, name@)); }
                    let from = match self.of_group(&keys, shown) {
                        Some(from) => from,
                        None => Column::unsaid(name),
                    };
                    proof_decl! { let ghost read = from.means(); }
                    proof! {
                        assert(is_sorted_from(q, key_columns, name@, read));
                    }
                    let carried = self.carried(&parts.out, from, n, &mut made.set);
                    by.push(carried);
                    proof! {
                        lemma_carried(*self, parts.out@, read, n as nat, by@[n as int].means(), set_before, made.set@, base);
                        assert forall|c: int| 0 <= c < counted.len() && !meaning::starts(name@, "$"@) implies
                            meaning::lower(#[trigger] counted[c]) != meaning::lower(name@) by {
                            assert(counted[c] == parts.counted@[c]@);
                        }
                        assert forall|k: int| 0 <= k < named.len() implies
                            meaning::lower((#[trigger] named[k]).0) != meaning::lower(name@) by {
                            assert(named[k].0 == parts.out@[k].name@);
                        }
                        assert(is_sorter(*self, q, key_columns, named, counted, order_by[n as int].0@,
                            n as nat, by@[n as int].means(), made.set@));
                    }
                }
                proof! {
                    assert(set_before.is_prefix_of(made.set@));
                    lemma_extended_more(*self, base, made.set@, n as int);
                    assert forall|j: int| 0 <= j < n + 1 implies is_sorter(*self, q, key_columns, named,
                        counted, order_by[j].0@, j as nat, (#[trigger] by@[j]).means(), made.set@) by {
                        if j < n {
                            assert(by@[j] == by_before[j]);
                            lemma_sorter_grows(*self, q, key_columns, named, counted, order_by[j].0@,
                                j as nat, by@[j].means(), set_before, made.set@);
                        }
                    }
                }
                n += 1;
            }
        }
        proof_decl! { let ghost set = made.set@; }
        proof! {
            assert(is_extended(*self, base, set, by@.len() as int));
            assert forall|j: int| 0 <= j < by@.len() implies is_sorter(*self, q, key_columns, named,
                counted, order_by[j].0@, j as nat, (#[trigger] sorts(by@)[j]), set) by {
                assert(sorts(by@)[j] == by@[j].means());
            }
        }
        let group_at = match &of.group {
            Some((_, at)) => *at,
            None => at,
        };
        let plan = self.group(plan, &keys, parts.aggs, of.group.is_none(), group_at);
        proof_decl! {
            let ghost grouped_node = plan.formal();
            let ghost mut keep_all = keep0 + parts.counted@;
            let ghost mut node = formal::Json::Null;
        }
        // Without a `GROUP-BY` the group has the place of the `SELECT`, and may have its
        // columns as they are.
        let plan = if of.group.is_none() && made.set.is_empty() {
            plan
        } else {
            let mut keep = made.keep;
            let mut i = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    i <= parts.counted@.len(),
                    keep@.len() == keep0.len() + i,
                    forall|j: int| 0 <= j < keep0.len() ==> (#[trigger] keep@[j])@ == keep0[j]@,
                    forall|n: int| 0 <= n < i ==> (#[trigger] keep@[keep0.len() + n])@ == parts.counted@[n]@,
                decreases parts.counted@.len() - i,
            ))]
            while i < parts.counted.len() {
                keep.push(parts.counted[i].clone());
                i += 1;
            }
            proof! { keep_all = keep@; }
            let projected = plan.project(made.set, keep);
            proof! { node = projected.formal(); }
            projected.at(self.s.place(at), self.s.via())
        };
        proof_decl! { let ghost made_plan = plan.formal(); }
        let mut i = 0;
        let mut own: Vec<Listed> = Vec::new();
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= parts.counted@.len(),
            decreases parts.counted@.len() - i,
        ))]
        while i < parts.counted.len() {
            if starts(&parts.counted[i], "$") {
                own.push(Listed {
                    name: parts.counted[i].clone(),
                    from: Column::new(parts.counted[i].clone(), Holds::Number),
                });
            }
            i += 1;
        }
        let result = self.nameless(plan, &own, at);
        proof! {
            let made_of = Made {
                keys: key_columns,
                counted,
                aggs,
                out: parts.out@,
                base,
                wants,
                keep0: keep0,
                set,
                keep: keep_all,
                grouped: grouped_node,
                plan: made_plan,
                by: sorts(by@),
            };
            assert forall|how: How, by_in: Seq<Named>, may: May, k: Known|
                #![trigger given(input, how, by_in, may), knows(*self.shown, k)]
                given(input, how, by_in, may) && knows(*self.shown, k) && lowers(*self, how)
                    && results::listed_columns(*of) == Some(columns@)
                    && (results::groups(*of) || (of.select matches Some(select) && select.distinct))
                    && !results::clash(asked_names(k), columns@) && !results::has_own_name(asked_names(k), columns@)
                    && (results::groups(*of) ==> results::groups_plainly(asked_names(k), *of, columns@))
                    && (!results::groups(*of) ==> !results::shows_all(columns@) && !results::takes_nameless(columns@))
                    implies given(result.formal(), how, sorts(by@), then(may, |s: Setting, before: Seq<Row>, out: Seq<Row>|
                        results::is_selected(s, k, *of, columns@, Seq::empty(), before, out))) by {
                assert(asked_names(k) == q);
                assert(made_of.counted.len() == parts.counted@.len());
                assert(is_made(*self, q, *of, columns@, input, made_of)) by {
                    assert forall|n: int| 0 <= n < made_of.counted.len() implies
                        (#[trigger] made_of.keep[made_of.keep0.len() + n])@ == made_of.counted[n] by {
                        assert(made_of.counted[n] == parts.counted@[n]@);
                    }
                    assert forall|j: int| 0 <= j < made_of.keep0.len() implies
                        (#[trigger] made_of.keep[j])@ == made_of.keep0[j]@ by {}
                    if !(of.group is None && set.len() == 0) {
                        assert(is_map_over(made_of, node));
                    }
                }
                assert(results::groups(*of) || reads_fields(columns@));
                lemma_grouped(*self, how, by_in, may, k, *of, columns@, input, made_of);
                let step = |s: Setting, before: Seq<Row>, out: Seq<Row>| selects(s, k, *of, columns@, made_of.by, before, out);
                let asked = |s: Setting, before: Seq<Row>, out: Seq<Row>|
                    results::is_selected(s, k, *of, columns@, Seq::empty(), before, out);
                let wider = then(may, asked);
                let got = then(then(may, step), renaming(sorts(by@)));
                assert(given(result.formal(), how, sorts(by@), got));
                assert forall|s: Setting, rows: Seq<Row>| #[trigger] got(s, rows) implies wider(s, rows) by {
                    let mid = choose|mid: Seq<Row>| #[trigger] then(may, step)(s, mid) && renaming(sorts(by@))(s, mid, rows);
                    let before = choose|before: Seq<Row>| #[trigger] may(s, before) && step(s, before, mid);
                    assert(renamed(s.env, made_of.by, mid, rows));
                    assert(may(s, before) && asked(s, before, rows));
                }
                lemma_given_wider(result.formal(), how, sorts(by@), got, wider);
            }
        }
        (result, by)
    }

    /// A `group` by some columns, `once` where it is of a `DISTINCT`. Of a key whose
    /// case may put texts together the group shows the value of one of its rows: it is
    /// grouped by under a name of the module's own, and a function picks the value under
    /// the key's name.
    #[verus_spec(r =>
        ensures
            forall|p: means::Plan| #[trigger] says_plan(r.formal(), p)
                ==> is_group_of(p, plan.formal(), once, sorts(keys@), aggs@.map_values(|one: Aggregate| one.formal())),
    )]
    #[expect(clippy::too_many_lines, reason = "most of them are its proof")]
    fn group(
        &self,
        plan: Plan,
        keys: &[Column],
        aggs: Vec<Aggregate>,
        once: bool,
        at: ByteSpan,
    ) -> Plan {
        let listed = holds_list(keys);
        let long = has_group_name(keys);
        let mut by: Vec<(String, Term)> = Vec::new();
        let mut all = aggs;
        let mut i = 0;
        proof_decl! { let ghost (counted, read) = (all@, sorts(keys@)); }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= keys@.len(),
                read == sorts(keys@),
                listed == results::has_list(read),
                long == has_such_name(read),
                by@.len() == i,
                all@.len() == counted.len() + any_places(read, i as int).len(),
                forall|n: int| 0 <= n < counted.len() ==> #[trigger] all@[n] == counted[n],
                forall|m: int| 0 <= m < any_places(read, i as int).len() ==> is_any_made(
                    read[#[trigger] any_places(read, i as int)[m]],
                    all@[counted.len() + m].formal(),
                ),
                forall|j: int| 0 <= j < i ==> (#[trigger] by@[j]).0@ == grouped_as(read, j),
                forall|w: World, s: Scope, j: int| admits(w.module, w.env) && 0 <= j < i
                    ==> #[trigger] worth(w, by@[j].1, s, key_term(w.env, keys@[j].means(), s.row)),
            decreases keys@.len() - i,
        ))]
        while i < keys.len() {
            let key = &keys[i];
            proof_decl! { let ghost (before, places) = (all@, any_places(read, i as int)); }
            proof! { assert(read[i as int] == key.means()); }
            let name = if !listed && matches!(key.holds, Holds::Text | Holds::Unknown) {
                let value = key.term();
                proof_decl! { let ghost of = value; }
                let any = Agg::Any(value);
                proof_decl! { let ghost asked = any; }
                let member = Aggregate::new(&key.name, any);
                proof_decl! { let ghost bare = member.formal(); }
                let member = member.at(self.s.place(at), self.s.via());
                proof! {
                    assert(dressed(member.formal(), aggregate_json(key.name@, asked)));
                    assert(is_any_made(read[i as int], member.formal()));
                }
                all.push(member);
                proof! {
                    assert(any_places(read, i + 1) == places.push(i as int));
                    assert forall|m: int| 0 <= m < any_places(read, i + 1).len() implies is_any_made(
                        read[#[trigger] any_places(read, i + 1)[m]],
                        all@[counted.len() + m].formal(),
                    ) by {
                        if m < places.len() {
                            assert(any_places(read, i + 1)[m] == places[m]);
                            assert(all@[counted.len() + m] == before[counted.len() + m]);
                        }
                    }
                }
                grouped_name(keys, i, long)
            } else {
                proof! { assert(any_places(read, i + 1) == places); }
                key.name.clone()
            };
            by.push((name, grouping(key)));
            i += 1;
        }
        let empty_why = unknown("empty_aggregate");
        let empty = Choice::open(&empty_why, OnEmpty::Row, OnEmpty::None);
        proof_decl! {
            let ghost (input, made, names, on_empty) = (plan.formal(), all@, by@, empty.formal());
            let ghost mut missing_why: Option<Unknown> = None;
            let ghost mut list_why: Option<Unknown> = None;
            let ghost mut options = (formal::Json::Null, formal::Json::Null);
        }
        let grouped_by = if by.is_empty() {
            Keys::None
        } else {
            let missing = if once {
                let why = unknown("distinct_missing");
                proof! { missing_why = Some(why); }
                Choice::open(&why, MissingKey::Same, MissingKey::Drop)
            } else {
                Choice::of(MissingKey::Same)
            };
            let list = if listed {
                let why = unknown("group_lists");
                proof! { list_why = Some(why); }
                Choice::open(&why, ListKey::Each, ListKey::Whole)
            } else {
                Choice::of(ListKey::Whole)
            };
            proof! { options = (missing.formal(), list.formal()); }
            Keys::By(by, missing, Some(list))
        };
        proof_decl! { let ghost asked = grouped_by; }
        let node = plan.group(grouped_by, all, empty);
        proof_decl! { let ghost written = node.formal(); }
        proof! {
            assert(asked.of() =~= names);
            assert(asked.options() =~= if names.len() == 0 {
                Seq::<(Seq<char>, formal::Json)>::empty()
            } else {
                seq![("missing_key"@, options.0), ("list_key"@, options.1)]
            });
            assert((asked is None) == (names.len() == 0));
        }
        let r = node.at(self.s.place(at), self.s.via());
        proof! {
            assert forall|p: means::Plan| #[trigger] says_plan(r.formal(), p) implies
                is_group_of(p, input, once, read, counted.map_values(|one: Aggregate| one.formal())) by {
                lemma_dressed_plan(r.formal(), written, p);
                lemma_group_made(written, input, once, keys@, names, made, counted.len() as int,
                    options, on_empty, empty_why, missing_why, list_why, p);
                assert(made.take(counted.len() as int) =~= counted);
            }
        }
        r
    }
}

/// The same for a name of a query. A name that begins with `$` is the module's own, which
/// no query has: a function that no page names is not found by it.
#[verus_spec(r =>
    ensures
        match r {
            Some(i) => !meaning::starts(name@, "$"@) && i < all@.len()
                && meaning::lower(all@[i as int]@) == meaning::lower(name@),
            None => meaning::starts(name@, "$"@)
                || forall|j: int| 0 <= j < all@.len() ==> meaning::lower((#[trigger] all@[j])@) != meaning::lower(name@),
        },
)]
fn counted_in_query(all: &[String], name: &str) -> Option<usize> {
    if starts(name, "$") {
        None
    } else {
        place_of(all, name)
    }
}

/// The place of a name among some, in any case, where it is there.
#[verus_spec(r =>
    ensures
        match r {
            Some(i) => i < all@.len() && meaning::lower(all@[i as int]@) == meaning::lower(name@),
            None => forall|j: int| 0 <= j < all@.len() ==> meaning::lower((#[trigger] all@[j])@) != meaning::lower(name@),
        },
)]
fn place_of(all: &[String], name: &str) -> Option<usize> {
    let small = lower(name);
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= all@.len(),
            small@ == meaning::lower(name@),
            forall|j: int| 0 <= j < i ==> meaning::lower((#[trigger] all@[j])@) != small@,
        decreases all@.len() - i,
    ))]
    while i < all.len() {
        if is(&all[i], &small) {
            return Some(i);
        }
        i += 1;
    }
    None
}

#[cfg(test)]
mod tests {
    use serde_json::{Value, json};

    use super::super::tests::{having, module};
    use super::*;

    /// The names and terms of what the one `group` of a search groups by.
    fn keys(query: &str) -> Vec<Value> {
        let groups = having(&module(query), "node", "group");
        assert_eq!(groups.len(), 1, "{query}");
        groups[0]["keys"].as_array().unwrap().clone()
    }

    #[test]
    fn a_column_of_a_name_is_found_in_any_case() {
        let all = [
            Column::new("user".to_owned(), Holds::Text),
            Column::new("n".to_owned(), Holds::Number),
        ];
        assert_eq!(place_in(&all, "USER"), Some(0));
        assert_eq!(place_in(&all, "N"), Some(1));
        assert_eq!(place_in(&all, "host"), None);
    }

    /// A name that begins with `$` is the module's own: no `ORDER-BY` finds a function
    /// by it.
    #[test]
    fn an_order_by_finds_no_function_under_a_name_of_the_modules_own() {
        let all = ["n".to_owned(), "$f0".to_owned()];
        assert_eq!(counted_in_query(&all, "N"), Some(0));
        assert_eq!(counted_in_query(&all, "$f0"), None);
    }

    /// The one `group` of a search.
    fn group(query: &str) -> Value {
        let groups = having(&module(query), "node", "group");
        assert_eq!(groups.len(), 1, "{query}");
        groups[0].clone()
    }

    /// Only a text has a case, and only an array field asks what a list is.
    #[test]
    fn a_key_is_open_where_its_values_may_differ_in_case() {
        let number = keys("GROUP-BY bytes_in");
        assert_eq!(number[0][1]["field"], "bytes_in");
        assert!(number[0][1].get("open").is_none());
        for (query, lists) in [
            ("GROUP-BY user", false),
            ("GROUP-BY added_permissions", true),
        ] {
            let key = &keys(query)[0][1];
            assert_eq!(key["id"], "exabeam:group_case", "{query}");
            assert_eq!(key["open"][1]["call"], "lower", "{query}");
            assert_eq!(key["open"][1]["lists"], "each", "{query}");
            let open = having(&module(query), "id", "exabeam:group_lists");
            assert_eq!(open.len(), usize::from(lists), "{query}");
        }
    }

    /// The case of a text may not count: the group then shows the value of one of its
    /// rows, which a function picks under the key's name.
    #[test]
    fn a_text_key_shows_a_value_of_its_rows_under_its_own_name() {
        let grouped = group("GROUP-BY user");
        assert_eq!(grouped["keys"][0][0], "$g0");
        let any = &grouped["aggs"][0];
        assert_eq!(any["name"], "user");
        assert_eq!(any["agg"], "any");
        assert_eq!(any["of"]["field"], "user");
    }

    /// A number has no case, and a list is taken as the module says.
    #[test]
    fn a_key_with_no_case_is_grouped_by_under_its_own_name() {
        for (query, name) in [
            ("GROUP-BY bytes_in", "bytes_in"),
            ("GROUP-BY added_permissions", "added_permissions"),
        ] {
            let grouped = group(query);
            assert_eq!(grouped["keys"][0][0], name, "{query}");
            assert_eq!(grouped["aggs"], json!([]), "{query}");
        }
    }

    /// No page says whether `DISTINCT` shows a row without the value. A `GROUP-BY` has
    /// a row for those.
    #[test]
    fn only_a_distinct_leaves_open_what_a_row_without_a_key_does() {
        let distinct = group("SELECT DISTINCT user");
        assert_eq!(distinct["missing_key"]["id"], "exabeam:distinct_missing");
        let grouped = module("GROUP-BY user");
        assert!(having(&grouped, "id", "exabeam:distinct_missing").is_empty());
        assert!(group("GROUP-BY user")["missing_key"].get("open").is_none());
    }

    #[test]
    fn a_field_written_twice_is_one_key() {
        for query in ["GROUP-BY user, User", "GROUP-BY zed, ZED"] {
            assert_eq!(keys(query).len(), 1, "{query}");
        }
    }

    /// A key that the result does not show is kept under a name of the module's own
    /// to sort by; of a field that is not handed on Exabeam is asked, for
    /// each group.
    #[test]
    fn a_sort_reads_a_key_that_is_not_shown() {
        let by_key = module("SELECT COUNT(*) AS n GROUP-BY user ORDER-BY user LIMIT 1");
        let maps = having(&by_key, "node", "map");
        assert_eq!(maps.len(), 1);
        assert_eq!(maps[0]["set"][0][0], "$s0");
        assert_eq!(maps[0]["keep"], json!(["n"]));
        let gone = module("SELECT COUNT(*) AS n ORDER-BY user LIMIT 1");
        let maps = having(&gone, "node", "map");
        assert_eq!(maps.len(), 1);
        assert_eq!(maps[0]["set"][0][0], "$s0");
        assert_eq!(
            maps[0]["set"][0][1]["args"],
            json!([{"const": "user"}, {"row": true}])
        );
    }
}
