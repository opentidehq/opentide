//! `summarize` whose keys say the names of their columns, with the aggregates that are
//! covered: the walk that is proved (#5243). What the proof is said of is in `kql::grouped`.
//!
//! Verus: pending #5243
use vstd::prelude::*;

use super::asks::{
    Asks, More, Which, after_of, asks_of, completed, gives_type, plainly_made, read_by, suits,
};
#[cfg(verus_keep_ghost)]
use super::less;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Aggregate, Constant, Keys, Predicate, Term};
use crate::kql::Kql;
use crate::kql::convert::shown;
#[cfg(verus_keep_ghost)]
use crate::kql::extended::{item_value, values_in};
#[cfg(verus_keep_ghost)]
use crate::kql::frame::{known, lemma_one_more_term, walks_terms};
#[cfg(verus_keep_ghost)]
use crate::kql::grouped::{
    Made, Summing, Tail, aggregate_name, all_differ, all_names, all_suit, argument_title, asked_of,
    columns_so, ends_one, ends_so, group_members, is_agg, is_asked, is_base, is_whole, key_name,
    keys_so, lemma_ends_with, lemma_ends_without, lemma_groups, lemma_is_agg, lemma_one_more_call,
    lemma_said_asked, lemma_sums, made_ty, made_type, makes_groups, name_with, names_first,
    names_nothing, own_name, reads_from, rest_made, said, suits_made, sum_names, summing,
    tells_groups, tells_sums, walks_calls, walks_sums, which_of,
};
#[cfg(verus_keep_ghost)]
use crate::kql::meaning::tables::grouped::{in_a_name, percent_name, percent_text, result_prefix};
#[cfg(verus_keep_ghost)]
use crate::kql::meaning::tables::rows::number_text;
use crate::kql::scalar::Row;
use crate::kql::tree::{Argument, Call, Expr, Gives, Item, Of, Says, Stage, Stands};
use crate::kql::types::{Columns, Table, Type};
#[cfg(verus_keep_ghost)]
use crate::made::{dressed, each, put_in};
use crate::words::{MissingKey, OnEmpty};
use opentide_core::duration::decimal_of;

/// Whether a call that no name is given has the name of its first argument.
#[verus_spec(r =>
    ensures
        r == names_first(name@),
)]
fn is_named_first(name: &str) -> bool {
    name == "bin"
        || name == "floor"
        || name == "bin_at"
        || name == "startofday"
        || name == "tostring"
        || name == "tolong"
        || name == "toint"
        || name == "toreal"
        || name == "todouble"
        || name == "tobool"
        || name == "todatetime"
        || name == "totimespan"
}

/// The name of an expression that is a name, or such a call of one.
#[verus_spec(r =>
    ensures
        r is Some == own_name(*of) is Some,
        r matches Some(name) ==> own_name(*of) == Some(name@),
)]
fn name_of(of: &Expr) -> Option<&String> {
    match &of.says {
        Says::Name(name) if matches!(name.stands, Stands::Nothing) => Some(&name.text),
        Says::Call(call) => {
            if call.args.is_empty() || !is_named_first(&call.name) {
                return None;
            }
            match &call.args[0] {
                Argument::Of(first) => match &first.says {
                    Says::Name(name) if matches!(name.stands, Stands::Nothing) => Some(&name.text),
                    _ => None,
                },
                _ => None,
            }
        }
        _ => None,
    }
}

/// The column that a key makes and its value, where its item says the name.
#[verus_spec(r =>
    ensures
        r is Some == key_name(*of) is Some,
        r matches Some((name, value)) ==> key_name(*of) == Some(name@) && *value == item_value(*of),
)]
pub(super) fn key_of(of: &Item) -> Option<(&String, &Expr)> {
    match &of.gives {
        Gives::Named(name, Some(value)) => Some((name, value)),
        Gives::Unnamed(value) => {
            let name = name_of(value)?;
            Some((name, value))
        }
        _ => None,
    }
}

/// Whether Kusto names no column by an expression.
#[verus_spec(r =>
    ensures
        r == names_nothing(*of),
)]
fn is_nameless(of: &Expr) -> bool {
    matches!(
        &of.says,
        Says::All(_)
            | Says::Any(_)
            | Says::Not(_)
            | Says::Compare(..)
            | Says::Among(..)
            | Says::Between(..)
            | Says::Chain(..)
            | Says::Minus(_)
            | Says::Plus(_)
            | Says::Literal(_)
            | Says::Dynamic(_)
    )
}

/// What the name of an aggregate has of its first argument.
#[verus_spec(r =>
    ensures
        r is Some == argument_title(*call) is Some,
        r matches Some(name) ==> argument_title(*call) == Some(name@),
)]
pub(super) fn title_of(call: &Call) -> Option<&str> {
    proof! {
        reveal_strlit("");
        assert(""@ =~= Seq::<char>::empty());
    }
    if call.args.is_empty() {
        return Some("");
    }
    match &call.args[0] {
        Argument::Of(of) => match name_of(of) {
            Some(name) => Some(name.as_str()),
            None => {
                if is_nameless(of) {
                    Some("")
                } else {
                    None
                }
            }
        },
        _ => None,
    }
}

/// What an argument that has no name is called by its place.
#[verus_spec(r =>
    ensures
        r@ == "arg_"@ + number_text(at as nat),
)]
fn by_place(at: usize) -> String {
    let mut out = String::new();
    out.push_str("arg_");
    out.push_str(&decimal_of(at as u64));
    proof! {
        assert(out@ =~= "arg_"@ + number_text(at as nat));
    }
    out
}

/// What a percentile's column has of the number that it is of: `50`, `90_5`.
#[verus_spec(r =>
    ensures
        r@ == percent_text(*of, at as int),
)]
pub(in crate::kql) fn percent_title(of: &Expr, at: usize) -> String {
    let says = match &of.says {
        Says::Name(name) => match &name.stands {
            Stands::Let(one) => match &one.of {
                Of::Value(value) => &value.says,
                _ => &of.says,
            },
            _ => &of.says,
        },
        _ => &of.says,
    };
    let Says::Literal(literal) = says else {
        return by_place(at);
    };
    match &literal.value {
        Some((Constant::Int(n), Type::Long)) => match u64::try_from(*n) {
            Ok(n) => decimal_of(n),
            Err(_) => by_place(at),
        },
        Some((Constant::Real(_), _)) => {
            if literal.key.is_empty() {
                return by_place(at);
            }
            let mut out = String::new();
            proof_decl! { let ghost all = literal.key@; }
            proof! { assert(out@ =~= all.take(0).map_values(|c: char| in_a_name(c))); }
            #[cfg_attr(verus_keep_ghost, verus_spec(it =>
                invariant
                    it.seq() == all,
                    out@ == all.take(it.index@ as int).map_values(|c: char| in_a_name(c)),
            ))]
            for c in literal.key.chars() {
                let kept = matches!(c, 'a'..='z' | 'A'..='Z' | '0'..='9');
                out.push(if kept { c } else { '_' });
                proof! {
                    assert(all.take(it.index@ + 1) =~= all.take(it.index@ as int).push(c));
                    assert(out@ =~= all.take(it.index@ + 1).map_values(|c: char| in_a_name(c)));
                }
            }
            proof! { assert(all.take(all.len() as int) =~= all); }
            out
        }
        _ => by_place(at),
    }
}

/// The column of a call of an aggregate that no name is given.
#[verus_spec(r =>
    requires
        which_of(call.name@) is Some,
    ensures
        r@ == name_with(*call, of@),
)]
fn called(call: &Call, of: &str) -> String {
    let name = call.name.as_str();
    proof! {
        reveal(which_of);
        reveal_strlit("count");
        reveal_strlit("countif");
        reveal_strlit("dcount");
        reveal_strlit("dcountif");
        reveal_strlit("count_distinct");
        reveal_strlit("count_distinctif");
        reveal_strlit("make_list");
        reveal_strlit("makelist");
        reveal_strlit("make_list_if");
        reveal_strlit("make_set");
        reveal_strlit("makeset");
        reveal_strlit("make_set_if");
        reveal_strlit("sum");
        reveal_strlit("sumif");
        reveal_strlit("min");
        reveal_strlit("minif");
        reveal_strlit("max");
        reveal_strlit("maxif");
        reveal_strlit("avg");
        reveal_strlit("avgif");
        reveal_strlit("stdev");
        reveal_strlit("stdevif");
        reveal_strlit("stdevp");
        reveal_strlit("variance");
        reveal_strlit("varianceif");
        reveal_strlit("variancep");
        reveal_strlit("variancepif");
        reveal_strlit("anyif");
        reveal_strlit("take_anyif");
        reveal_strlit("percentile");
        reveal_strlit("any");
        reveal_strlit("take_any");
        reveal_strlit("make_list_with_nulls");
        reveal_strlit("make_bag");
        reveal_strlit("make_bag_if");
        reveal_strlit("make_dictionary");
        reveal_strlit("buildschema");
        reveal_strlit("tdigest_merge");
        reveal_strlit("merge_tdigest");
        reveal_strlit("percentiles_array");
        reveal_strlit("set_");
        reveal_strlit("list_");
        reveal_strlit("_");
    }
    if name == "take_anyif" || name == "take_any" {
        let titled = match call.args.first() {
            Some(Argument::Of(first)) => name_of(first).is_some(),
            _ => false,
        };
        return if titled {
            of.to_owned()
        } else {
            let unnamed = if name == "take_any" {
                "any_arg0"
            } else {
                "anyif_arg0"
            };
            unnamed.to_owned()
        };
    }
    let of = &shown(of);
    let mut out = String::new();
    if name == "percentile" && call.args.len() == 2 {
        out.push_str("percentile_");
        out.push_str(of);
        out.push('_');
        let percent = match &call.args[1] {
            Argument::Of(of) => percent_title(of, 1),
            _ => by_place(1),
        };
        out.push_str(&percent);
        proof! {
            reveal_strlit("percentile_");
            assert(out@ =~= "percentile_"@ + of@ + "_"@ + percent_name(*call, 1));
        }
        return out;
    }
    if name == "make_set" || name == "makeset" || name == "make_set_if" {
        out.push_str("set_");
    } else if name == "make_list" || name == "makelist" || name == "make_list_if" {
        out.push_str("list_");
    } else {
        out.push_str(name);
        out.push('_');
    }
    out.push_str(of);
    proof! {
        assert(out@ =~= result_prefix(name@) + of@);
    }
    out
}

/// The column of an aggregate that is covered, with what it asks.
#[verus_spec(r =>
    ensures
        r is Some == aggregate_name(*of) is Some,
        r matches Some((name, asks)) ==> aggregate_name(*of) == Some(name@) && said(item_value(*of)) == Some(asks.said()),
)]
pub(super) fn aggregate_of(of: &Item) -> Option<(String, Asks<'_>)> {
    match &of.gives {
        Gives::Named(name, Some(value)) => {
            let asks = asks_of(value)?;
            Some((name.clone(), asks))
        }
        Gives::Unnamed(value) => {
            let asks = asks_of(value)?;
            let title = title_of(asks.call)?;
            Some((called(asks.call, title), asks))
        }
        _ => None,
    }
}

/// Whether some name is this one.
#[verus_spec(r =>
    ensures
        r == exists|i: int| 0 <= i < names@.len() && (#[trigger] names@[i])@ == name@,
)]
fn has(names: &[String], name: &str) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= names@.len(),
            forall|j: int| 0 <= j < i ==> (#[trigger] names@[j])@ != name@,
        decreases names@.len() - i,
    ))]
    while i < names.len() {
        if names[i].as_str() == name {
            return true;
        }
        i += 1;
    }
    false
}

/// Whether the walk that is proved takes a `summarize` with these items: each has a name for
/// its column, no two the same, and each aggregate is one that is covered.
#[verus_spec(r =>
    ensures
        r == tells_groups(keys@, aggs@),
)]
pub(super) fn are_told(keys: &[Item], aggs: &[Item]) -> bool {
    if keys.is_empty() && aggs.is_empty() {
        return false;
    }
    proof_decl! { let ghost every = all_names(keys@, aggs@); }
    let mut names: Vec<String> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= keys@.len(),
            every == all_names(keys@, aggs@),
            names@.len() == i,
            forall|j: int| 0 <= j < i ==> key_name(#[trigger] keys@[j]) is Some,
            forall|j: int| 0 <= j < i ==> (#[trigger] names@[j])@ == every[j],
            forall|a: int, b: int| 0 <= a < b < i ==> #[trigger] every[a] != #[trigger] every[b],
        decreases keys@.len() - i,
    ))]
    while i < keys.len() {
        let Some((name, _)) = key_of(&keys[i]) else {
            proof! { assert(key_name(keys@[i as int]) is None); }
            return false;
        };
        let name = name.clone();
        proof! { assert(every[i as int] == name@); }
        if has(&names, &name) {
            proof! {
                let j = choose|j: int| 0 <= j < names@.len() && (#[trigger] names@[j])@ == name@;
                assert(every[j] == every[i as int]);
            }
            return false;
        }
        proof! {
            assert forall|a: int, b: int| 0 <= a < b < i + 1 implies #[trigger] every[a] != #[trigger] every[b] by {
                assert(names@[a]@ == every[a]);
            }
        }
        names.push(name);
        i += 1;
    }
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= aggs@.len(),
            every == all_names(keys@, aggs@),
            names@.len() == keys@.len() + n,
            forall|j: int| 0 <= j < n ==> aggregate_name(#[trigger] aggs@[j]) is Some,
            forall|j: int| 0 <= j < names@.len() ==> (#[trigger] names@[j])@ == every[j],
            forall|a: int, b: int| 0 <= a < b < names@.len() ==> #[trigger] every[a] != #[trigger] every[b],
        decreases aggs@.len() - n,
    ))]
    while n < aggs.len() {
        let Some((name, _)) = aggregate_of(&aggs[n]) else {
            proof! { assert(aggregate_name(aggs@[n as int]) is None); }
            return false;
        };
        proof! { assert(every[keys@.len() + n] == name@); }
        if has(&names, &name) {
            proof! {
                let j = choose|j: int| 0 <= j < names@.len() && (#[trigger] names@[j])@ == name@;
                assert(every[j] == every[keys@.len() + n]);
            }
            return false;
        }
        proof! {
            assert forall|a: int, b: int| 0 <= a < b < names@.len() + 1 implies #[trigger] every[a] != #[trigger] every[b] by {
                assert(names@[a]@ == every[a]);
            }
        }
        names.push(name);
        n += 1;
    }
    proof! {
        assert(names@.len() == every.len());
        assert(all_differ(every));
    }
    true
}

/// Of one aggregate as it is walked: the rows it takes, and the value it reads.
pub(super) type Walk = (Option<Predicate>, Option<(Term, Type)>);

verus! {

/// Whether this is what was walked of each aggregate.
pub(super) open spec fn are_walked(walked: Seq<Walk>, calls: Seq<Made>) -> bool {
    &&& walked.len() == calls.len()
    &&& forall|j: int|
        0 <= j < walked.len() ==> calls[j] == (Made {
            meets: (#[trigger] walked[j]).0,
            value: walked[j].1,
        })
}

} // verus!

#[verus_verify]
impl Kql<'_> {
    /// `summarize` with such items: one row for each different key, and without a key one row
    /// in all, also of no rows.
    #[verus_spec(r =>
        requires
            s.is matches crate::kql::tree::Does::Summarize(some, by) && some@ == aggs@ && by@ == keys@,
            tells_groups(keys@, aggs@),
        ensures
            crate::kql::staged::walks_stage(*old(self), table, *final(self), r, *s),
        decreases *s, 5nat,
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(unused_variables, reason = "only the contract reads the stage")
    )]
    pub(super) fn grouped(
        &mut self,
        table: Table,
        keys: &[Item],
        aggs: &[Item],
        s: &Stage,
    ) -> Table {
        proof_decl! {
            let ghost was = table;
            let ghost sg = summing(*s);
        }
        let mut asked: Vec<(String, Asks<'_>)> = Vec::new();
        let mut n = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n <= aggs@.len(),
                less::are_items_of(aggs@, *s),
                tells_groups(keys@, aggs@),
                asked@.len() == n,
                forall|j: int| 0 <= j < n ==> less::asks_within((#[trigger] asked@[j]).1.said(), *s),
                forall|j: int| 0 <= j < n ==> aggregate_name(aggs@[j]) == Some((#[trigger] asked@[j]).0@) && said(item_value(aggs@[j])) == Some(asked@[j].1.said()),
            decreases aggs@.len() - n,
        ))]
        while n < aggs.len() {
            proof! { assert(aggregate_name(aggs@[n as int]) is Some); }
            if let Some(one) = aggregate_of(&aggs[n]) {
                proof! { less::lemma_asks_within(*s, aggs@, n as int); }
                asked.push(one);
            }
            n += 1;
        }
        proof! {
            assert(sg.keys == keys@ && sg.asks.len() == aggs@.len());
            assert(sum_names(sg) =~= all_names(keys@, aggs@));
            assert forall|j: int| 0 <= j < sg.asks.len() implies is_asked((#[trigger] sg.asks[j]).said) by {
                assert(aggregate_name(aggs@[j]) == Some(asked@[j].0@));
                lemma_said_asked(item_value(aggs@[j]));
            }
            assert forall|j: int| 0 <= j < asked@.len() implies (#[trigger] asked@[j]).0@ == sg.asks[j].name && asked@[j].1.said() == sg.asks[j].said by {
                assert(aggregate_name(aggs@[j]) == Some(asked@[j].0@));
            }
        }
        proof_with! { Ghost(sg), Ghost(*s) }
        let r = self.gathered(table, keys, asked);
        proof! { lemma_groups(*old(self), was, *self, r, *s); }
        r
    }

    /// The keys of a group, walked: each column with its term, and the columns by their types.
    #[verus_spec(r =>
        with Ghost(s): Ghost<Stage> -> keyed: Ghost<Seq<(Term, Type)>>
        requires
            less::are_items_of(keys@, s),
            forall|i: int| 0 <= i < keys@.len() ==> key_name(#[trigger] keys@[i]) is Some,
        ensures
            r.0@.len() == keys@.len(),
            r.1@.len() == keys@.len(),
            keyed@.len() == keys@.len(),
            forall|j: int| 0 <= j < keys@.len() ==> Some((#[trigger] r.0@[j]).0@) == key_name(keys@[j]) && r.0@[j].1 == keyed@[j].0,
            forall|j: int| 0 <= j < keys@.len() ==> Some((#[trigger] r.1@[j]).0@) == key_name(keys@[j]) && r.1@[j].1 == keyed@[j].1,
            walks_terms(*old(self), *old(row), *final(self), *final(row), values_in(keys@), keyed@),
        decreases s, 3nat,
    )]
    pub(super) fn keys_walked(
        &mut self,
        row: &mut Row<'_>,
        keys: &[Item],
    ) -> (Vec<(String, Term)>, Columns) {
        proof_decl! {
            let ghost row0 = *row;
            let ghost mut made: Seq<(Term, Type)> = Seq::empty();
        }
        let mut by: Vec<(String, Term)> = Vec::new();
        let mut columns: Columns = Vec::new();
        let mut i = 0;
        proof! {
            assert(walks_terms(*self, row0, *self, *row, values_in(keys@).take(0), made));
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                less::are_items_of(keys@, s),
                i <= keys@.len(),
                forall|j: int| 0 <= j < keys@.len() ==> key_name(#[trigger] keys@[j]) is Some,
                by@.len() == i,
                made.len() == i,
                columns@.len() == i,
                forall|j: int| 0 <= j < i ==> Some((#[trigger] by@[j]).0@) == key_name(keys@[j]) && by@[j].1 == made[j].0,
                forall|j: int| 0 <= j < i ==> Some((#[trigger] columns@[j]).0@) == key_name(keys@[j]) && columns@[j].1 == made[j].1,
                walks_terms(*old(self), row0, *self, *row, values_in(keys@).take(i as int), made),
            decreases keys@.len() - i,
        ))]
        while i < keys.len() {
            proof! { assert(key_name(keys@[i as int]) is Some); }
            if let Some((name, value)) = key_of(&keys[i]) {
                proof_decl! { let ghost (k1, row1, sofar) = (*self, *row, made); }
                proof! { less::lemma_item_less(s, keys@, i as int); }
                let (term, ty) = self.term(value, row);
                proof! {
                    assert(values_in(keys@)[i as int] == *value);
                    lemma_one_more_term(*old(self), row0, k1, row1, *self, *row, values_in(keys@), i as int, sofar, (term, ty));
                    made = sofar.push((term, ty));
                }
                columns.push((name.clone(), ty));
                by.push((name.clone(), term));
            }
            i += 1;
        }
        proof! { assert(values_in(keys@).take(i as int) =~= values_in(keys@)); }
        proof_with! { |= Ghost(made) }
        (by, columns)
    }

    /// What the aggregates of a group ask, walked: of each the rows it takes and the value it
    /// reads. Their names are read by nothing here.
    #[verus_spec(r =>
        with Ghost(s): Ghost<Stage> -> walked: Ghost<Seq<Made>>
        requires
            forall|j: int| 0 <= j < asks@.len() ==> less::asks_within((#[trigger] asks@[j]).1.said(), s),
        ensures
            are_walked(r@, walked@),
            walked@.len() == asks@.len(),
            walks_calls(*old(self), *old(row), *final(self), *final(row), asks@.map_values(|a: (String, Asks<'_>)| a.1.said()), walked@),
        decreases s, 3nat,
    )]
    #[expect(
        clippy::manual_map,
        reason = "a proof reads no closure that changes what it takes"
    )]
    pub(super) fn calls_walked(
        &mut self,
        row: &mut Row<'_>,
        asks: &[(String, Asks<'_>)],
    ) -> Vec<Walk> {
        proof_decl! {
            let ghost rowb = *row;
            let ghost mut calls: Seq<Made> = Seq::empty();
            let ghost said_of_all = asks@.map_values(|a: (String, Asks<'_>)| a.1.said());
        }
        proof! {
            assert(walks_calls(*self, rowb, *self, *row, said_of_all.take(0), calls));
        }
        let mut walked: Vec<Walk> = Vec::new();
        let mut n = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                forall|j: int| 0 <= j < asks@.len() ==> less::asks_within((#[trigger] asks@[j]).1.said(), s),
                n <= asks@.len(),
                said_of_all == asks@.map_values(|a: (String, Asks<'_>)| a.1.said()),
                calls.len() == n,
                are_walked(walked@, calls),
                walks_calls(*old(self), rowb, *self, *row, said_of_all.take(n as int), calls),
            decreases asks@.len() - n,
        ))]
        while n < asks.len() {
            let one_asks = &asks[n].1;
            proof! { assert(less::asks_within(asks@[n as int].1.said(), s)); }
            proof_decl! {
                let ghost (k1, row1b, sofar) = (*self, *row, calls);
                let ghost mut one = Made { meets: None, value: None };
            }
            let meets = match one_asks.test {
                Some(test) => Some(self.test(test, row)),
                None => None,
            };
            proof_decl! { let ghost (km, rowm) = (*self, *row); }
            let value = match one_asks.value {
                Some(value) => Some(self.term(value, row)),
                None => None,
            };
            proof! {
                assert(said_of_all[n as int] == one_asks.said());
                one = Made { meets, value };
                lemma_one_more_call(*old(self), rowb, k1, row1b, km, rowm, *self, *row, said_of_all, n as int, sofar, one);
                calls = sofar.push(one);
            }
            walked.push((meets, value));
            n += 1;
        }
        proof! { assert(said_of_all.take(n as int) =~= said_of_all); }
        proof_with! { |= Ghost(calls) }
        walked
    }

    /// The `group` of such keys with these aggregates under their names, and the columns made
    /// after it.
    #[verus_spec(r =>
        with Ghost(sg): Ghost<Summing>, Ghost(made): Ghost<Seq<(Term, Type)>>, Ghost(calls): Ghost<Seq<Made>>
            -> node: Ghost<(Seq<opentide_semantics::json::Json>, Tail)>
        requires
            tells_sums(sg),
            asks@.len() == sg.asks.len(),
            forall|j: int| 0 <= j < asks@.len() ==> (#[trigger] asks@[j]).0@ == sg.asks[j].name && asks@[j].1.said() == sg.asks[j].said,
            by@.len() == sg.keys.len(),
            columns@.len() == sg.keys.len(),
            made.len() == sg.keys.len(),
            forall|j: int| 0 <= j < sg.keys.len() ==> Some((#[trigger] by@[j]).0@) == key_name(sg.keys[j]) && by@[j].1 == made[j].0,
            forall|j: int| 0 <= j < sg.keys.len() ==> Some((#[trigger] columns@[j]).0@) == key_name(sg.keys[j]) && columns@[j].1 == made[j].1,
            are_walked(walked@, calls),
            calls.len() == asks@.len(),
            forall|j: int| 0 <= j < asks@.len() ==> is_whole(#[trigger] calls[j], asked_of(sg)[j]),
        ensures
            keys_so(by@, sg.keys, made),
            r.columns@.len() == sg.keys.len() + sg.asks.len(),
            table.order@.len() == 0 && all_suit(calls, asked_of(sg)) ==> makes_groups(table, r, sg, by@, made, calls, node@.0, node@.1),
    )]
    #[expect(
        clippy::too_many_lines,
        reason = "one node: its aggregates and what it leaves"
    )]
    pub(super) fn node_of(
        &self,
        table: Table,
        by: Vec<(String, Term)>,
        mut columns: Columns,
        asks: &[(String, Asks<'_>)],
        walked: Vec<Walk>,
    ) -> Table {
        proof_decl! {
            let ghost was = table;
            let ghost every = sum_names(sg);
            let ghost said_of_all = asked_of(sg);
            let ghost whole = walked@;
            // Of a table with an order, a list has more to say, and nothing is claimed.
            let ghost plain = was.order@.len() == 0;
        }
        proof! {
            assert forall|j: int| 0 <= j < sg.keys.len() implies (#[trigger] columns@[j]).0@ == every[j] && columns@[j].1 == made[j].1 by {
                assert(key_name(sg.keys[j]) is Some);
            }
        }
        let mut walked = walked;
        let mut each_of: Vec<Aggregate> = Vec::new();
        let mut more = More::none();
        proof_decl! { let ghost mut picked: Seq<int> = Seq::empty(); }
        let mut n = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n <= asks@.len(),
                every == sum_names(sg),
                said_of_all == asked_of(sg),
                asks@.len() == sg.asks.len(),
                forall|j: int| 0 <= j < asks@.len() ==> (#[trigger] asks@[j]).0@ == sg.asks[j].name && asks@[j].1.said() == sg.asks[j].said,
                tells_sums(sg),
                made.len() == sg.keys.len(),
                plain == (was.order@.len() == 0),
                table == was,
                calls.len() == asks@.len(),
                are_walked(whole, calls),
                walked@ == whole.skip(n as int),
                forall|j: int| 0 <= j < asks@.len() ==> is_whole(#[trigger] calls[j], said_of_all[j]),
                each_of@.len() == n,
                columns@.len() == sg.keys.len() + n,
                plain && (forall|j: int| 0 <= j < n ==> suits_made(#[trigger] calls[j], said_of_all[j])) ==> ends_so(more.set@, picked, every.skip(sg.keys.len() as int), calls.take(n as int), said_of_all.take(n as int)),
                forall|j: int| 0 <= j < n && plain && suits_made(#[trigger] calls[j], said_of_all[j]) ==> is_agg(each_of@[j].formal(), every[sg.keys.len() + j], said_of_all[j], calls[j]),
                forall|j: int| 0 <= j < sg.keys.len() ==> (#[trigger] columns@[j]).0@ == every[j] && columns@[j].1 == made[j].1,
                forall|j: int| 0 <= j < n ==> (#[trigger] columns@[sg.keys.len() + j]).0@ == every[sg.keys.len() + j],
                forall|j: int| 0 <= j < n && plain && suits_made(#[trigger] calls[j], said_of_all[j]) ==> columns@[sg.keys.len() + j].1 == made_type(calls[j], said_of_all[j]),
            decreases asks@.len() - n,
        ))]
        while n < asks.len() {
            {
                let (name, one_asks) = (&asks[n].0, &asks[n].1);
                proof_decl! {
                    let ghost one = calls[n as int];
                    let ghost sofar = calls.take(n as int);
                }
                proof! {
                    assert(sg.asks[n as int].name == name@);
                    assert(every[sg.keys.len() + n] == name@);
                    assert(said_of_all[n as int] == one_asks.said());
                    assert(is_asked(sg.asks[n as int].said));
                    assert(is_whole(calls[n as int], said_of_all[n as int]));
                    assert(walked@[0] == whole[n as int]);
                }
                let (meets, value) = walked.remove(0);
                proof! {
                    assert(one == (Made { meets, value }));
                    assert(walked@ =~= whole.skip(n + 1));
                    assert(calls.take(n + 1) =~= sofar.push(one));
                }
                let ty = match &value {
                    Some((_, ty)) => *ty,
                    None => Type::Unknown,
                };
                proof_decl! {
                    let ghost mut from: Option<Term> = None;
                    let ghost (set0, picked0) = (more.set@, picked);
                }
                let gathers = matches!(one_asks.which, Which::List | Which::Set);
                let (agg, ty) = if suits(one_asks.which, ty) && (table.order.is_empty() || !gathers)
                {
                    let of = read_by(one_asks.which, value);
                    proof_decl! { let ghost read = of; }
                    let agg = plainly_made(
                        one_asks.which,
                        name,
                        ty,
                        of,
                        (one_asks.most, one_asks.stated),
                        one_asks.percent,
                    );
                    proof! { from = read; }
                    if gathers {
                        // Its elements are read as one value each.
                        if ty.is_loose() {
                            more.top.push(name.clone());
                        }
                        more.lists.push(name.clone());
                    }
                    let place = (self.s.place(one_asks.call.at), self.s.via());
                    if let Some(term) = after_of(one_asks.which, ty, name, place) {
                        more.set.push((name.clone(), term));
                    }
                    (agg, gives_type(one_asks.which, ty))
                } else {
                    more.shaped(
                        (
                            self.s.followed(),
                            self.s.place(one_asks.call.at),
                            self.s.via(),
                        ),
                        one_asks,
                        name,
                        value,
                        &table.order,
                    )
                };
                proof_decl! { let ghost base = agg.formal(); }
                let agg = match meets {
                    Some(meets) => agg.only(meets),
                    None => agg,
                };
                proof_decl! { let ghost dressed_of = agg.formal(); }
                let agg = agg.at(self.s.place(one_asks.call.at), self.s.via());
                proof! {
                    let e = said_of_all[n as int];
                    assert(e == one_asks.said());
                    assert(calls[n as int] == one);
                    if plain && suits_made(one, said_of_all[n as int]) {
                        assert(reads_from(one_asks.which, one, from));
                        assert(is_base(base, name@, one_asks.which, made_ty(one), from, e.most));
                        assert(dressed(agg.formal(), dressed_of));
                        if let Some(p) = one.meets {
                            assert(put_in(base, "where"@, p.formal(), dressed_of));
                        } else {
                            assert(base == dressed_of);
                        }
                        lemma_is_agg(base, dressed_of, agg.formal(), name@, e, one, from);
                    }
                    if forall|j: int| 0 <= j < n + 1 ==> suits_made(#[trigger] calls[j], said_of_all[j]) {
                        assert forall|j: int| 0 <= j < n implies suits_made(#[trigger] calls[j], said_of_all[j]) by {}
                        assert(suits_made(calls[n as int], said_of_all[n as int]));
                        if plain {
                            let others = every.skip(sg.keys.len() as int);
                            assert(others[n as int] == name@);
                            if rest_made(one, said_of_all[n as int]) is Some {
                                let last = more.set@.last();
                                assert(more.set@ == set0.push(last));
                                assert(ends_one(last, name@, one, said_of_all[n as int]));
                                picked = picked0.push(n as int);
                                lemma_ends_with(set0, picked0, others, sofar, said_of_all, n as int, one, last);
                            } else {
                                assert(more.set@ == set0);
                                lemma_ends_without(set0, picked0, others, sofar, said_of_all, n as int, one);
                            }
                        }
                    }
                }
                each_of.push(agg);
                columns.push((name.clone(), ty));
            }
            n += 1;
        }
        proof_decl! {
            let ghost (given, typed) = (by@, columns@);
            let ghost told = each_of@.map_values(|a: Aggregate| a.formal());
        }
        let More { set, lists, top } = more;
        let plan = table
            .plan
            .group(Keys::by(by, MissingKey::Same), each_of, OnEmpty::Row);
        proof_decl! { let ghost tail = Tail { set: set@, from: picked, group: plan.formal() }; }
        let plan = completed(plan, set);
        let mut r = Table::new(plan, columns, false);
        proof_decl! { let ghost bare = r; }
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                r.plan == bare.plan,
                r.columns == bare.columns,
                r.open == bare.open,
                r.order == bare.order,
                r.split == bare.split,
                r.copies.keeps_none(),
            decreases lists@.len() - i,
        ))]
        while i < lists.len() {
            r.copies.says_listed(&lists[i], &top);
            i += 1;
        }
        proof! {
            assert(said_of_all.take(n as int) =~= said_of_all);
            assert(calls.take(n as int) =~= calls);
            assert forall|i: int| 0 <= i < sg.keys.len() implies Some((#[trigger] given[i]).0@) == key_name(sg.keys[i]) by {
                assert(Some(given[i].0@) == key_name(sg.keys[i]));
            }
            if plain && all_suit(calls, said_of_all) {
                let j = was.plan.formal();
                let none = Seq::<(Seq<char>, opentide_semantics::json::Json)>::empty();
                let head = seq![("input"@, j), ("keys"@, crate::made::each_pair(given))];
                let missing = ("missing_key"@, MissingKey::Same.formal());
                let last = ("aggs"@, opentide_semantics::json::Json::List(told));
                let on = ("on_empty"@, OnEmpty::Row.formal());
                assert(each(each_of@)->List_0 =~= told);
                if sg.keys.len() > 0 {
                    assert(head + seq![missing] + seq![last] + none =~= group_members(j, given, told));
                } else {
                    assert(crate::made::each_pair(given)->List_0 =~= Seq::empty());
                    assert(head + none + seq![last] + seq![on] =~= group_members(j, given, told));
                }
                let rest = every.skip(made.len() as int);
                assert forall|k: int| 0 <= k < told.len() implies is_agg(#[trigger] told[k], rest[k], said_of_all[k], calls[k]) by {
                    assert(suits_made(calls[k], said_of_all[k]));
                    assert(rest[k] == every[sg.keys.len() + k]);
                }
                assert(columns_so(typed, sg, made, calls)) by {
                    assert forall|i: int| 0 <= i < every.len() implies (#[trigger] known(typed)[i]) == (every[i], if i < sg.keys.len() { made[i].1 } else { made_type(calls[i - sg.keys.len()], said_of_all[i - sg.keys.len()]) }) by {
                        if i >= sg.keys.len() {
                            let k = i - sg.keys.len();
                            assert(suits_made(calls[k], said_of_all[k]));
                            assert(typed[sg.keys.len() + k].0@ == every[sg.keys.len() + k]);
                        }
                    }
                    assert(known(typed) =~= Seq::new(
                        every.len(),
                        |i: int| (every[i], if i < sg.keys.len() { made[i].1 } else { made_type(calls[i - sg.keys.len()], said_of_all[i - sg.keys.len()]) }),
                    ));
                }
                assert(said_of_all.take(n as int) =~= said_of_all);
                assert(makes_groups(was, r, sg, given, made, calls, told, tail));
            }
        }
        proof_with! { |= Ghost((told, tail)) }
        r
    }

    /// One row for each different key of such keys, with what is asked of its rows.
    #[verus_spec(r =>
        with Ghost(sg): Ghost<Summing>, Ghost(s): Ghost<Stage>
        requires
            less::are_items_of(keys@, s),
            forall|j: int| 0 <= j < asks@.len() ==> less::asks_within((#[trigger] asks@[j]).1.said(), s),
            sg.keys == keys@,
            tells_sums(sg),
            asks@.len() == sg.asks.len(),
            forall|j: int| 0 <= j < asks@.len() ==> (#[trigger] asks@[j]).0@ == sg.asks[j].name && asks@[j].1.said() == sg.asks[j].said,
        ensures
            walks_sums(*old(self), table, *final(self), r, sg),
        decreases s, 4nat,
    )]
    pub(super) fn gathered(
        &mut self,
        table: Table,
        keys: &[Item],
        asks: Vec<(String, Asks<'_>)>,
    ) -> Table {
        proof_decl! {
            let ghost was = table;
            let ghost said_of_all = asks@.map_values(|a: (String, Asks<'_>)| a.1.said());
        }
        proof! {
            assert(said_of_all =~= asked_of(sg));
            assert forall|i: int| 0 <= i < keys@.len() implies key_name(#[trigger] keys@[i]) is Some by {
                assert(key_name(sg.keys[i]) is Some);
            }
        }
        let mut row = Row::of(&table);
        proof_decl! { let ghost row0 = row; }
        proof_decl! { let ghost made: Seq<(Term, Type)>; }
        proof_with! { Ghost(s) => Ghost(made) }
        let (by, columns) = self.keys_walked(&mut row, keys);
        proof_decl! {
            let ghost row1 = row;
            let ghost mid = *self;
        }
        // What an aggregate asks is walked apart from the keys.
        let mut row = Row::of(&table);
        proof_decl! { let ghost rowb = row; }
        proof_decl! { let ghost calls: Seq<Made>; }
        proof_with! { Ghost(s) => Ghost(calls) }
        let walked = self.calls_walked(&mut row, &asks);
        proof_decl! {
            let ghost given = by@;
            let ghost node: (Seq<opentide_semantics::json::Json>, Tail);
        }
        proof_with! { Ghost(sg), Ghost(made), Ghost(calls) => Ghost(node) }
        let r = self.node_of(table, by, columns, &asks, walked);
        proof! {
            lemma_sums(*old(self), was, row0, mid, row1, rowb, *self, row, sg, given, made, calls, node.0, node.1, r);
        }
        r
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Each such call has, in Kusto, the name of what it is given first.
    #[test]
    fn a_call_is_named_by_its_first_argument() {
        for name in [
            "bin",
            "floor",
            "bin_at",
            "startofday",
            "tostring",
            "tolong",
            "toint",
        ] {
            assert!(is_named_first(name), "{name}");
        }
        for name in ["toreal", "todouble", "tobool", "todatetime", "totimespan"] {
            assert!(is_named_first(name), "{name}");
        }
        for name in ["tolower", "strlen", "count", "", "Bin"] {
            assert!(!is_named_first(name), "{name}");
        }
    }
}
