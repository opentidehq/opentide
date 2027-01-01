//! `summarize` whose items say the names of their columns, with the aggregates that are
//! covered: the walk that is proved (#5243). What the proof is said of is in `kql::grouped`.
//!
//! Verus: pending #5243

use vstd::prelude::*;

use super::asks::{
    Asks, More, Which, asks_of, completed, gives_type, last_hidden, plainly_made, suits,
};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Aggregate, Keys, Term};
use crate::kql::Kql;
#[cfg(verus_keep_ghost)]
use crate::kql::extended::{item_value, values_in};
#[cfg(verus_keep_ghost)]
use crate::kql::frame::{known, lemma_one_more_term, walks_terms};
#[cfg(verus_keep_ghost)]
use crate::kql::grouped::{
    Made, aggregate_name, all_differ, all_names, all_suit, columns_so, counts, group_members,
    is_agg, is_base, key_name, lemma_groups, lemma_is_agg, lemma_one_more_call, made_type,
    makes_groups, names_first, own_name, said, suits_made, tells_groups, walks_calls, which_of,
};
use crate::kql::scalar::Row;
use crate::kql::tree::{Argument, Expr, Gives, Item, Of, Says, Stage, Stands};
use crate::kql::types::{Columns, Table, Type};
#[cfg(verus_keep_ghost)]
use crate::made::{dressed, each, put_in};
use crate::words::{MissingKey, OnEmpty};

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
        Says::Name(name) => Some(&name.text),
        Says::Call(call) => {
            if call.args.is_empty() || !is_named_first(&call.name) {
                return None;
            }
            match &call.args[0] {
                Argument::Of(first) => match &first.says {
                    Says::Name(name) => Some(&name.text),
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
fn key_of(of: &Item) -> Option<(&String, &Expr)> {
    match &of.gives {
        Gives::Named(name, Some(value)) => Some((name, value)),
        Gives::Unnamed(value) => {
            let name = name_of(value)?;
            Some((name, value))
        }
        _ => None,
    }
}

/// Whether an expression is `count()`, the aggregate.
#[verus_spec(r =>
    ensures
        r == counts(*of),
)]
fn is_count(of: &Expr) -> bool {
    let Says::Call(call) = &of.says else {
        return false;
    };
    if call.name.as_str() != "count" || !call.args.is_empty() {
        return false;
    }
    match &call.stands {
        Stands::Let(one) => !matches!(&one.of, Of::Function(_)),
        _ => true,
    }
}

/// The column of an aggregate that is covered, with what it asks.
#[verus_spec(r =>
    ensures
        r is Some == aggregate_name(*of) is Some,
        r matches Some((name, asks)) ==> aggregate_name(*of) == Some(name@) && said(item_value(*of)) == Some(asks.said()),
)]
fn aggregate_of(of: &Item) -> Option<(&str, Asks<'_>)> {
    match &of.gives {
        Gives::Named(name, Some(value)) => {
            let asks = asks_of(value)?;
            Some((name.as_str(), asks))
        }
        Gives::Unnamed(value) => {
            if !is_count(value) {
                return None;
            }
            proof! {
                reveal_strlit("count");
                reveal(which_of);
            }
            let asks = asks_of(value)?;
            Some(("count_", asks))
        }
        _ => None,
    }
}

/// Whether some name is this one.
#[verus_spec(r =>
    ensures
        r == exists|i: int| 0 <= i < names@.len() && (#[trigger] names@[i])@ == name@,
)]
fn has(names: &[&str], name: &str) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= names@.len(),
            forall|j: int| 0 <= j < i ==> (#[trigger] names@[j])@ != name@,
        decreases names@.len() - i,
    ))]
    while i < names.len() {
        if *names[i] == *name {
            return true;
        }
        i += 1;
    }
    false
}

/// Whether the walk that is proved takes a `summarize` with these items: each says the name of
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
    let mut names: Vec<&str> = Vec::new();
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
        let name = name.as_str();
        proof! { assert(every[i as int] == name@); }
        if has(&names, name) {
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
        if has(&names, name) {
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
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(unused_variables, reason = "only the contract reads the stage")
    )]
    #[expect(
        clippy::too_many_lines,
        reason = "one stage: its keys, its tests, its aggregates and what it leaves"
    )]
    #[expect(
        clippy::manual_map,
        reason = "a proof reads no closure that changes what it takes"
    )]
    pub(super) fn grouped(
        &mut self,
        table: Table,
        keys: &[Item],
        aggs: &[Item],
        s: &Stage,
    ) -> Table {
        proof_decl! { let ghost was = table; }
        let mut row = Row::of(&table);
        proof_decl! {
            let ghost row0 = row;
            let ghost mut made: Seq<(Term, Type)> = Seq::empty();
            let ghost every = all_names(keys@, aggs@);
        }
        let mut by: Vec<(String, Term)> = Vec::new();
        let mut columns: Columns = Vec::new();
        let mut i = 0;
        proof! {
            assert(walks_terms(*self, row0, *self, row, values_in(keys@).take(0), made));
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= keys@.len(),
                every == all_names(keys@, aggs@),
                tells_groups(keys@, aggs@),
                by@.len() == i,
                made.len() == i,
                columns@.len() == i,
                forall|j: int| 0 <= j < i ==> (#[trigger] by@[j]).0@ == every[j] && by@[j].1 == made[j].0,
                forall|j: int| 0 <= j < i ==> (#[trigger] columns@[j]).0@ == every[j] && columns@[j].1 == made[j].1,
                walks_terms(*old(self), row0, *self, row, values_in(keys@).take(i as int), made),
            decreases keys@.len() - i,
        ))]
        while i < keys.len() {
            proof! { assert(key_name(keys@[i as int]) is Some); }
            if let Some((name, value)) = key_of(&keys[i]) {
                proof_decl! { let ghost (k1, row1, sofar) = (*self, row, made); }
                let (term, ty) = self.term(value, &mut row);
                proof! {
                    assert(values_in(keys@)[i as int] == *value);
                    lemma_one_more_term(*old(self), row0, k1, row1, *self, row, values_in(keys@), i as int, sofar, (term, ty));
                    made = sofar.push((term, ty));
                    assert(every[i as int] == name@);
                }
                columns.push((name.clone(), ty));
                by.push((name.clone(), term));
            }
            i += 1;
        }
        proof! { assert(values_in(keys@).take(i as int) =~= values_in(keys@)); }
        proof_decl! { let ghost row1 = row; }
        // What an aggregate asks is walked apart from the keys.
        let mut row = Row::of(&table);
        proof_decl! {
            let ghost mid = *self;
            let ghost rowb = row;
            let ghost mut calls: Seq<Made> = Seq::empty();
            // Of a table with an order, a list has more to say, and nothing is claimed.
            let ghost plain = was.order@.len() == 0;
        }
        proof! {
            assert(walks_calls(mid, rowb, *self, row, values_in(aggs@).take(0), calls));
        }
        let mut each_of: Vec<Aggregate> = Vec::new();
        let mut more = More::none();
        let mut n = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n <= aggs@.len(),
                every == all_names(keys@, aggs@),
                tells_groups(keys@, aggs@),
                made.len() == keys@.len(),
                plain == (was.order@.len() == 0),
                table == was,
                each_of@.len() == n,
                calls.len() == n,
                walks_calls(mid, rowb, *self, row, values_in(aggs@).take(n as int), calls),
                columns@.len() == keys@.len() + n,
                plain && (forall|j: int| 0 <= j < n ==> suits_made(#[trigger] calls[j], aggs@[j])) ==> more.is_none(),
                forall|j: int| 0 <= j < n && plain && suits_made(#[trigger] calls[j], aggs@[j]) ==> is_agg(each_of@[j].formal(), every[keys@.len() + j], item_value(aggs@[j]), calls[j]),
                forall|j: int| 0 <= j < keys@.len() ==> (#[trigger] columns@[j]).0@ == every[j] && columns@[j].1 == made[j].1,
                forall|j: int| 0 <= j < n ==> (#[trigger] columns@[keys@.len() + j]).0@ == every[keys@.len() + j],
                forall|j: int| 0 <= j < n && plain && suits_made(#[trigger] calls[j], aggs@[j]) ==> columns@[keys@.len() + j].1 == made_type(calls[j], aggs@[j]),
            decreases aggs@.len() - n,
        ))]
        while n < aggs.len() {
            proof! { assert(aggregate_name(aggs@[n as int]) is Some); }
            if let Some((name, asks)) = aggregate_of(&aggs[n]) {
                proof_decl! {
                    let ghost (k1, row1b, sofar) = (*self, row, calls);
                    let ghost mut one = Made { meets: None, value: None };
                }
                proof! {
                    assert(every[keys@.len() + n] == name@);
                    assert(values_in(aggs@)[n as int] == item_value(aggs@[n as int]));
                }
                let meets = match asks.test {
                    Some(test) => Some(self.test(test, &mut row)),
                    None => None,
                };
                proof_decl! { let ghost (km, rowm) = (*self, row); }
                let value = match asks.value {
                    Some(value) => Some(self.term(value, &mut row)),
                    None => None,
                };
                proof! {
                    one = Made { meets, value };
                    lemma_one_more_call(mid, rowb, k1, row1b, km, rowm, *self, row, values_in(aggs@), n as int, sofar, one);
                    calls = sofar.push(one);
                }
                let ty = match &value {
                    Some((_, ty)) => *ty,
                    None => Type::Unknown,
                };
                let gathers = matches!(asks.which, Which::List | Which::Set);
                let (agg, ty) = if suits(asks.which, ty) && (table.order.is_empty() || !gathers) {
                    let of = match value {
                        Some((of, _)) => Some(of),
                        None => None,
                    };
                    let agg = plainly_made(asks.which, name, of, asks.most, asks.stated);
                    if gathers {
                        more.lists.push(name.to_owned());
                    }
                    (agg, gives_type(asks.which, ty))
                } else {
                    let bare = meets.is_some() || keys.is_empty();
                    more.shaped(
                        (self.s.followed(), self.s.place(asks.call.at), self.s.via()),
                        &asks,
                        (name, n),
                        value,
                        &table.order,
                        bare,
                    )
                };
                proof_decl! { let ghost base = agg.formal(); }
                let agg = match meets {
                    Some(meets) => agg.only(meets),
                    None => agg,
                };
                proof_decl! { let ghost dressed_of = agg.formal(); }
                let agg = agg.at(self.s.place(asks.call.at), self.s.via());
                proof! {
                    let e = item_value(aggs@[n as int]);
                    assert(said(e) == Some(asks.said()));
                    assert forall|j: int| 0 <= j < n implies calls[j] == #[trigger] sofar[j] by {}
                    assert(calls[n as int] == one);
                    if plain && suits_made(one, aggs@[n as int]) {
                        let of = match one.value { Some(of) => Some(of.0), None => None };
                        assert(is_base(base, name@, asks.which, of, asks.said().most));
                        assert(dressed(agg.formal(), dressed_of));
                        if let Some(p) = one.meets {
                            assert(put_in(base, "where"@, p.formal(), dressed_of));
                        } else {
                            assert(base == dressed_of);
                        }
                        lemma_is_agg(base, dressed_of, agg.formal(), name@, e, one);
                    }
                    if forall|j: int| 0 <= j < n + 1 ==> suits_made(#[trigger] calls[j], aggs@[j]) {
                        assert forall|j: int| 0 <= j < n implies suits_made(#[trigger] sofar[j], aggs@[j]) by {
                            assert(calls[j] == sofar[j]);
                        }
                        assert(suits_made(calls[n as int], aggs@[n as int]));
                    }
                }
                each_of.push(agg);
                columns.push((name.to_owned(), ty));
            }
            n += 1;
        }
        proof_decl! {
            let ghost (given, typed) = (by@, columns@);
            let ghost told = each_of@.map_values(|a: Aggregate| a.formal());
        }
        let More { set, hidden, lists } = more;
        let each_of = last_hidden(each_of, &hidden);
        let plan = table
            .plan
            .group(Keys::by(by, MissingKey::Same), each_of, OnEmpty::Row);
        let plan = completed(plan, set, &hidden);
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
            r.copies.says(&lists[i], true);
            i += 1;
        }
        proof! {
            assert(values_in(aggs@).take(n as int) =~= values_in(aggs@));
            assert forall|i: int| 0 <= i < keys@.len() implies Some((#[trigger] given[i]).0@) == key_name(keys@[i]) by {
                assert(key_name(keys@[i]) is Some);
            }
            if plain && all_suit(calls, aggs@) {
                let j = was.plan.formal();
                let none = Seq::<(Seq<char>, opentide_semantics::json::Json)>::empty();
                let head = seq![("input"@, j), ("keys"@, crate::made::each_pair(given))];
                let missing = ("missing_key"@, MissingKey::Same.formal());
                let last = ("aggs"@, opentide_semantics::json::Json::List(told));
                let on = ("on_empty"@, OnEmpty::Row.formal());
                assert(each(each_of@)->List_0 =~= told);
                if keys@.len() > 0 {
                    assert(head + seq![missing] + seq![last] + none =~= group_members(j, given, told));
                } else {
                    assert(crate::made::each_pair(given)->List_0 =~= Seq::empty());
                    assert(head + none + seq![last] + seq![on] =~= group_members(j, given, told));
                }
                let rest = every.skip(made.len() as int);
                assert forall|k: int| 0 <= k < told.len() implies is_agg(#[trigger] told[k], rest[k], values_in(aggs@)[k], calls[k]) by {
                    assert(suits_made(calls[k], aggs@[k]));
                    assert(rest[k] == every[keys@.len() + k]);
                }
                assert(columns_so(typed, keys@, aggs@, made, calls)) by {
                    assert forall|i: int| 0 <= i < every.len() implies (#[trigger] known(typed)[i]) == (every[i], if i < keys@.len() { made[i].1 } else { made_type(calls[i - keys@.len()], aggs@[i - keys@.len()]) }) by {
                        if i >= keys@.len() {
                            let k = i - keys@.len();
                            assert(suits_made(calls[k], aggs@[k]));
                            assert(typed[keys@.len() + k].0@ == every[keys@.len() + k]);
                        }
                    }
                    assert(known(typed) =~= Seq::new(
                        every.len(),
                        |i: int| (every[i], if i < keys@.len() { made[i].1 } else { made_type(calls[i - keys@.len()], aggs@[i - keys@.len()]) }),
                    ));
                }
                assert(makes_groups(was, r, *s, given, made, calls, told));
            }
            lemma_groups(*old(self), was, row0, mid, row1, rowb, *self, row, *s, given, made, calls, told, r);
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
