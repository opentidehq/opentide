//! `summarize arg_max(t, *)` without a key: one row of all, and of no rows a row of what
//! Kusto gives for none (#5243). What the proof is said of is in `kql::picked::alone`.
//!
//! Verus: proved in #6133

#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
use vstd::prelude::*;

use super::picked::can_take;
#[cfg(verus_keep_ghost)]
use super::picked::{is_row_of, picked_values};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Agg, Aggregate, Choice, Keys, Order, Plan, Term};
use crate::kql::Kql;
#[cfg(verus_keep_ghost)]
use crate::kql::frame::{known, walks_terms};
#[cfg(verus_keep_ghost)]
use crate::kql::picked::alone::{
    Alone, column_json, is_first_of, is_firsts, is_group_of, is_or_empty, is_walked_alone,
    makes_alone, makes_picked_all, picks_alone, texts_of,
};
#[cfg(verus_keep_ghost)]
use crate::kql::picked::{greatest_of, named_in, picked_by, shown_of};
#[cfg(verus_keep_ghost)]
use crate::kql::scalar::Row;
#[cfg(verus_keep_ghost)]
use crate::kql::tabular::picked::can_pick;
use crate::kql::tree::{Item, Stage};
use crate::kql::types::{Table, Type};
#[cfg(verus_keep_ghost)]
use crate::made::nodes::aggregate_json;
#[cfg(verus_keep_ghost)]
use crate::made::{each, each_pair};
use crate::words::OnEmpty;

/// Whether the walk here takes a `summarize` of this table: it picks one row of all by a
/// column, with no key.
#[verus_spec(r =>
    ensures
        r == (picks_alone(keys@, aggs@)
            && can_pick(table.open, known(table.columns@), picked_by(keys@, aggs@), shown_of(aggs@))),
)]
pub(super) fn is_picked_alone(table: &Table, keys: &[Item], aggs: &[Item]) -> bool {
    keys.is_empty() && can_take(table, keys, aggs)
}

/// A column, or `""` where that is absent.
#[verus_spec(r =>
    ensures
        is_or_empty(r.formal(), name@),
)]
fn or_empty(name: &str) -> Term {
    let of = Term::field(name, None);
    let none = Term::text("");
    proof_decl! { let ghost (a, b) = (of, none); }
    let args = vec![of, none];
    proof! {
        reveal_strlit("");
        assert(args@ =~= seq![a, b]);
        assert(""@ =~= Seq::<char>::empty());
        assert(a.formal() == column_json(name@));
    }
    Term::call("coalesce", args)
}

/// The first value of a column, an absent one too.
#[verus_spec(r =>
    ensures
        is_first_of(r.formal(), name@),
)]
fn first_value(name: &str) -> Aggregate {
    let of = Term::field(name, None);
    let order = Order(Vec::new());
    proof_decl! { let ghost (x, y) = (of, order); }
    let by = Choice::of(order);
    proof_decl! { let ghost c = by; }
    proof! {
        assert(y.formal()->List_0 =~= Seq::empty());
    }
    let first = Aggregate::new(name, Agg::First(of, by));
    proof_decl! { let ghost plain = first.formal(); }
    let made = first.with("skip_missing", false);
    proof! {
        assert(x.formal() == column_json(name@));
        assert(plain == aggregate_json(name@, Agg::First(x, c)));
    }
    made
}

verus! {

/// One more column: its name joins the texts where it is one.
proof fn lemma_texts_of(cols: Seq<(Seq<char>, Type)>, i: int)
    requires
        0 <= i < cols.len(),
    ensures
        texts_of(cols.take(i + 1)) == if cols[i].1 == Type::Str {
            texts_of(cols.take(i)).push(cols[i].0)
        } else {
            texts_of(cols.take(i))
        },
{
    reveal(Seq::filter);
    assert(cols.take(i + 1).drop_last() =~= cols.take(i));
    let text = |c: (Seq<char>, Type)| c.1 == Type::Str;
    let name = |c: (Seq<char>, Type)| c.0;
    if cols[i].1 == Type::Str {
        assert(cols.take(i).filter(text).push(cols[i]).map_values(name) =~= cols.take(i).filter(
            text,
        ).map_values(name).push(cols[i].0));
    }
}

} // verus!

/// The `group` of the first value of each column, then `""` for each text that is absent.
#[verus_spec(r =>
    ensures
        exists|node: formal::Json, set: Seq<(String, Term)>|
            #[trigger] makes_alone(*kept, Table { plan: r, ..*kept }, node, set),
)]
fn firsts_of(kept: &Table) -> Plan {
    proof_decl! {
        let ghost cols = known(kept.columns@);
        let ghost names = cols.map_values(|c: (Seq<char>, Type)| c.0);
    }
    let mut firsts: Vec<Aggregate> = Vec::new();
    let mut texts: Vec<(String, Term)> = Vec::new();
    let mut i = 0;
    proof! {
        reveal(Seq::filter);
        assert(texts_of(cols.take(0)) =~= Seq::empty());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= kept.columns@.len(),
            cols == known(kept.columns@),
            names == cols.map_values(|c: (Seq<char>, Type)| c.0),
            firsts@.len() == i,
            forall|j: int| 0 <= j < i ==> is_first_of((#[trigger] firsts@[j]).formal(), names[j]),
            texts@.len() == texts_of(cols.take(i as int)).len(),
            forall|j: int| 0 <= j < texts@.len() ==> (#[trigger] texts@[j]).0@
                == texts_of(cols.take(i as int))[j] && is_or_empty(
                texts@[j].1.formal(),
                texts_of(cols.take(i as int))[j],
            ),
        decreases kept.columns@.len() - i,
    ))]
    while i < kept.columns.len() {
        let (name, ty) = &kept.columns[i];
        firsts.push(first_value(name));
        proof! {
            assert(names[i as int] == name@);
            assert(cols[i as int] == (name@, *ty));
            lemma_texts_of(cols, i as int);
        }
        if matches!(ty, Type::Str) {
            texts.push((name.clone(), or_empty(name)));
        }
        i += 1;
    }
    proof! {
        assert(cols.take(i as int) =~= cols);
    }
    proof_decl! { let ghost (all, set) = (firsts@, texts@); }
    let plan = kept.plan.again().group(Keys::None, firsts, OnEmpty::Row);
    proof_decl! { let ghost node = plan.formal(); }
    proof! {
        let head = seq![
            ("input"@, kept.plan.formal()),
            ("keys"@, each_pair(Seq::<(String, Term)>::empty())),
        ];
        let (each_of, on) = (("aggs"@, each(all)), ("on_empty"@, OnEmpty::Row.formal()));
        let empty = Seq::<(Seq<char>, formal::Json)>::empty();
        assert(head + empty + seq![each_of] + seq![on] =~= seq![head[0], head[1], each_of, on]);
        assert(is_group_of(node, kept.plan.formal(), all));
        assert(is_firsts(node, kept.plan.formal(), names));
    }
    let plan = if texts.is_empty() {
        plan
    } else {
        plan.map(texts)
    };
    proof! {
        assert(makes_alone(*kept, Table { plan, ..*kept }, node, set));
    }
    plan
}

#[verus_verify]
impl Kql<'_> {
    /// The row that is picked, then a `group` without keys, which gives a row of no rows
    /// too, then `""` for a text that no row gave. At most one row comes into the `group`,
    /// so the first value of each column is that row's.
    #[verus_spec(r =>
        requires
            of.is matches crate::kql::tree::Does::Summarize(some, by) && some@ == aggs@ && by@ == keys@,
            picks_alone(keys@, aggs@),
            can_pick(table.open, known(table.columns@), picked_by(keys@, aggs@), shown_of(aggs@)),
        ensures
            exists|walked: Alone| #[trigger] is_walked_alone(*old(self), table, *final(self), r, keys@, aggs@, walked),
        decreases *of, 5nat,
    )]
    pub(super) fn picks_alone_rows(
        &mut self,
        table: Table,
        keys: &[Item],
        aggs: &[Item],
        of: &Stage,
    ) -> Table {
        proof_decl! { let ghost from = table; }
        let kept = self.picked_rows(table, keys, aggs, of);
        proof_decl! {
            let ghost (row0, row1, made) = choose|row0: Row, row1: Row, made: Seq<(Term, Type)>|
                {
                    &&& is_row_of(row0, from)
                    &&& #[trigger] walks_terms(*old(self), row0, *self, row1, picked_values(keys@, aggs@), made)
                    &&& from.copies.keeps_none() && from.order@.len() == 0 ==> makes_picked_all(
                        from,
                        kept,
                        made.last().0,
                        greatest_of(aggs@),
                        picked_by(keys@, aggs@),
                        shown_of(aggs@),
                    )
                };
        }
        let plan = firsts_of(&kept);
        proof_decl! {
            let ghost (node, set) = choose|node: formal::Json, set: Seq<(String, Term)>|
                #[trigger] makes_alone(kept, Table { plan, ..kept }, node, set);
        }
        let r = Table { plan, ..kept };
        proof! {
            let walked = Alone { row0, row1, made, kept, node, set };
            assert(makes_alone(kept, r, node, set));
            assert(is_walked_alone(*old(self), from, *self, r, keys@, aggs@, walked));
        }
        r
    }
}
