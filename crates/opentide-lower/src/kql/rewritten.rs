//! `extend` of a column by a value of itself (#5243): `extend a = tostring(a)`. Where what the
//! lowering makes of it is no more than the column, the column is not set at all, so that a
//! list of one in it stays a list. What the rows are then, KQL's meaning allows.
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: pending #5243
use opentide_semantics::env::{Fate, Scope, Stop, as_map, each, each_row};
use opentide_semantics::json as formal;
use opentide_semantics::meaning::{World, table, term};
use opentide_semantics::module as means_as;
use opentide_semantics::value::{Record, Text, Value, column, in_order, one, over};
use vstd::prelude::*;

use super::Kql;
use super::extended::{
    all_given, all_mean, bared, covers_items, item_name, item_value, lemma_all_mean,
    lemma_bare_each, lemma_named_so, lemma_one_fate, lemma_row_made, lemma_rows_allowed,
    lemma_stays, lemma_stop_allowed, lemma_taken, may_be_column, names_plain, typed_so, values_in,
};
use super::frame::{covered, goes_with, had_room, known, means_term, walks_terms};
use super::meaning::tables::named::{
    is_made, is_named, item_row, items_at, items_of, made_at, made_names, same_but_named,
    same_but_nulls,
};
use super::meaning::tables::shapes::{columns_typed, item_types, set_columns};
use super::meaning::tables::{at_row, on_row, unbound};
use super::meaning::values::asks;
use super::meaning::{self, Asked, Tabled, found, kept_as, type_of};
use super::own::is_itself;
use super::projected::lemma_filled;
use super::projected::{
    lemma_between, lemma_held, lemma_nth_set, lemma_set_before, nth_set, set_before,
};
use super::scalar::Row;
use super::sourced::lemma_map_read;
use super::staged::{
    after_stage, all_apart, all_fit, at_work, bare, bare_rows, carries, fits_row, gives, gives_so,
    lemma_asked_at, reads_table, runs, sees, stands, typed_split, walks_stage,
};
use super::tree::{Does, Expr, Gives, Item, Says, Stage};
use super::types::{Table, Type};
use crate::esql::value::doubled;
use crate::form::{Term, Value as _};
use crate::made::nodes::is_node;
use crate::made::{each_pair, says_plan, says_term};
use crate::told::alike;
use crate::told::applied::{lemma_over_in_order, lemma_over_map};
use crate::told::outcomes::{self, comes};
use crate::told::rows::{lemma_map_each, mapped, set_fates, set_on};

verus! {

// ------------------------------------------------------------------ what is covered
/// Whether a column that may stay as it is has a name that reads nothing else of a row
/// without it.
pub(in crate::kql) open spec fn stays_named(it: Item) -> bool {
    may_be_column(item_value(it), item_name(it)) ==> !item_name(it).contains('.')
}

/// Whether the proof covers these items of an `extend`, whose values may be the columns that
/// they are given to.
pub(in crate::kql) open spec fn covers_rewrite(q: Asked, t: Tabled, of: Seq<Item>) -> bool {
    let shape = on_row(q, t, Seq::empty());
    &&& all_given(of)
    &&& names_plain(of)
    &&& forall|i: int| 0 <= i < of.len() ==> stays_named(#[trigger] of[i])
    &&& exists|rows: Seq<Record>|
        rows.len() > 0 && all_fit(q, t, rows) && #[trigger] covers_items(
            at_row(q, t, rows, 0),
            shape,
            of,
        )
    &&& forall|rows: Seq<Record>, i: int|
        (t.may)(Ok(rows)) && all_fit(q, t, rows) && 0 <= i < rows.len() ==> #[trigger] covers_items(
            at_row(q, t, rows, i),
            shape,
            of,
        )
}

/// What is covered where no value may be its column is covered so too.
pub(in crate::kql) proof fn lemma_covers_both(q: Asked, t: Tabled, of: Seq<Item>)
    requires
        super::extended::covers_extend(q, t, of),
    ensures
        covers_rewrite(q, t, of),
{
    super::extended::lemma_new_is_given(of);
    assert forall|i: int| 0 <= i < of.len() implies stays_named(#[trigger] of[i]) by {
        assert(super::extended::is_new(of[i]));
    }
}

/// And the other way around, of items that have no column as their value.
pub(in crate::kql) proof fn lemma_covers_new(q: Asked, t: Tabled, of: Seq<Item>)
    requires
        covers_rewrite(q, t, of),
        super::extended::all_new(of),
    ensures
        super::extended::covers_extend(q, t, of),
{
}

/// What the walk of an `extend` with these items promises, as any stage that has them.
pub(in crate::kql) open spec fn walks_rewrite(
    before: Kql,
    from: Table,
    after: Kql,
    to: Table,
    of: Seq<Item>,
) -> bool {
    forall|q: Asked, w: World, t: Tabled, s: Stage|
        #![trigger at_work(before, from, q, t), sees(q, w), after_stage(q, t, s)]
        (s.is matches Does::Extend(items) && items@ == of) && at_work(before, from, q, t) && sees(
            q,
            w,
        ) && covers_rewrite(q, t, of) ==> carries(
            before,
            from,
            after,
            to,
            q,
            t,
            after_stage(q, t, s),
        )
}

// ------------------------------------------------------------------ what is set and what stays
/// Whether the columns that are set are those of some items, in their order, but for the items
/// whose terms are the columns themselves.
#[verifier::opaque]
pub(in crate::kql) open spec fn sets_rest(
    set: Seq<(String, Term)>,
    of: Seq<Item>,
    made: Seq<(Term, Type)>,
    kept: Seq<bool>,
) -> bool {
    &&& kept.len() <= of.len()
    &&& kept.len() <= made.len()
    &&& set.len() == set_before(kept, kept.len())
    &&& forall|i: int|
        0 <= i < kept.len() ==> if #[trigger] kept[i] {
            stays_itself(of[i], made[i].0)
        } else {
            set[set_before(kept, i as nat) as int].0@ == item_name(of[i]) && set[set_before(
                kept,
                i as nat,
            ) as int].1 == made[i].0
        }
}

/// Whether an item's column may stay: its term is that column.
pub(in crate::kql) open spec fn stays_itself(it: Item, of: Term) -> bool {
    is_itself(of.formal(), item_name(it)) && may_be_column(item_value(it), item_name(it))
}

/// Of no items nothing is set.
pub(in crate::kql) proof fn lemma_sets_none(of: Seq<Item>, made: Seq<(Term, Type)>)
    ensures
        sets_rest(Seq::empty(), of, made, Seq::empty()),
{
    reveal(sets_rest);
}

/// One item more is set, or stays.
pub(in crate::kql) proof fn lemma_sets_more(
    set: Seq<(String, Term)>,
    of: Seq<Item>,
    made: Seq<(Term, Type)>,
    kept: Seq<bool>,
    one: (Term, Type),
    more: Seq<(String, Term)>,
    stays: bool,
)
    requires
        sets_rest(set, of, made, kept),
        kept.len() < of.len(),
        made.len() == kept.len(),
        if stays {
            more == set && stays_itself(of[kept.len() as int], one.0)
        } else {
            more.len() == set.len() + 1 && more.drop_last() == set && more.last().0@ == item_name(
                of[kept.len() as int],
            ) && more.last().1 == one.0
        },
    ensures
        sets_rest(more, of, made.push(one), kept.push(stays)),
{
    reveal(sets_rest);
    let n = kept.len();
    let now = kept.push(stays);
    let all = made.push(one);
    super::projected::lemma_set_before_more(kept, stays, n);
    assert forall|i: int| 0 <= i < now.len() implies if #[trigger] now[i] {
        stays_itself(of[i], all[i].0)
    } else {
        more[set_before(now, i as nat) as int].0@ == item_name(of[i]) && more[set_before(
            now,
            i as nat,
        ) as int].1 == all[i].0
    } by {
        super::projected::lemma_set_before_more(kept, stays, i as nat);
        if i < n {
            assert(now[i] == kept[i] && all[i] == made[i]);
            if !kept[i] {
                lemma_set_before(kept, i as nat, n);
                let m = set_before(kept, i as nat) as int;
                assert(more[m] == set[m]) by {
                    assert(stays || more.drop_last()[m] == more[m]);
                }
            }
        }
    }
}

/// The same of what the module's plan reads.
#[verifier::opaque]
spec fn reads_rest(
    sets: Seq<(Text, means_as::Term)>,
    of: Seq<Item>,
    made: Seq<(Term, Type)>,
    kept: Seq<bool>,
) -> bool {
    &&& kept.len() == of.len() && made.len() == of.len()
    &&& sets.len() == set_before(kept, kept.len())
    &&& forall|i: int|
        0 <= i < kept.len() ==> if #[trigger] kept[i] {
            stays_itself(of[i], made[i].0)
        } else {
            sets[set_before(kept, i as nat) as int].0 == item_name(of[i]) && says_term(
                made[i].0.formal(),
                sets[set_before(kept, i as nat) as int].1,
            )
        }
}

proof fn lemma_reads_rest(
    set: Seq<(String, Term)>,
    of: Seq<Item>,
    made: Seq<(Term, Type)>,
    kept: Seq<bool>,
    sets: Seq<(Text, means_as::Term)>,
)
    requires
        sets_rest(set, of, made, kept),
        kept.len() == of.len(),
        made.len() == of.len(),
        sets.len() == set.len(),
        forall|i: int|
            0 <= i < set.len() ==> (#[trigger] sets[i]).0 == set[i].0@ && says_term(
                set[i].1.formal(),
                sets[i].1,
            ),
    ensures
        reads_rest(sets, of, made, kept),
{
    reveal(sets_rest);
    reveal(reads_rest);
    assert forall|i: int| 0 <= i < kept.len() && !(#[trigger] kept[i]) implies sets[set_before(
        kept,
        i as nat,
    ) as int].0 == item_name(of[i]) && says_term(
        made[i].0.formal(),
        sets[set_before(kept, i as nat) as int].1,
    ) by {
        lemma_set_before(kept, i as nat, kept.len());
        assert(sets[set_before(kept, i as nat) as int].0 == set[set_before(
            kept,
            i as nat,
        ) as int].0@);
    }
}

// ------------------------------------------------------------------ one row
/// What a term that is a column itself comes to.
spec fn own_value(row: Record, name: Text, j: formal::Json) -> Value {
    if says_term(j, means_as::Term::Field(name, None)) {
        one(column(Value::Map(row), name))
    } else {
        column(Value::Map(row), name)
    }
}

/// What each item came to at a row.
spec fn rest_fates(
    row: Record,
    of: Seq<Item>,
    made: Seq<(Term, Type)>,
    kept: Seq<bool>,
    vs: Seq<Fate<Value>>,
) -> Seq<Fate<Value>> {
    Seq::new(
        of.len(),
        |i: int|
            if kept[i] {
                Ok(own_value(row, item_name(of[i]), made[i].0.formal()))
            } else {
                vs[set_before(kept, i as nat) as int]
            },
    )
}

/// A column itself comes to what its item means.
proof fn lemma_itself_is_meant(q: Asked, w: World, here: Scope, it: Item, made: (Term, Type))
    requires
        means_term(made, q, w, here, item_value(it)),
        is_itself(made.0.formal(), item_name(it)),
    ensures
        meaning::value(q, item_value(it))(Ok(own_value(here.row, item_name(it), made.0.formal()))),
{
    broadcast use {
        opentide_semantics::spelled::lemma_field,
        opentide_semantics::spelled::lemma_held,
    };

    let (j, name) = (made.0.formal(), item_name(it));
    let may = meaning::value(q, item_value(it));
    let x = if says_term(j, means_as::Term::Field(name, None)) {
        means_as::Term::Field(name, None)
    } else {
        means_as::Term::Held(name, None)
    };
    assert(says_term(j, x));
    assert(comes(w, x, here, may));
    reveal(comes);
    assert(alike(here, here));
    assert(may(term(w, x, here)));
}

/// What each item came to is what it means there.
proof fn lemma_rest_fates(
    q: Asked,
    w: World,
    here: Scope,
    of: Seq<Item>,
    made: Seq<(Term, Type)>,
    kept: Seq<bool>,
    sets: Seq<(Text, means_as::Term)>,
)
    requires
        reads_rest(sets, of, made, kept),
        all_mean(made, q, w, here, of),
    ensures
        ({
            let vs = set_fates(w, sets, here);
            let all = rest_fates(here.row, of, made, kept, vs);
            &&& vs.len() == set_before(kept, kept.len()) && kept.len() == of.len() == made.len()
            &&& forall|i: int|
                0 <= i < of.len() ==> meaning::value(q, item_value(of[i]))(#[trigger] all[i])
            &&& forall|i: int|
                0 <= i < kept.len() ==> if #[trigger] kept[i] {
                    all[i] is Ok
                } else {
                    all[i] == vs[set_before(kept, i as nat) as int]
                }
        }),
{
    reveal(reads_rest);
    let vs = set_fates(w, sets, here);
    let all = rest_fates(here.row, of, made, kept, vs);
    assert forall|i: int| 0 <= i < of.len() implies meaning::value(q, item_value(of[i]))(
        #[trigger] all[i],
    ) by {
        assert(means_term(made[i], q, w, here, item_value(of[i])));
        if kept[i] {
            lemma_itself_is_meant(q, w, here, of[i], made[i]);
        } else {
            let m = set_before(kept, i as nat);
            lemma_set_before(kept, i as nat, kept.len());
            lemma_one_fate(made[i], sets[m as int].1, item_value(of[i]), q, w, here, m);
        }
    }
}

/// The columns of a row with some set.
proof fn lemma_over_names(row: Record, names: Seq<Text>, values: Seq<Value>)
    requires
        in_order(row),
        names.len() == values.len(),
        forall|i: int, j: int|
            0 <= i < j < names.len() ==> #[trigger] names[i] != #[trigger] names[j],
    ensures
        ({
            let r = over(row, Seq::new(names.len(), |k: int| (names[k], values[k])));
            &&& in_order(r)
            &&& forall|i: int|
                0 <= i < names.len() ==> as_map(r).contains_key(#[trigger] names[i]) && as_map(
                    r,
                )[names[i]] == values[i]
            &&& forall|c: Text|
                !names.contains(c) ==> #[trigger] as_map(r).contains_key(c) == as_map(
                    row,
                ).contains_key(c) && (as_map(r).contains_key(c) ==> as_map(r)[c] == as_map(row)[c])
        }),
{
    let set = Seq::new(names.len(), |k: int| (names[k], values[k]));
    lemma_over_in_order(row, set);
    lemma_over_map(row, set);
    lemma_filled(set, names);
    assert forall|i: int| 0 <= i < names.len() implies as_map(over(row, set)).contains_key(
        #[trigger] names[i],
    ) && as_map(over(row, set))[names[i]] == values[i] by {
        assert(as_map(set).contains_key(names[i]));
        assert(set[i].1 == values[i]);
    }
    assert forall|c: Text| !names.contains(c) implies #[trigger] as_map(
        over(row, set),
    ).contains_key(c) == as_map(row).contains_key(c) && (as_map(over(row, set)).contains_key(c)
        ==> as_map(over(row, set))[c] == as_map(row)[c]) by {
        assert(!as_map(set).contains_key(c));
    }
}

/// A row in which some columns stay, beside the one in which each is set to what it reads as.
#[verifier::spinoff_prover]
proof fn lemma_beside_all(
    row: Record,
    items: Seq<Item>,
    made: Seq<(Term, Type)>,
    kept: Seq<bool>,
    sets: Seq<(Text, means_as::Term)>,
    few: Seq<Value>,
    many: Seq<Value>,
)
    requires
        in_order(row),
        all_given(items),
        forall|i: int| 0 <= i < items.len() ==> stays_named(#[trigger] items[i]),
        reads_rest(sets, items, made, kept),
        few.len() == sets.len(),
        many.len() == items.len(),
        forall|i: int|
            0 <= i < kept.len() ==> if #[trigger] kept[i] {
                many[i] == own_value(row, item_name(items[i]), made[i].0.formal())
            } else {
                many[i] == few[set_before(kept, i as nat) as int]
            },
    ensures
        ({
            let a = over(row, Seq::new(sets.len(), |k: int| (sets[k].0, few[k])));
            let b = over(row, Seq::new(items.len(), |k: int| (item_name(items[k]), many[k])));
            &&& same_but_named(items, a, b)
            &&& forall|c: Text| #[trigger]
                as_map(b).contains_key(c) && !(one(as_map(b)[c]) is Missing) ==> as_map(
                    a,
                ).contains_key(c) && !(one(as_map(a)[c]) is Missing)
        }),
{
    reveal(reads_rest);
    let names = Seq::new(items.len(), |k: int| item_name(items[k]));
    let some = Seq::new(sets.len(), |k: int| sets[k].0);
    let a = over(row, Seq::new(sets.len(), |k: int| (sets[k].0, few[k])));
    let b = over(row, Seq::new(items.len(), |k: int| (item_name(items[k]), many[k])));
    assert forall|i: int, j: int| 0 <= i < j < names.len() implies #[trigger] names[i]
        != #[trigger] names[j] by {
        assert(item_name(items[i]) != item_name(items[j]));
    }
    assert forall|k: int| 0 <= k < sets.len() implies ({
        let i = nth_set(kept, k as nat, kept.len());
        &&& 0 <= i < kept.len() && !kept[i] && set_before(kept, i as nat) == k
        &&& #[trigger] some[k] == names[i]
    }) by {
        lemma_nth_set(kept, k as nat, kept.len());
        assert(!kept[nth_set(kept, k as nat, kept.len())]);
    }
    assert forall|i: int, j: int| 0 <= i < j < some.len() implies #[trigger] some[i]
        != #[trigger] some[j] by {
        let (x, y) = (nth_set(kept, i as nat, kept.len()), nth_set(kept, j as nat, kept.len()));
        assert(some[i] == names[x] && some[j] == names[y]);
        assert(set_before(kept, x as nat) == i && set_before(kept, y as nat) == j);
        if x < y {
            assert(names[x] != names[y]);
        } else {
            assert(names[y] != names[x]);
        }
    }
    lemma_over_names(row, names, many);
    lemma_over_names(row, some, few);
    assert(Seq::new(names.len(), |k: int| (names[k], many[k])) =~= Seq::new(
        items.len(),
        |k: int| (item_name(items[k]), many[k]),
    ));
    assert(Seq::new(some.len(), |k: int| (some[k], few[k])) =~= Seq::new(
        sets.len(),
        |k: int| (sets[k].0, few[k]),
    ));
    // Of each column that is named, in both.
    assert forall|i: int| 0 <= i < names.len() implies #[trigger] at_name(row, a, b, names[i]) by {
        let c = names[i];
        assert(c == item_name(items[i]));
        if kept[i] {
            assert(!some.contains(c)) by {
                if some.contains(c) {
                    let k = choose|k: int| 0 <= k < some.len() && some[k] == c;
                    let j = nth_set(kept, k as nat, kept.len());
                    assert(names[j] == c && j != i);
                }
            }
            assert(stays_named(items[i]));
            lemma_held(row, c);
            opentide_semantics::value::lemma_one_is_settled(column(Value::Map(row), c));
        } else {
            let m = set_before(kept, i as nat);
            lemma_set_before(kept, i as nat, kept.len());
            assert(some[m as int] == c);
        }
    }
    assert forall|c: Text| names.contains(c) implies #[trigger] at_name(row, a, b, c) by {
        let i = choose|i: int| 0 <= i < names.len() && names[i] == c;
        assert(at_name(row, a, b, names[i]));
    }
    assert forall|c: Text| !is_named(items, c) implies !#[trigger] names.contains(c) by {
        if names.contains(c) {
            let i = choose|i: int| 0 <= i < names.len() && names[i] == c;
            assert(items[i].gives is Named);
        }
    }
    assert forall|c: Text| !names.contains(c) implies !#[trigger] some.contains(c) by {
        if some.contains(c) {
            let k = choose|k: int| 0 <= k < some.len() && some[k] == c;
            assert(names[nth_set(kept, k as nat, kept.len())] == c);
        }
    }
    assert forall|c: Text| #[trigger] as_map(a).contains_key(c) implies as_map(b).contains_key(c)
        && (as_map(a)[c] == as_map(b)[c] || one(as_map(a)[c]) == as_map(b)[c] || as_map(a)[c]
        == one(as_map(b)[c])) by {
        if names.contains(c) {
            assert(at_name(row, a, b, c));
        } else {
            assert(!some.contains(c));
        }
    }
    assert forall|c: Text| #[trigger] as_map(b).contains_key(c) implies (!as_map(a).contains_key(c)
        ==> one(as_map(b)[c]) is Missing && !c.contains('.')) && (!(one(as_map(b)[c]) is Missing)
        ==> as_map(a).contains_key(c) && !(one(as_map(a)[c]) is Missing)) by {
        if names.contains(c) {
            assert(at_name(row, a, b, c));
        } else {
            assert(!some.contains(c));
        }
    }
    assert forall|c: Text| !is_named(items, c) implies #[trigger] as_map(a).contains_key(c)
        == as_map(b).contains_key(c) && (as_map(a).contains_key(c) ==> as_map(a)[c] == as_map(
        b,
    )[c]) by {
        assert(!names.contains(c));
        assert(!some.contains(c));
    }
}

/// What two such rows hold in a column that an item names.
spec fn at_name(row: Record, a: Record, b: Record, c: Text) -> bool {
    &&& as_map(b).contains_key(c)
    &&& if as_map(a).contains_key(c) {
        &&& as_map(a)[c] == as_map(b)[c] || one(as_map(a)[c]) == as_map(b)[c]
        &&& one(as_map(a)[c]) == one(as_map(b)[c])
    } else {
        one(as_map(b)[c]) is Missing && !c.contains('.')
    }
}

/// What a `map` that sets the rest of a stage's items gives of one row is what the stage does.
proof fn lemma_rest_row(
    q: Asked,
    t: Tabled,
    s: Stage,
    made: Seq<(Term, Type)>,
    kept: Seq<bool>,
    w: World,
    sets: Seq<(Text, means_as::Term)>,
    keep: Option<means_as::Naming>,
    drop: means_as::Naming,
    rows: opentide_semantics::env::Table,
    i: int,
    here: Scope,
)
    requires
        s.is is Extend,
        all_given(items_of(s)),
        names_plain(items_of(s)),
        forall|k: int| 0 <= k < items_of(s).len() ==> stays_named(#[trigger] items_of(s)[k]),
        t.stored == Map::<Text, Text>::empty(),
        0 <= i < rows.len(),
        fits_row(q, t, rows[i].row),
        covers_items(at_row(q, t, bare_rows(rows), i), on_row(q, t, Seq::empty()), items_of(s)),
        keep is None,
        drop.names.len() == 0,
        drop.like.len() == 0,
        here.row == rows[i].row,
        reads_rest(sets, items_of(s), made, kept),
        all_mean(made, at_row(q, t, bare_rows(rows), i), w, here, items_of(s)),
    ensures
        made_at(q, t, s, bare_rows(rows))(i, bared(mapped(w, sets, keep, drop, rows[i], here))),
        bared(mapped(w, sets, keep, drop, rows[i], here)) matches Ok(more) ==> forall|j: int|
            0 <= j < more.len() ==> fits_row(q, after_stage(q, t, s), #[trigger] more[j]),
{
    let items = items_of(s);
    let of = bare_rows(rows);
    let row = rows[i].row;
    assert(of[i] == row);
    let at = at_row(q, t, of, i);
    let vs = set_fates(w, sets, here);
    let all = rest_fates(row, items, made, kept, vs);
    lemma_rest_fates(at, w, here, items, made, kept, sets);
    assert(items_at(q, t, s, of, i, all)) by {
        assert forall|k: int| 0 <= k < items.len() implies match items[k].gives {
            Gives::Named(_, Some(e)) => meaning::value(at, e)(#[trigger] all[k]),
            Gives::Unnamed(e) => meaning::value(at, e)(all[k]),
            _ => false,
        } by {
            assert(super::extended::is_given(items[k]));
        }
    }
    lemma_between(vs, all, kept, kept.len());
    assert(outcomes::in_order(vs) == each(vs.len(), |k: int| vs[k]));
    assert(outcomes::in_order(all) == each(all.len(), |k: int| all[k]));
    let g = bared(mapped(w, sets, keep, drop, rows[i], here));
    if let Ok(few) = outcomes::in_order(vs) {
        let many = outcomes::in_order(all)->Ok_0;
        let named = Seq::new(items.len(), |k: int| (item_name(items[k]), sets[0].1));
        lemma_row_made(q, t, s, at, row, named, all, many);
        lemma_stays(row, keep, drop);
        let a = set_on(row, sets, keep, drop, few);
        let b = over(row, Seq::new(items.len(), |k: int| (item_name(items[k]), many[k])));
        assert(Seq::new(named.len(), |k: int| (named[k].0, many[k])) =~= Seq::new(
            items.len(),
            |k: int| (item_name(items[k]), many[k]),
        ));
        lemma_beside_all(row, items, made, kept, sets, few, many);
        assert(g->Ok_0 =~= seq![a]);
        assert(item_row(t, s, row, all) == Ok::<Seq<Record>, Stop>(seq![b]));
        assert(fits_row(q, after_stage(q, t, s), b));
        let u = after_stage(q, t, s);
        assert forall|name: Text| #[trigger]
            found(u.columns, name) == Some(Type::Str) && q.names.contains(name) implies as_map(
            a,
        ).contains_key(kept_as(u.stored, name)) && !(one(
            as_map(a)[kept_as(u.stored, name)],
        ) is Missing) by {
            assert(as_map(b).contains_key(kept_as(u.stored, name)));
        }
        assert(fits_row(q, u, a));
    }
    assert(is_made(s, g, item_row(t, s, of[i], all)));
    assert(made_at(q, t, s, of)(i, g)) by {
        assert(items_at(q, t, s, of, i, all) && is_made(s, g, item_row(t, s, of[i], all)));
    }
}

// ------------------------------------------------------------------ the plan
/// A `map` that sets the rest gives what the stage allows, at one place.
proof fn lemma_rest_here(
    q: Asked,
    t: Tabled,
    s: Stage,
    made: Seq<(Term, Type)>,
    kept: Seq<bool>,
    w: World,
    p: means_as::Plan,
    at: Scope,
)
    requires
        s.is is Extend,
        covers_rewrite(q, t, items_of(s)),
        t.stored == Map::<Text, Text>::empty(),
        p matches means_as::Plan::Map { input, set, keep, drop } && {
            &&& gives_so(q, t, w, *input, at.part(0))
            &&& keep is None && drop.names.len() == 0 && drop.like.len() == 0
            &&& reads_rest(set, items_of(s), made, kept)
            &&& table(w, *input, at.part(0)) matches Ok(rows) ==> forall|i: int|
                0 <= i < rows.len() ==> all_mean(
                    made,
                    at_row(q, t, bare_rows(rows), i),
                    w,
                    at.part(9).on(i as nat, (#[trigger] rows[i]).row),
                    items_of(s),
                )
        },
    ensures
        gives_so(q, after_stage(q, t, s), w, p, at),
{
    let u = after_stage(q, t, s);
    lemma_map_each(w, p, at);
    if let means_as::Plan::Map { input, set, keep, drop } = p {
        match table(w, *input, at.part(0)) {
            Err(stop) => {
                lemma_stop_allowed(q, t, s, stop);
            },
            Ok(rows) => {
                let of = bare_rows(rows);
                let f = |i: int|
                    mapped(w, set, keep, drop, rows[i], at.part(9).on(i as nat, rows[i].row));
                let pick = |i: int| bared(f(i));
                let good = |row: Record| fits_row(q, u, row);
                assert forall|i: int| 0 <= i < rows.len() implies made_at(q, t, s, of)(
                    i,
                    #[trigger] pick(i),
                ) && (pick(i) matches Ok(more) ==> forall|j: int|
                    0 <= j < more.len() ==> good(#[trigger] more[j])) by {
                    let here = at.part(9).on(i as nat, rows[i].row);
                    assert(fits_row(q, t, of[i]));
                    assert(covers_items(
                        at_row(q, t, of, i),
                        on_row(q, t, Seq::empty()),
                        items_of(s),
                    ));
                    lemma_rest_row(q, t, s, made, kept, w, set, keep, drop, rows, i, here);
                }
                lemma_bare_each(rows.len(), f, pick, good);
                lemma_rows_allowed(q, t, s, of, pick);
                if let Ok(all) = each_row(of.len(), pick) {
                    assert forall|j: int| 0 <= j < all.len() implies fits_row(
                        q,
                        u,
                        #[trigger] all[j],
                    ) by {
                        assert(good(all[j]));
                    }
                }
            },
        }
    }
}

/// A `map` that sets the rest of the terms that the walk makes of the items.
proof fn lemma_rest(
    k: Kql,
    row0: Row,
    after: Kql,
    row1: Row,
    s: Stage,
    set: Seq<(String, Term)>,
    made: Seq<(Term, Type)>,
    kept: Seq<bool>,
    j: formal::Json,
    r: formal::Json,
    q: Asked,
    t: Tabled,
)
    requires
        s.is is Extend,
        walks_terms(k, row0, after, row1, values_in(items_of(s)), made),
        reads_table(k, row0, q, t),
        had_room(k, after),
        covers_rewrite(q, t, items_of(s)),
        gives(j, k.s.named(), q, t),
        sets_rest(set, items_of(s), made, kept),
        kept.len() == items_of(s).len(),
        is_node(r, "map"@, seq![("input"@, j), ("set"@, each_pair(set))]),
        super::frame::extends(k.s.named(), after.s.named()),
    ensures
        gives(r, after.s.named(), q, after_stage(q, t, s)),
{
    super::staged::lemma_more_named(j, k.s.named(), after.s.named(), q, t);
    reveal(gives);
    let items = items_of(s);
    let more = after_stage(q, t, s);
    let named = after.s.named();
    assert forall|w: World, p: means_as::Plan, at: Scope|
        says_plan(r, p) && runs(q, w, named) && bare(at) implies #[trigger] gives_so(
        q,
        more,
        w,
        p,
        at,
    ) by {
        super::frame::lemma_fewer_plans(k.s.named(), after.s.named(), w);
        lemma_map_read(r, j, set, p);
        if let means_as::Plan::Map { input, set: sets, keep, drop } = p {
            assert(gives_so(q, t, w, *input, at.part(0)));
            lemma_reads_rest(set, items, made, kept, sets);
            if let Ok(rows) = table(w, *input, at.part(0)) {
                let all = bare_rows(rows);
                assert forall|i: int| 0 <= i < rows.len() implies all_mean(
                    made,
                    at_row(q, t, all, i),
                    w,
                    at.part(9).on(i as nat, (#[trigger] rows[i]).row),
                    items,
                ) by {
                    let here = at.part(9).on(i as nat, rows[i].row);
                    assert(all[i] == rows[i].row);
                    assert(fits_row(q, t, all[i]));
                    lemma_asked_at(k, row0, q, t, all, i);
                    let one = at_row(q, t, all, i);
                    assert(asks(one, w, here));
                    assert(covers_items(one, on_row(q, t, Seq::empty()), items));
                    lemma_all_mean(
                        k,
                        row0,
                        after,
                        row1,
                        items,
                        made,
                        one,
                        on_row(q, t, Seq::empty()),
                        w,
                        here,
                    );
                }
            }
            lemma_rest_here(q, t, s, made, kept, w, p, at);
        }
    }
}

// ------------------------------------------------------------------ the step of the walk
/// Whether a table is another with these columns set, and with the types of all of them.
pub(in crate::kql) open spec fn is_rewritten(
    from: Table,
    to: Table,
    set: Seq<(String, Term)>,
    columns: Seq<(String, Type)>,
) -> bool {
    super::extended::is_wider(from, to, set, columns)
}

/// What the lowering of such an `extend` makes is a `map` of the table it had.
pub(in crate::kql) proof fn lemma_rewritten(
    k: Kql,
    from: Table,
    row0: Row,
    after: Kql,
    row1: Row,
    of: Seq<Item>,
    set: Seq<(String, Term)>,
    columns: Seq<(String, Type)>,
    made: Seq<(Term, Type)>,
    kept: Seq<bool>,
    to: Table,
)
    requires
        walks_terms(k, row0, after, row1, values_in(of), made),
        row0.columns@ == from.columns@,
        row0.open == from.open,
        row0.side is None,
        row0.search is None,
        row0.aggregates is None,
        row0.stands is None,
        sets_rest(set, of, made, kept),
        kept.len() == of.len(),
        typed_so(columns, of, made),
        row1 == row0 && from.copies.keeps_none() ==> is_rewritten(from, to, set, columns),
    ensures
        walks_rewrite(k, from, after, to, of),
{
    assert forall|q: Asked, w: World, t: Tabled, s: Stage|
        #![trigger at_work(k, from, q, t), sees(q, w), after_stage(q, t, s)]
        (s.is matches Does::Extend(items) && items@ == of) && at_work(k, from, q, t) && sees(q, w)
            && covers_rewrite(q, t, of) implies carries(
        k,
        from,
        after,
        to,
        q,
        t,
        after_stage(q, t, s),
    ) by {
        assert(items_of(s) == of);
        super::sourced::lemma_at_hand(k, q);
        assert(reads_table(k, row0, q, t));
        lemma_rewrite_goes_on(k, row0, after, row1, s, made, q, w, t);
        let u = after_stage(q, t, s);
        lemma_taken(q, t, s);
        if had_room(k, after) {
            lemma_named_so(q, t, s, t.columns, of.len());
            let more = columns_typed(made_names(t.columns, s), item_types(q, t, s, of.len()));
            assert(known(columns) =~= more) by {
                assert forall|i: int| 0 <= i < of.len() implies known(columns)[i]
                    == #[trigger] more[i] by {
                    assert(columns[i].0@ == item_name(of[i]) && columns[i].1 == made[i].1);
                }
            }
            super::staged::lemma_at_work_on(k, after, from, q, t);
            assert(at_work(after, to, q, u));
            if stands(k, from, q, t) {
                lemma_rest(
                    k,
                    row0,
                    after,
                    row1,
                    s,
                    set,
                    made,
                    kept,
                    from.plan.formal(),
                    to.plan.formal(),
                    q,
                    t,
                );
            }
        }
    }
}

/// The walk of the items goes on, whatever rows there are, and gives each its type.
proof fn lemma_rewrite_goes_on(
    k: Kql,
    row0: Row,
    after: Kql,
    row1: Row,
    s: Stage,
    made: Seq<(Term, Type)>,
    q: Asked,
    w: World,
    t: Tabled,
)
    requires
        walks_terms(k, row0, after, row1, values_in(items_of(s)), made),
        reads_table(k, row0, q, t),
        covers_rewrite(q, t, items_of(s)),
        sees(q, w),
        all_apart(k.s.named()),
    ensures
        goes_with(unbound(q), k, after),
        row1 == row0,
        had_room(k, after) ==> forall|n: int|
            0 <= n < made.len() ==> (#[trigger] made[n]).1 == type_of(
                on_row(q, t, Seq::empty()),
                item_value(items_of(s)[n]),
            ),
{
    let items = items_of(s);
    let shape = on_row(q, t, Seq::empty());
    let rows = choose|rows: Seq<Record>|
        rows.len() > 0 && all_fit(q, t, rows) && #[trigger] covers_items(
            at_row(q, t, rows, 0),
            shape,
            items,
        );
    let one = at_row(q, t, rows, 0);
    lemma_asked_at(k, row0, q, t, rows, 0);
    let here = Scope {
        row: one.row,
        of: Map::empty(),
        params: Map::empty(),
        elements: Map::empty(),
        site: opentide_semantics::env::Site { run: arbitrary(), way: Seq::empty() },
    };
    assert(asks(one, w, here));
    lemma_all_mean(k, row0, after, row1, items, made, one, shape, w, here);
    let v = super::frame::lemma_run_with(q, w, after.s.named());
    assert(asks(one, v, here));
    lemma_all_mean(k, row0, after, row1, items, made, one, shape, v, here);
    if had_room(k, after) {
        assert forall|n: int| 0 <= n < made.len() implies (#[trigger] made[n]).1 == type_of(
            shape,
            item_value(items[n]),
        ) by {
            assert(means_term(made[n], one, v, here, item_value(items[n])));
        }
    }
}

// ------------------------------------------------------------------ that it covers something
/// `extend a = a` of a number is covered, over any table with no `string` column of which the
/// query asks: what is asked of the items is not more than can be.
proof fn check_a_column_given_to_itself_is_covered(q: Asked, t: Tabled, it: Item, e: Expr)
    requires
        it.gives matches Gives::Named(name, Some(value)) && value == e && doubled(name@) == name@
            && !name@.contains('.') && found(t.columns, name@) == Some(Type::Long) && (e.says matches
            Says::Name(one) && one.text@ == name@),
        q.group is None,
        forall|c: Text| #[trigger] found(t.columns, c) != Some(Type::Str) || !q.names.contains(c),
    ensures
        covers_rewrite(q, t, seq![it]),
        !super::extended::all_new(seq![it]),
{
    let of = seq![it];
    let shape = on_row(q, t, Seq::empty());
    assert forall|rows: Seq<Record>, i: int| 0 <= i < rows.len() implies #[trigger] covers_items(
        at_row(q, t, rows, i),
        shape,
        of,
    ) by {
        let here = at_row(q, t, rows, i);
        assert(item_value(it) == e);
        assert(covered(here, e));
        assert(type_of(here, e) == Type::Long && type_of(shape, e) == Type::Long);
    }
    let rows: Seq<Record> = seq![Seq::empty()];
    assert(all_fit(q, t, rows)) by {
        assert forall|i: int| 0 <= i < rows.len() implies fits_row(q, t, #[trigger] rows[i]) by {
            assert(rows[i] =~= Seq::empty());
        }
    }
    assert(covers_items(at_row(q, t, rows, 0), shape, of));
    assert(!super::extended::is_new(of[0]));
}

} // verus!
