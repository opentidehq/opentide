//! The name of the column of an `mv-expand`'s numbers (#6000): the one that the query writes,
//! or the first of it with a number after it that no column has ([`index_name`]). The lowering
//! finds it before it makes the stage, and the proofs of the stage are said of the expand that
//! has it: one that is placed already, which placing it again leaves as it is. What the meaning
//! says of it is what it says of the expand as the query writes it ([`lemma_walks_placed`]).
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: pending #5243
use opentide_semantics::env::{Fate, Stop};
use opentide_semantics::meaning::World;
use opentide_semantics::value::{Record, Text, Value};
use vstd::prelude::*;

use super::Kql;
use super::beside::{lemma_found_has, lemma_numbered_plain, lemma_some_free, plain_name};
use super::computed::hides_as;
use super::computed::{all_hidden, are_computed, covers_computed, is_computed, reads_hidden};
use super::computed_plan::{
    computed_values, is_listed, lemma_computed_stage, lemma_listed_columns, sets_lists,
};
use super::extended::lemma_found_set;
use super::frame::walks_terms;
use super::kept::{are_kept, covers_kept, is_kept, lemma_kept};
use super::meaning::tables::expanded::{
    expand_at, expand_rows, expanded, expands, expansion, index_name, list_values, listed_columns,
    names_once, placed, text_named,
};
use super::meaning::tables::on_row;
use super::meaning::tables::rows::{has_column, number_text};
use super::meaning::tables::shapes::shape_step;
use super::meaning::{Asked, Tabled, found, value};
use super::scalar::Row;
use super::spread::{
    are_lists, are_pairs, are_plain_lists, asked_as, covers_expand, is_spread, lemma_columns,
    lemma_spread, makes, name_of, none_cast, spread_columns,
};
use super::staged::{
    after_stage, at_work, carries, covers_stage, hides_told, numbers_on, sees, walks_stage,
};
use super::tree::{Does, Expand, Gives, Says, Stage};
use super::types::{Table, Type};
use crate::esql::value::doubled;
use crate::form::Term;
use opentide_semantics::json as formal;

verus! {

/// The expand with its number under the name that is free among these columns, which are the
/// table's once every list is set.
pub(in crate::kql) open spec fn resolved(columns: Seq<(Text, Type)>, x: Expand) -> Expand {
    match x.index {
        Some(index) => Expand { index: Some(text_named(index_name(columns, index@))), ..x },
        None => x,
    }
}

/// No column has the name.
pub(in crate::kql) proof fn lemma_index_free(columns: Seq<(Text, Type)>, index: Text)
    ensures
        !has_column(columns, index_name(columns, index)),
{
    if has_column(columns, index) {
        lemma_some_free(columns, index, 1);
    }
}

/// With a name that the lowering found, the expand has that name, which no column has, and
/// placing it again leaves it so.
pub(in crate::kql) proof fn lemma_resolved(
    columns: Seq<(Text, Type)>,
    x: Expand,
    name: Option<String>,
)
    requires
        x.index is Some == name is Some,
        name matches Some(n) ==> n@ == index_name(columns, x.index->0@),
    ensures
        resolved(columns, x).index is Some == x.index is Some,
        resolved(columns, x).index matches Some(index) ==> index@ == name->0@ && !has_column(
            columns,
            index@,
        ),
        resolved(columns, resolved(columns, x)) == resolved(columns, x),
{
    if let Some(index) = x.index {
        let said = name->0;
        // Some `String` says it, so the one that `text_named` chooses does.
        assert(said@ == index_name(columns, index@));
        lemma_index_free(columns, index@);
    }
}

/// The lists' columns are the same whatever the expand says of its number.
proof fn lemma_listed_alone(t: Tabled, u: Tabled, x: Expand, y: Expand, k: nat)
    requires
        t.columns == u.columns,
        x.lists == y.lists,
    ensures
        listed_columns(t, x, k) == listed_columns(u, y, k),
    decreases k,
{
    if 0 < k <= x.lists@.len() {
        lemma_listed_alone(t, u, x, y, (k - 1) as nat);
    }
}

/// Where the lists, each under a name of its own, make these columns of the tables that have
/// those of `from`, the meaning
/// places the expand as [`resolved`] does, and leaves the one that it then is.
pub(in crate::kql) proof fn lemma_placed(
    from: Seq<(Text, Type)>,
    columns: Seq<(Text, Type)>,
    x: Expand,
    name: Option<String>,
)
    requires
        names_once(from, x),
        x.index is Some == name is Some,
        name matches Some(n) ==> n@ == index_name(columns, x.index->0@),
        forall|t: Tabled|
            t.columns == from ==> #[trigger] listed_columns(t, x, x.lists@.len()) == columns,
    ensures
        forall|t: Tabled|
            t.columns == from ==> #[trigger] placed(t, x, true) == resolved(columns, x),
        forall|t: Tabled|
            t.columns == from ==> #[trigger] placed(t, resolved(columns, x), true) == resolved(
                columns,
                x,
            ),
{
    let z = resolved(columns, x);
    lemma_resolved(columns, x, name);
    assert(names_once(from, z)) by {
        reveal(names_once);
        assert(z.lists == x.lists);
    }
    assert forall|t: Tabled| t.columns == from implies #[trigger] placed(t, x, true) == z by {
        assert(listed_columns(t, x, x.lists@.len()) == columns);
    }
    assert forall|t: Tabled| t.columns == from implies #[trigger] placed(t, z, true) == z by {
        lemma_listed_alone(t, t, x, z, x.lists@.len());
        assert(listed_columns(t, x, x.lists@.len()) == columns);
    }
}

/// What a row's lists may come to is what they may of a stage with the same lists.
proof fn lemma_same_lists_come(
    q: Asked,
    t: Tabled,
    s: Stage,
    there: Stage,
    x: Expand,
    y: Expand,
    row: Record,
    vs: Seq<Fate<Value>>,
)
    requires
        s.is == Does::Expand(x),
        there.is == Does::Expand(y),
        y.lists == x.lists,
        list_values(q, t, s, row, vs),
    ensures
        list_values(q, t, there, row, vs),
{
    assert(vs.len() == x.lists@.len());
    // Each list has an expression, as the premise says at `vs[k]` of each: said on its own,
    // since the goal names `vs[k]` only where that is known.
    assert forall|k: int| 0 <= k < y.lists@.len() implies match (#[trigger] y.lists@[k]).0.gives {
        Gives::Named(_, Some(_)) | Gives::Unnamed(_) => true,
        _ => false,
    } by {
        assert(y.lists@[k] == x.lists@[k]);
        let one = vs[k];
        assert(one is Ok || one is Err);
    }
    assert forall|k: int| 0 <= k < y.lists@.len() implies match y.lists@[k].0.gives {
        Gives::Named(_, Some(e)) => value(on_row(q, t, row), e)(#[trigger] vs[k]),
        Gives::Unnamed(e) => value(on_row(q, t, row), e)(#[trigger] vs[k]),
        _ => false,
    } by {
        assert(y.lists@[k] == x.lists@[k]);
    }
}

/// A row expands to the same in a stage whose expand is placed.
proof fn lemma_same_expands(
    q: Asked,
    t: Tabled,
    s: Stage,
    there: Stage,
    x: Expand,
    z: Expand,
    row: Record,
    g: Fate<Seq<Record>>,
)
    requires
        s.is == Does::Expand(x),
        there.is == Does::Expand(z),
        z.lists == x.lists,
        placed(t, x, true) == z,
        placed(t, z, true) == z,
    ensures
        expands(q, t, there, row, g) == expands(q, t, s, row, g),
{
    if expands(q, t, s, row, g) {
        let (vs, cs) = choose|vs: Seq<Fate<Value>>, cs: Seq<Seq<Fate<Value>>>|
            list_values(q, t, s, row, vs) && #[trigger] expansion(q, t, z, row, vs, cs, g);
        lemma_same_lists_come(q, t, s, there, x, z, row, vs);
        assert(list_values(q, t, there, row, vs) && expansion(q, t, z, row, vs, cs, g));
    }
    if expands(q, t, there, row, g) {
        let (vs, cs) = choose|vs: Seq<Fate<Value>>, cs: Seq<Seq<Fate<Value>>>|
            list_values(q, t, there, row, vs) && #[trigger] expansion(q, t, z, row, vs, cs, g);
        lemma_same_lists_come(q, t, there, s, z, x, row, vs);
        assert(list_values(q, t, s, row, vs) && expansion(q, t, z, row, vs, cs, g));
    }
}

/// A stage whose expand is placed has the meaning of the one that the query writes.
proof fn lemma_same_meaning(q: Asked, t: Tabled, s: Stage, x: Expand, z: Expand)
    requires
        s.is == Does::Expand(x),
        z == (Expand { index: z.index, ..x }),
        placed(t, x, true) == z,
        placed(t, z, true) == z,
    ensures
        after_stage(q, t, Stage { is: Does::Expand(z), ..s }) == after_stage(q, t, s),
{
    let there = Stage { is: Does::Expand(z), ..s };
    assert forall|rows: Seq<Record>| #[trigger]
        expand_rows(q, t, there)(rows) == expand_rows(q, t, s)(rows) by {
        let (a, b) = (expand_at(q, t, there, rows), expand_at(q, t, s, rows));
        assert forall|i: int, g: Fate<Seq<Record>>| #[trigger] a(i, g) == b(i, g) by {
            lemma_same_expands(q, t, s, there, x, z, rows[i], g);
        }
        assert(a =~= b);
    }
    assert(expand_rows(q, t, there) =~= expand_rows(q, t, s));
    lemma_listed_alone(t, t, x, z, x.lists@.len());
    assert(expanded(q, t, there).may =~= expanded(q, t, s).may);
    assert(expanded(q, t, there) == expanded(q, t, s));
    assert(shape_step(q, t, there) == shape_step(q, t, s));
}

/// Whether the number of `z` has the name that `x` writes, or that one with a number after it.
pub(in crate::kql) open spec fn numbers_from(x: Expand, z: Expand) -> bool {
    z.index matches Some(index) ==> x.index is Some && numbers_on(x.index->0@, index@)
}

/// So it has in the expand that the lowering places.
proof fn lemma_numbers_from(columns: Seq<(Text, Type)>, x: Expand, name: Option<String>)
    requires
        x.index is Some == name is Some,
        name matches Some(n) ==> n@ == index_name(columns, x.index->0@),
    ensures
        numbers_from(x, resolved(columns, x)),
{
    lemma_resolved(columns, x, name);
    if let Some(index) = x.index {
        if has_column(columns, index@) {
            let n = lemma_some_free(columns, index@, 1);
            opentide_core::duration::lemma_decimal_text(n);
            let (all, digits) = (index@ + number_text(n), number_text(n));
            assert(index@.is_prefix_of(all)) by {
                assert(all.take(index@.len() as int) =~= index@);
            }
            assert forall|i: int| index@.len() <= i < all.len() implies '0' <= #[trigger] all[i]
                <= '9' by {
                assert(all[i] == digits[i - index@.len()]);
            }
        }
    }
}

/// The proof covers such a stage where it covers the one that the query writes.
proof fn lemma_same_coverage(q: Asked, t: Tabled, s: Stage, x: Expand, z: Expand)
    requires
        s.is == Does::Expand(x),
        z.lists == x.lists,
        placed(t, x, true) == z,
        placed(t, z, true) == z,
        numbers_from(x, z),
        covers_stage(q, t, s),
    ensures
        covers_stage(q, t, Stage { is: Does::Expand(z), ..s }),
{
    // Only which of them is asked of what matters here, not what either says.
    hide(covers_expand);
    hide(covers_kept);
    hide(covers_computed);
    let there = Stage { is: Does::Expand(z), ..s };
    assert(there.is == Does::Expand(z));
    let covered = (covers_expand(q, t, z) && none_cast(z)) || covers_kept(q, t, z)
        || covers_computed(q, t, z);
    assert(names_once(t.columns, z) == names_once(t.columns, x)) by {
        reveal(names_once);
    }
    assert(names_once(t.columns, x) && covered && !hides_told(q.told, t.open, x));
    assert(!hides_told(q.told, t.open, z)) by {
        if hides_told(q.told, t.open, z) {
            let (of, index) = (x.index->0@, z.index->0@);
            let name = choose|name: Text| #[trigger]
                q.told.contains(name) && numbers_on(index, name);
            assert forall|i: int| of.len() <= i < name.len() implies '0' <= #[trigger] name[i]
                <= '9' by {
                if i < index.len() {
                    assert(name[i] == index[i]);
                }
            }
            assert forall|i: int| 0 <= i < of.len() implies of[i] == name[i] by {
                assert(of[i] == index[i] && index[i] == name[i]);
            }
            assert(of.is_prefix_of(name));
            assert(q.told.contains(name) && numbers_on(of, name));
        }
    }
}

/// What the walk of the placed expand promises, that of the stage does.
pub(in crate::kql) proof fn lemma_walks_placed(
    k: Kql,
    from: Table,
    after: Kql,
    to: Table,
    s: Stage,
    x: Expand,
    z: Expand,
)
    requires
        s.is matches Does::Expand(of) && of == x,
        z == (Expand { index: z.index, ..x }),
        forall|t: Tabled|
            t.columns == super::frame::known(from.columns@) ==> #[trigger] placed(t, x, true) == z,
        forall|t: Tabled|
            t.columns == super::frame::known(from.columns@) ==> #[trigger] placed(t, z, true) == z,
        numbers_from(x, z),
        walks_stage(k, from, after, to, Stage { is: Does::Expand(z), ..s }),
    ensures
        walks_stage(k, from, after, to, s),
{
    let there = Stage { is: Does::Expand(z), ..s };
    assert forall|q: Asked, w: World, t: Tabled|
        #![trigger at_work(k, from, q, t), sees(q, w)]
        at_work(k, from, q, t) && sees(q, w) && covers_stage(q, t, s) implies carries(
        k,
        from,
        after,
        to,
        q,
        t,
        after_stage(q, t, s),
    ) by {
        assert(placed(t, x, true) == z && placed(t, z, true) == z);
        lemma_same_meaning(q, t, s, x, z);
        lemma_same_coverage(q, t, s, x, z);
        assert(covers_stage(q, t, there));
    }
}

/// Once the lists are set, the columns are the table's and the lists' names, each of which a
/// pair has second.
pub(in crate::kql) proof fn lemma_spread_names(
    columns: Seq<(Text, Type)>,
    x: Expand,
    pairs: Seq<(String, String)>,
)
    requires
        are_pairs(pairs, x),
    ensures
        spread_columns(columns, x, x.lists@.len()).len() <= columns.len() + pairs.len(),
        forall|name: Text| #[trigger]
            has_column(spread_columns(columns, x, x.lists@.len()), name) <==> has_column(
                columns,
                name,
            ) || exists|k: int| 0 <= k < pairs.len() && (#[trigger] pairs[k]).1@ == name,
{
    let n = x.lists@.len();
    assert forall|name: Text| #[trigger]
        has_column(spread_columns(columns, x, n), name) <==> has_column(columns, name) || exists|
            k: int,
        |
            0 <= k < pairs.len() && (#[trigger] pairs[k]).1@ == name by {
        lemma_some_names(columns, x, n, name);
        if exists|k: int| 0 <= k < n && name_of((#[trigger] x.lists@[k]).0) == name {
            let k = choose|k: int| 0 <= k < n && name_of((#[trigger] x.lists@[k]).0) == name;
            assert(makes(pairs[k], x.lists@[k].0));
        }
        if exists|k: int| 0 <= k < pairs.len() && (#[trigger] pairs[k]).1@ == name {
            let k = choose|k: int| 0 <= k < pairs.len() && (#[trigger] pairs[k]).1@ == name;
            assert(makes(pairs[k], x.lists@[k].0));
        }
    }
    lemma_some_names(columns, x, n, Seq::empty());
}

/// The same of the first `n` lists.
proof fn lemma_some_names(columns: Seq<(Text, Type)>, x: Expand, n: nat, name: Text)
    requires
        n <= x.lists@.len(),
    ensures
        spread_columns(columns, x, n).len() <= columns.len() + n,
        has_column(spread_columns(columns, x, n), name) <==> has_column(columns, name) || exists|
            k: int,
        |
            0 <= k < n && name_of((#[trigger] x.lists@[k]).0) == name,
    decreases n,
{
    if n > 0 {
        let m = (n - 1) as nat;
        lemma_some_names(columns, x, m, name);
        let before = spread_columns(columns, x, m);
        let (set, ty) = (name_of(x.lists@[m as int].0), asked_as(x.lists@[m as int].1));
        lemma_found_set(before, set, ty, name);
        lemma_found_has(before, name);
        lemma_found_has(spread_columns(columns, x, n), name);
        if set == name {
            assert(name_of(x.lists@[m as int].0) == name);
        }
    }
}

/// [`lemma_spread`] for lists that are columns of the table, with the name that the lowering
/// found for the number.
pub(in crate::kql) proof fn lemma_spread_placed(
    k: Kql,
    from: Table,
    to: Table,
    x: Expand,
    s: Stage,
    name: Option<String>,
)
    requires
        s.is matches Does::Expand(of) && of == x,
        are_plain_lists(super::frame::known(from.columns@), x),
        x.index is Some == name is Some,
        name matches Some(n) ==> n@ == index_name(
            spread_columns(super::frame::known(from.columns@), x, x.lists@.len()),
            x.index->0@,
        ),
        from.copies.keeps_none() && from.order@.len() == 0 ==> is_spread(
            from,
            to,
            resolved(spread_columns(super::frame::known(from.columns@), x, x.lists@.len()), x),
            k.s.follows().says().rows,
        ),
    ensures
        walks_stage(k, from, k, to, s),
{
    let known = super::frame::known(from.columns@);
    let columns = spread_columns(known, x, x.lists@.len());
    let z = resolved(columns, x);
    assert forall|t: Tabled| t.columns == known implies #[trigger] listed_columns(
        t,
        x,
        x.lists@.len(),
    ) == columns by {
        lemma_columns(t, x, x.lists@.len());
    }
    super::spread::lemma_lists_once(known, known, x);
    lemma_placed(known, columns, x, name);
    assert(are_plain_lists(known, z));
    lemma_spread(k, from, to, z, Stage { is: Does::Expand(z), ..s });
    lemma_numbers_from(columns, x, name);
    lemma_walks_placed(k, from, k, to, s, x, z);
}

/// [`lemma_kept`] for lists that are columns of the table, with the name that the lowering
/// found for the number.
pub(in crate::kql) proof fn lemma_kept_placed(
    k: Kql,
    from: Table,
    to: Table,
    x: Expand,
    s: Stage,
    name: Option<String>,
)
    requires
        s.is matches Does::Expand(of) && of == x,
        are_kept(super::frame::known(from.columns@), x),
        x.index is Some == name is Some,
        name matches Some(n) ==> n@ == index_name(
            spread_columns(super::frame::known(from.columns@), x, x.lists@.len()),
            x.index->0@,
        ),
        from.copies.keeps_none() && from.order@.len() == 0 ==> is_kept(
            from,
            to,
            resolved(spread_columns(super::frame::known(from.columns@), x, x.lists@.len()), x),
            k.s.follows().says().rows,
        ),
    ensures
        walks_stage(k, from, k, to, s),
{
    let known = super::frame::known(from.columns@);
    let columns = spread_columns(known, x, x.lists@.len());
    let z = resolved(columns, x);
    assert forall|t: Tabled| t.columns == known implies #[trigger] listed_columns(
        t,
        x,
        x.lists@.len(),
    ) == columns by {
        lemma_columns(t, x, x.lists@.len());
    }
    super::spread::lemma_lists_once(known, known, x);
    lemma_placed(known, columns, x, name);
    assert(are_kept(known, z)) by {
        assert(z.lists == x.lists && z.later == x.later);
        assert forall|i: int| #![auto] hides_as(z, i) == hides_as(x, i) by {}
        super::spread::lemma_same_lists(known, x, z, x.lists@.len());
    }
    lemma_kept(k, from, to, z, Stage { is: Does::Expand(z), ..s });
    lemma_numbers_from(columns, x, name);
    lemma_walks_placed(k, from, k, to, s, x, z);
}

/// [`lemma_computed_stage`] with the name that the lowering found for the number: `y` is the
/// stage over the lists' columns, before it has that name.
pub(in crate::kql) proof fn lemma_computed_placed(
    k: Kql,
    from: Table,
    row0: Row,
    after: Kql,
    row1: Row,
    to: Table,
    s: Stage,
    x: Expand,
    y: Expand,
    set: Seq<(String, Term)>,
    made: Seq<(Term, Type)>,
    gone: Seq<String>,
    first: formal::Json,
    second: formal::Json,
    name: Option<String>,
)
    requires
        s.is matches Does::Expand(of) && of == x,
        are_computed(super::frame::known(from.columns@), x),
        walks_terms(k, row0, after, row1, computed_values(x), made),
        row0.columns@ == from.columns@,
        row0.open == from.open,
        row0.side is None,
        row0.search is None,
        row0.aggregates is None,
        row0.stands is None,
        sets_lists(set, x, made, x.lists@.len()),
        reads_hidden(x, y),
        x.index is Some == name is Some,
        name matches Some(n) ==> n@ == index_name(
            spread_columns(super::frame::known(from.columns@), y, x.lists@.len()),
            x.index->0@,
        ),
        from.copies.keeps_none() && from.order@.len() == 0 ==> is_listed(
            from,
            to,
            x,
            resolved(spread_columns(super::frame::known(from.columns@), y, x.lists@.len()), y),
            set,
            gone,
            first,
            second,
            after.s.follows().says().rows,
        ),
    ensures
        walks_stage(k, from, after, to, s),
{
    let known = super::frame::known(from.columns@);
    let columns = spread_columns(known, y, x.lists@.len());
    let z = resolved(columns, x);
    let w = resolved(columns, y);
    assert forall|t: Tabled| t.columns == known implies #[trigger] listed_columns(
        t,
        x,
        x.lists@.len(),
    ) == columns by {
        lemma_listed_columns(t, x, y, x.lists@.len());
    }
    super::computed::lemma_computed_once(known, known, x);
    lemma_placed(known, columns, x, name);
    assert(reads_hidden(z, w));
    assert(computed_values(z) =~= computed_values(x));
    assert(all_hidden(z) =~= all_hidden(x));
    assert(sets_lists(set, z, made, z.lists@.len()));
    assert(are_computed(known, z)) by {
        assert forall|i: int| 0 <= i < z.lists@.len() implies is_computed(
            known,
            #[trigger] z.lists@[i],
        ) by {
            assert(is_computed(known, x.lists@[i]));
        }
    }
    lemma_computed_stage(
        k,
        from,
        row0,
        after,
        row1,
        to,
        Stage { is: Does::Expand(z), ..s },
        z,
        w,
        set,
        made,
        gone,
        first,
        second,
    );
    lemma_numbers_from(columns, x, name);
    lemma_walks_placed(k, from, after, to, s, x, z);
}

// ------------------------------------------------------------------ that it covers something
/// A `dynamic` column by its name, with a number under the name of a column that the table has,
/// is covered: as its plain name with the first free number after it.
proof fn check_a_taken_index_is_covered(
    q: Asked,
    t: Tabled,
    x: Expand,
    name: Text,
    index: Text,
    said: String,
)
    requires
        !x.copied && !x.as_arrays && x.limit is None,
        x.lists@.len() == 1 && x.lists@[0].1 is None,
        x.lists@[0].0.gives matches Gives::Unnamed(e) && e.says matches Says::Name(n)
            && n.stands is Nothing && n.text@ == name,
        found(t.columns, name) == Some(Type::Dyn),
        doubled(name) == name,
        x.index matches Some(i) && i@ == index,
        has_column(t.columns, index),
        plain_name(index),
        said@ == index_name(listed_columns(t, x, 1), index),
    ensures
        placed(t, x, true).index matches Some(i) && i@ != index,
        covers_expand(q, t, placed(t, x, true)),
{
    assert(super::spread::is_list(t.columns, x.lists@[0]));
    assert(are_lists(t.columns, x));
    super::spread::lemma_lists_once(t.columns, t.columns, x);
    lemma_columns(t, x, 1);
    let columns = spread_columns(t.columns, x, 1);
    assert(spread_columns(t.columns, x, 0) == t.columns);
    lemma_found_set(t.columns, name, Type::Dyn, index);
    lemma_found_has(t.columns, index);
    lemma_found_has(columns, index);
    assert(has_column(columns, index));
    lemma_resolved(columns, x, Some(said));
    let z = placed(t, x, true);
    assert(z == resolved(columns, x));
    let n = lemma_some_free(columns, index, 1);
    assert(said@ == index + number_text(n));
    lemma_numbered_plain(index, n);
    lemma_found_has(t.columns, said@);
    lemma_found_has(columns, said@);
    lemma_found_set(t.columns, name, Type::Dyn, said@);
    lemma_found_has(columns, name);
    lemma_found_set(t.columns, name, Type::Dyn, name);
    assert(has_column(columns, name));
    assert(super::spread::is_list(t.columns, z.lists@[0]));
    assert(are_lists(t.columns, z));
}

} // verus!
