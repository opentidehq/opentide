//! The columns of a group's result: their names and what each is read from.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_exabeam::statements::{Selected, Shows};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{ascii_lower, decimal};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{column, one};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::column::Shown;
#[cfg(verus_keep_ghost)]
use super::given::known_by;
#[cfg(verus_keep_ghost)]
use super::grouped_keys::joined;
#[cfg(verus_keep_ghost)]
use super::grouped_told::*;
#[cfg(verus_keep_ghost)]
use super::meaning::{Asked, Named, field_of, lower, starts};
#[cfg(verus_keep_ghost)]
use super::results::{self};
#[cfg(verus_keep_ghost)]
use super::select::Listed;
#[cfg(verus_keep_ghost)]
use super::select_node_told::lemma_starts_hidden;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use crate::form::{Agg, Aggregate};
#[cfg(verus_keep_ghost)]
use crate::made::nodes::aggregate_json;
#[cfg(verus_keep_ghost)]
use crate::made::{Reads as _, dressed, each};

verus! {

// ---- The columns of the result
/// What names are asked of: what the lowering has of them.
pub open spec fn asked_shown(shown: Shown) -> Asked {
    results::asked_names(known_by(shown, None, None))
}

/// What the lowering calls a column: its name, or one of its own.
pub open spec fn made_name(q: Asked, columns: Seq<Selected>, i: int) -> Seq<char> {
    match results::name_of(q, columns, i) {
        Some(name) => name,
        None => seq!['$', 'f'] + decimal(i as nat),
    }
}

/// Whether a key has a name that begins, in any case, as that of a column that no
/// page names does.
pub open spec fn has_column_name(keys: Seq<Named>) -> bool {
    exists|j: int| 0 <= j < keys.len() && starts(lower((#[trigger] keys[j]).name), "$f"@)
}

/// What the group calls a function of rows: as the column, or, where no page names that
/// one and a key has such a name, followed by the names of all keys, so that it is none
/// of them.
pub open spec fn counted_name(q: Asked, keys: Seq<Named>, columns: Seq<Selected>, i: int) -> Seq<
    char,
> {
    let name = made_name(q, columns, i);
    if starts(name, "$"@) && has_column_name(keys) {
        name + joined(keys, keys.len() as int)
    } else {
        name
    }
}

/// Whether the functions of rows have a name of the module's own only where no page
/// names them.
pub open spec fn are_counted(counted: Seq<Seq<char>>) -> bool {
    forall|n: int|
        0 <= n < counted.len() && starts(#[trigger] counted[n], "$"@) ==> starts(counted[n], "$f"@)
}

/// The names of the keys, one after the other, are at least as long as each.
pub proof fn lemma_joined_long(keys: Seq<Named>, n: int, j: int)
    requires
        0 <= j < n <= keys.len(),
    ensures
        joined(keys, n).len() >= keys[j].name.len(),
    decreases n,
{
    if j < n - 1 {
        lemma_joined_long(keys, n - 1, j);
    }
}

/// A function of rows that no page names has a name of the module's own, which no key
/// has in any case.
pub proof fn lemma_own_counted(q: Asked, keys: Seq<Named>, columns: Seq<Selected>, i: int)
    requires
        results::name_of(q, columns, i) is None,
    ensures
        starts(counted_name(q, keys, columns, i), "$f"@),
        starts(counted_name(q, keys, columns, i), "$"@),
        results::hidden(counted_name(q, keys, columns, i)),
        forall|j: int|
            0 <= j < keys.len() ==> lower((#[trigger] keys[j]).name) != lower(
                counted_name(q, keys, columns, i),
            ),
{
    reveal_strlit("$");
    reveal_strlit("$f");
    let bare = seq!['$', 'f'] + decimal(i as nat);
    let name = counted_name(q, keys, columns, i);
    assert(made_name(q, columns, i) == bare);
    assert(bare.take(2) =~= "$f"@);
    assert(bare.take(1) =~= "$"@);
    assert(name.take(2) =~= "$f"@);
    assert(name.take(1) =~= "$"@);
    lemma_starts_hidden(name);
    assert(lower(name).take(2) =~= "$f"@) by {
        assert(lower(name)[0] == ascii_lower(name[0]));
        assert(lower(name)[1] == ascii_lower(name[1]));
        assert(name.take(2)[0] == name[0] && name.take(2)[1] == name[1]);
    }
    assert forall|j: int| 0 <= j < keys.len() implies lower((#[trigger] keys[j]).name) != lower(
        name,
    ) by {
        if has_column_name(keys) {
            lemma_joined_long(keys, keys.len() as int, j);
            assert(lower(keys[j].name).len() == keys[j].name.len());
            assert(lower(name).len() == name.len());
        }
    }
}

/// The columns before the `n`th that are functions of rows.
pub open spec fn agg_places(columns: Seq<Selected>, n: int) -> Seq<int>
    decreases n,
{
    if n <= 0 {
        Seq::empty()
    } else if columns[n - 1].shows is Aggregate {
        agg_places(columns, n - 1).push(n - 1)
    } else {
        agg_places(columns, n - 1)
    }
}

/// Whether an aggregate is the one that a column writes, under this name.
pub open spec fn is_made_agg(
    q: Asked,
    column: Selected,
    name: Seq<char>,
    made: formal::Json,
) -> bool {
    column.shows matches Shows::Aggregate(function, field) && exists|agg: Agg| #[trigger]
        dressed(made, aggregate_json(name, agg)) && is_aggregate(
            agg,
            function,
            match field {
                Some(field) => Some(field_of(q, field@)),
                None => None,
            },
        )
}

/// Whether each column that is no function of rows reads one of the keys.
pub open spec fn all_keys(q: Asked, keys: Seq<Named>, columns: Seq<Selected>) -> bool {
    forall|c: int|
        0 <= c < columns.len() && !((#[trigger] columns[c]).shows is Aggregate) ==> (columns[c].shows
            is Field || !(columns[c].shows is Star) && columns[c].alias is Some) && results::is_among(
            keys,
            results::read_by(q, columns[c]),
        )
}

/// Whether a column of the result of the group is the `c`th, the first of its name,
/// read from the group.
pub open spec fn is_from(
    q: Asked,
    keys: Seq<Named>,
    columns: Seq<Selected>,
    c: int,
    name: Seq<char>,
    from: Named,
) -> bool {
    &&& 0 <= c < columns.len()
    &&& !(columns[c].shows is Aggregate)
    &&& name == made_name(q, columns, c)
    &&& read_of_group(keys, results::read_by(q, columns[c]), from)
    &&& forall|other: int|
        0 <= other < c && !((#[trigger] columns[other]).shows is Aggregate) ==> lower(
            made_name(q, columns, other),
        ) != lower(name)
}

/// The columns of a list, each as its name and what it reads.
pub open spec fn listed_names(out: Seq<Listed>) -> Seq<(Seq<char>, Named)> {
    out.map_values(|one: Listed| (one.name@, one.from.means()))
}

/// Whether no two of some columns of a result have one name, in any case.
pub open spec fn names_apart(out: Seq<(Seq<char>, Named)>) -> bool {
    forall|a: int, b: int|
        0 <= a < b < out.len() ==> lower((#[trigger] out[a]).0) != lower((#[trigger] out[b]).0)
}

/// Whether one of the first `n` columns of a `SELECT` is read from the group as this
/// column.
pub open spec fn has_source(
    q: Asked,
    keys: Seq<Named>,
    columns: Seq<Selected>,
    n: int,
    name: Seq<char>,
    from: Named,
) -> bool {
    exists|c: int| c < n && #[trigger] is_from(q, keys, columns, c, name, from)
}

/// Whether these are the columns of the result that the first `n` of a `SELECT` give,
/// but for functions of rows.
pub open spec fn is_listed(
    q: Asked,
    keys: Seq<Named>,
    columns: Seq<Selected>,
    n: int,
    out: Seq<(Seq<char>, Named)>,
) -> bool {
    &&& forall|e: int|
        0 <= e < out.len() ==> has_source(
            q,
            keys,
            columns,
            n,
            (#[trigger] out[e]).0,
            out[e].1,
        )
    &&& forall|c: int|
        0 <= c < n && !((#[trigger] columns[c]).shows is Aggregate) ==> exists|e: int|
            0 <= e < out.len() && lower((#[trigger] out[e]).0) == lower(made_name(q, columns, c))
}

/// A column of a new name, read from its key, is one more of them.
pub proof fn lemma_listed_new(
    q: Asked,
    keys: Seq<Named>,
    columns: Seq<Selected>,
    n: int,
    out: Seq<(Seq<char>, Named)>,
    from: Named,
)
    requires
        0 <= n < columns.len(),
        !(columns[n].shows is Aggregate),
        all_keys(q, keys, columns) ==> is_listed(q, keys, columns, n, out),
        all_keys(q, keys, columns) ==> read_of_group(keys, results::read_by(q, columns[n]), from),
        names_apart(out),
        forall|e: int|
            0 <= e < out.len() ==> lower((#[trigger] out[e]).0) != lower(made_name(q, columns, n)),
    ensures
        all_keys(q, keys, columns) ==> is_listed(
            q,
            keys,
            columns,
            n + 1,
            out.push((made_name(q, columns, n), from)),
        ),
        names_apart(out.push((made_name(q, columns, n), from))),
{
    let name = made_name(q, columns, n);
    let more = out.push((name, from));
    assert forall|a: int, b: int| 0 <= a < b < more.len() implies lower((#[trigger] more[a]).0)
        != lower((#[trigger] more[b]).0) by {
        assert(more[a] == out[a]);
        if b < out.len() {
            assert(more[b] == out[b]);
        }
    }
    if all_keys(q, keys, columns) {
        assert forall|e: int| 0 <= e < more.len() implies has_source(
            q,
            keys,
            columns,
            n + 1,
            (#[trigger] more[e]).0,
            more[e].1,
        ) by {
            if e < out.len() {
                assert(more[e] == out[e]);
                assert(has_source(q, keys, columns, n, out[e].0, out[e].1));
                let c = choose|c: int|
                    c < n && #[trigger] is_from(q, keys, columns, c, out[e].0, out[e].1);
                assert(is_from(q, keys, columns, c, more[e].0, more[e].1));
            } else {
                assert forall|other: int|
                    0 <= other < n && !((#[trigger] columns[other]).shows is Aggregate) implies lower(
                    made_name(q, columns, other),
                ) != lower(name) by {
                    let e2 = choose|e2: int|
                        0 <= e2 < out.len() && lower((#[trigger] out[e2]).0) == lower(
                            made_name(q, columns, other),
                        );
                    assert(lower(out[e2].0) != lower(name));
                }
                assert(is_from(q, keys, columns, n, more[e].0, more[e].1));
            }
        }
        assert forall|c: int|
            0 <= c < n + 1 && !((#[trigger] columns[c]).shows is Aggregate) implies exists|e: int|
            0 <= e < more.len() && lower((#[trigger] more[e]).0) == lower(
                made_name(q, columns, c),
            ) by {
            if c < n {
                let e = choose|e: int|
                    0 <= e < out.len() && lower((#[trigger] out[e]).0) == lower(
                        made_name(q, columns, c),
                    );
                assert(more[e] == out[e]);
            } else {
                assert(more[out.len() as int].0 == name);
            }
        }
    }
}

/// A column that is there already, or is a function of rows, adds none.
pub proof fn lemma_listed_same(
    q: Asked,
    keys: Seq<Named>,
    columns: Seq<Selected>,
    n: int,
    out: Seq<(Seq<char>, Named)>,
)
    requires
        0 <= n < columns.len(),
        !(columns[n].shows is Aggregate) ==> exists|e: int|
            0 <= e < out.len() && lower((#[trigger] out[e]).0) == lower(made_name(q, columns, n)),
        is_listed(q, keys, columns, n, out),
    ensures
        is_listed(q, keys, columns, n + 1, out),
{
    assert forall|e: int| 0 <= e < out.len() implies has_source(
        q,
        keys,
        columns,
        n + 1,
        (#[trigger] out[e]).0,
        out[e].1,
    ) by {
        assert(has_source(q, keys, columns, n, out[e].0, out[e].1));
        let c = choose|c: int| c < n && #[trigger] is_from(q, keys, columns, c, out[e].0, out[e].1);
        assert(is_from(q, keys, columns, c, out[e].0, out[e].1));
    }
    assert forall|c: int|
        0 <= c < n + 1 && !((#[trigger] columns[c]).shows is Aggregate) implies exists|e: int|
        0 <= e < out.len() && lower((#[trigger] out[e]).0) == lower(made_name(q, columns, c)) by {
        if c == n {
            assert(!(columns[n].shows is Aggregate));
        }
    }
}

} // verus!
