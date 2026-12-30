//! `union`, `join` and `lookup`: Microsoft's pages of each, and the measured
//! cases.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::super::super::tree::{
    Does, Expr, Join, Leg, Primary, Says, Source, Stage, Stands, Union,
};
#[cfg(verus_keep_ghost)]
use super::super::super::types::Type;
#[cfg(verus_keep_ghost)]
use super::super::{Asked, Tabled, found, kept_as};
#[cfg(verus_keep_ghost)]
use super::finds::tag_first;
#[cfg(verus_keep_ghost)]
use super::rows::{
    Rows, boxed, has_column, in_any_order, names_of, number_text, refused_table, set_value, then,
};
#[cfg(verus_keep_ghost)]
use super::{after, source};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Fate, Stop};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Key, Record, Text, Value, column, key, one, over, own};
use vstd::prelude::*;

verus! {

// ------------------------------------------------------------------ two outcomes
/// Whether `f` is the rows of `a` and then those of `b`, each of `b`'s made
/// tagged with the name of its table where `tag` says; the first stop stops
/// them.
pub(in crate::kql) open spec fn both_rows(
    first: Rows,
    second: Rows,
    a: Fate<Seq<Record>>,
    b: Fate<Seq<Record>>,
    f: Fate<Seq<Record>>,
    tag: Option<(Text, Text)>,
) -> bool {
    &&& first(a)
    &&& second(b)
    &&& f == match (a, b) {
        (Err(stop), _) => Err::<Seq<Record>, Stop>(stop),
        (_, Err(stop)) => Err::<Seq<Record>, Stop>(stop),
        (Ok(x), Ok(y)) => Ok::<Seq<Record>, Stop>(
            x + y.map_values(
                |r: Record|
                    match tag {
                        Some((column_name, called)) => set_value(
                            Map::empty(),
                            r,
                            column_name,
                            Value::Str(called),
                        ),
                        None => r,
                    },
            ),
        ),
    }
}

// ------------------------------------------------------------------ rows of no stored names
/// Whether `out` is `row` of a table that stores its columns so, with every
/// column under its own name: what a `union` and a `join` hold of each side.
pub(in crate::kql) open spec fn is_plain(
    stored: Map<Text, Text>,
    row: Record,
    out: Record,
) -> bool {
    &&& forall|name: Text|
        #![trigger column(Value::Map(out), name)]
        !own(name) ==> column(Value::Map(out), name) == column(
            Value::Map(row),
            kept_as(stored, name),
        )
    &&& forall|i: int| 0 <= i < out.len() ==> !own((#[trigger] out[i]).0)
}

// ------------------------------------------------------------------ union
/// What a leg of a `union` is called in the column of `withsource`: the name
/// of a table of the workspace, else what the query calls it, else
/// "`union_arg`" and its number, as measured.
pub(in crate::kql) open spec fn leg_name(leg: Leg, i: nat) -> Text {
    match leg.called {
        Some(name) => name@,
        None => match leg.of.is {
            Primary::Named(n) => if n.stands is Nothing {
                n.text@
            } else {
                "union_arg"@ + number_text(i)
            },
            _ => "union_arg"@ + number_text(i),
        },
    }
}

/// The tables of the first `n` legs of a `union`, each asked of what the one
/// before it named: "`union (… | as X | union X), X`" reads that `X` last, as
/// measured.
pub(in crate::kql) open spec fn legs(q: Asked, at: Stage, start: Tabled, n: nat) -> Seq<Tabled>
    decreases at, 1nat, n,
{
    match at.is {
        Does::Union(u) => if 0 < n <= u.legs@.len() {
            let done = legs(q, at, start, (n - 1) as nat);
            let given = if n == 1 {
                start.given
            } else {
                done.last().given
            };
            done.push(source(Asked { given, ..after(q, start) }, u.legs@[n - 1].of))
        } else {
            Seq::empty()
        },
        _ => Seq::empty(),
    }
}

/// The same of a `union` that a pipeline begins with.
pub(in crate::kql) open spec fn source_legs(q: Asked, s: Source, n: nat) -> Seq<Tabled>
    decreases s, 1nat, n,
{
    match s.is {
        Primary::Union(u) => if 0 < n <= u.legs@.len() {
            let done = source_legs(q, s, (n - 1) as nat);
            let given = if n == 1 {
                q.given
            } else {
                done.last().given
            };
            done.push(source(Asked { given, ..q }, u.legs@[n - 1].of))
        } else {
            Seq::empty()
        },
        _ => Seq::empty(),
    }
}

/// Whether the tables give a column of this name two types.
pub(in crate::kql) open spec fn clashes(tables: Seq<Tabled>, name: Text) -> bool {
    exists|i: int, j: int|
        0 <= i < tables.len() && 0 <= j < tables.len() && found(
            #[trigger] tables[i].columns,
            name,
        ) is Some && found(#[trigger] tables[j].columns, name) is Some && found(
            tables[i].columns,
            name,
        ) != found(tables[j].columns, name)
}

/// Whether every table has a column of this name.
pub(in crate::kql) open spec fn in_all(tables: Seq<Tabled>, name: Text) -> bool {
    forall|i: int| 0 <= i < tables.len() ==> has_column(#[trigger] tables[i].columns, name)
}

/// The known columns of a `union` of the first `n` tables: each name once, in
/// the order it first stands, of the type every table gives it. `inner` keeps
/// those every table has.
pub(in crate::kql) open spec fn union_columns(all: Seq<Tabled>, n: nat, inner: bool) -> Seq<
    (Text, Type),
>
    decreases n,
{
    if 0 < n <= all.len() {
        let done = union_columns(all, (n - 1) as nat, inner);
        done + all[n - 1].columns.filter(
            |c: (Text, Type)|
                !has_column(done, c.0) && !clashes(all, c.0) && (!inner || in_all(all, c.0)),
        )
    } else {
        Seq::empty()
    }
}

/// The names of the columns `unioned` gives no name of its own to: those that
/// the tables give two types.
pub(in crate::kql) open spec fn renames_clashes(
    all: Seq<Tabled>,
    naming: spec_fn(int, Text) -> Text,
    known: Seq<(Text, Type)>,
) -> bool {
    &&& forall|i: int, name: Text|
        0 <= i < all.len() && clashes(all, name) ==> !has_column(known, #[trigger] naming(i, name))
            && !own(naming(i, name))
    &&& forall|i: int, a: Text, b: Text|
        0 <= i < all.len() && clashes(all, a) && clashes(all, b) && a != b ==> #[trigger] naming(
            i,
            a,
        ) != #[trigger] naming(i, b)
}

/// A row of the table with this number of a `union`: every column under its
/// own name, of the known ones those alone where `inner`, a column of two
/// types under its name of `naming`, and the leg's name in `tag`.
pub(in crate::kql) open spec fn union_row(
    all: Seq<Tabled>,
    i: int,
    row: Record,
    known: Seq<(Text, Type)>,
    inner: bool,
    naming: spec_fn(int, Text) -> Text,
    tag: Option<(Text, Text)>,
    out: Record,
) -> bool {
    let t = all[i];
    let tagged = |name: Text| tag matches Some((column_name, _)) && name == column_name;
    &&& forall|name: Text|
        #![trigger column(Value::Map(out), name)]
        !own(name) && !tagged(name) ==> column(Value::Map(out), name) == if clashes(all, name) {
            Value::Missing
        } else if inner && !has_column(known, name) {
            Value::Missing
        } else {
            column(Value::Map(row), kept_as(t.stored, name))
        } || (exists|c: Text| #[trigger]
            naming(i, c) == name && clashes(all, c) && column(Value::Map(out), name) == column(
                Value::Map(row),
                kept_as(t.stored, c),
            ))
    &&& forall|k: int| 0 <= k < out.len() ==> !own((#[trigger] out[k]).0)
    &&& match tag {
        Some((column_name, called)) => column(Value::Map(out), column_name) == Value::Str(called),
        None => true,
    }
}

/// Whether `f` is the rows of the tables in turn, each row as [`union_row`]
/// says, of outcomes `fates` of each table.
pub(in crate::kql) open spec fn union_gives(
    all: Seq<Tabled>,
    known: Seq<(Text, Type)>,
    inner: bool,
    naming: spec_fn(int, Text) -> Text,
    tags: Option<(Text, Seq<Text>)>,
    fates: Seq<Fate<Seq<Record>>>,
    f: Fate<Seq<Record>>,
) -> bool {
    &&& fates.len() == all.len()
    &&& forall|i: int| 0 <= i < all.len() ==> (#[trigger] all[i].may)(fates[i])
    &&& if exists|i: int| 0 <= i < fates.len() && (#[trigger] fates[i]) is Err {
        exists|i: int|
            0 <= i < fates.len() && (#[trigger] fates[i]) is Err && f == Err::<Seq<Record>, Stop>(
                fates[i]->Err_0,
            ) && forall|k: int| 0 <= k < i ==> (#[trigger] fates[k]) is Ok
    } else {
        f matches Ok(out) && exists|rows: Seq<Seq<Record>>| #[trigger]
            rows.flatten() == out && rows.len() == all.len() && forall|i: int|
                0 <= i < all.len() ==> (#[trigger] rows[i]).len() == fates[i]->Ok_0.len() && forall|
                    j: int,
                |
                    0 <= j < rows[i].len() ==> union_row(
                        all,
                        i,
                        fates[i]->Ok_0[j],
                        known,
                        inner,
                        naming,
                        match tags {
                            Some((column_name, names)) => Some((column_name, names[i])),
                            None => None,
                        },
                        #[trigger] rows[i][j],
                    )
    }
}

/// "`union`": the rows of every table, in every order. A column that not
/// every table has is null where a table lacks it; `kind=inner` keeps the
/// columns every table has; `withsource=T` names each row's table in `T`.
/// Known difference: where the tables give a name two types, see the module.
pub(in crate::kql) open spec fn unioned(
    q: Asked,
    all: Seq<Tabled>,
    inner: bool,
    tags: Option<(Text, Seq<Text>)>,
) -> Tabled {
    let known = union_columns(all, all.len(), inner);
    let open = (exists|i: int| 0 <= i < all.len() && (#[trigger] all[i]).open) || exists|name: Text|
     #[trigger]
        clashes(all, name);
    if inner && open {
        // Which columns every table has, of tables whose columns are not all
        // known, no page here can say.
        Tabled {
            columns: Seq::empty(),
            open: true,
            stored: Map::empty(),
            may: boxed(q, "union"@, all.map_values(|t: Tabled| Seq::<Record>::empty())),
            given: if all.len() > 0 {
                all.last().given
            } else {
                q.given
            },
        }
    } else {
        Tabled {
            columns: match tags {
                Some((column_name, _)) => tag_first(known, column_name),
                None => known,
            },
            open: open && !inner,
            stored: Map::empty(),
            may: in_any_order(
                |f: Fate<Seq<Record>>|
                    exists|naming: spec_fn(int, Text) -> Text, fates: Seq<Fate<Seq<Record>>>|
                     #[trigger]
                        union_naming(all, known, inner, naming, tags, fates, f),
            ),
            given: if all.len() > 0 {
                all.last().given
            } else {
                q.given
            },
        }
    }
}

/// [`union_gives`] with names for the columns of two types.
pub(in crate::kql) open spec fn union_naming(
    all: Seq<Tabled>,
    known: Seq<(Text, Type)>,
    inner: bool,
    naming: spec_fn(int, Text) -> Text,
    tags: Option<(Text, Seq<Text>)>,
    fates: Seq<Fate<Seq<Record>>>,
    f: Fate<Seq<Record>>,
) -> bool {
    renames_clashes(all, naming, known) && union_gives(all, known, inner, naming, tags, fates, f)
}

/// The names of the tables of a `union` in `withsource`'s column.
pub(in crate::kql) open spec fn leg_names(u: Union, first: Option<Text>) -> Seq<Text> {
    let legs = Seq::new(
        u.legs@.len(),
        |i: int|
            leg_name(
                u.legs@[i],
                if first is Some {
                    (i + 1) as nat
                } else {
                    i as nat
                },
            ),
    );
    match first {
        Some(name) => seq![name] + legs,
        None => legs,
    }
}

/// A `union` that a pipeline begins with.
pub(in crate::kql) open spec fn union_source(q: Asked, s: Source) -> Tabled
    decreases s, 2nat, 0nat,
{
    match s.is {
        Primary::Union(u) => unioned(
            q,
            source_legs(q, s, u.legs@.len()),
            u.inner,
            match u.tag {
                Some(t) => Some((t@, leg_names(u, None))),
                None => None,
            },
        ),
        _ => refused_table(super::rows::boxed_table(q, "union"@, Seq::empty())),
    }
}

/// "`T | union U, …`" is `union T, U, …`.
pub(in crate::kql) open spec fn union_stage(q: Asked, before: Tabled, s: Stage) -> Tabled
    decreases s, 2nat, 0nat,
{
    match s.is {
        Does::Union(u) => unioned(
            q,
            seq![before] + legs(q, s, before, u.legs@.len()),
            u.inner,
            match u.tag {
                Some(t) => Some((t@, leg_names(u, Some("union_arg0"@)))),
                None => None,
            },
        ),
        _ => before,
    }
}

// ------------------------------------------------------------------ join
/// The columns a `join`'s `on` pairs, left and right: `on a` pairs `a` with
/// `a`, and `$left.a == $right.b` `a` with `b`; "you can either use the `and`
/// keyword or separate them with commas". None where it says other than that,
/// which Kusto refuses ("only equality is supported").
pub(in crate::kql) open spec fn pairs_of(on: Seq<Expr>) -> Option<Seq<(Text, Text)>>
    decreases on.len(),
{
    if on.len() == 0 {
        Some(Seq::empty())
    } else {
        match (pairs_of(on.drop_last()), pair_of(on.last())) {
            (Some(done), Some(p)) => Some(done + p),
            _ => None,
        }
    }
}

/// The columns one condition of `on` pairs.
pub(in crate::kql) open spec fn pair_of(e: Expr) -> Option<Seq<(Text, Text)>>
    decreases e, 1nat, 0nat,
{
    match e.says {
        Says::Name(n) => Some(seq![(n.text@, n.text@)]),
        Says::Compare(op, a, b) => if op@ == "=="@ {
            match (a.says, b.says) {
                (Says::Side(true, x), Says::Side(false, y)) => Some(seq![(x@, y@)]),
                (Says::Side(false, y), Says::Side(true, x)) => Some(seq![(x@, y@)]),
                _ => None,
            }
        } else {
            None
        },
        Says::All(_) => pairs_of_all(e, every(e).len()),
        _ => None,
    }
}

/// The conditions of an `and`.
pub(in crate::kql) open spec fn every(e: Expr) -> Seq<Expr> {
    match e.says {
        Says::All(of) => of@,
        _ => Seq::empty(),
    }
}

/// The columns that the first `n` conditions of an `and` pair.
pub(in crate::kql) open spec fn pairs_of_all(e: Expr, n: nat) -> Option<Seq<(Text, Text)>>
    decreases e, 0nat, n,
{
    match e.says {
        Says::All(of) => if 0 < n <= of@.len() {
            match (pairs_of_all(e, (n - 1) as nat), pair_of(of@[n - 1])) {
                (Some(done), Some(p)) => Some(done + p),
                _ => None,
            }
        } else {
            Some(Seq::empty())
        },
        _ => None,
    }
}

/// What a key column holds in a row: "a `string` is never null".
pub(in crate::kql) open spec fn key_value(t: Tabled, row: Record, name: Text) -> Value {
    let v = one(column(Value::Map(row), kept_as(t.stored, name)));
    if v is Missing && found(t.columns, name) == Some(Type::Str) {
        Value::Str(Seq::empty())
    } else {
        v
    }
}

/// Whether a row of each side has the same keys: "nulls join each other".
pub(in crate::kql) open spec fn matches(
    left: Tabled,
    right: Tabled,
    pairs: Seq<(Text, Text)>,
    l: Record,
    r: Record,
) -> bool {
    forall|k: int|
        0 <= k < pairs.len() ==> key(key_value(left, l, (#[trigger] pairs[k]).0)) == key(
            key_value(right, r, pairs[k].1),
        )
}

/// The name a column of the right side has after a `join`: its own, or with
/// the first number that no column of the left has ("`a1`").
pub(in crate::kql) open spec fn right_name(left: Seq<(Text, Type)>, name: Text) -> Text {
    if !has_column(left, name) {
        name
    } else {
        numbered(left, name, 1, left.len() + 1)
    }
}

/// `name` with the first number from `k` that no column has; `fuel` bounds
/// the search.
pub(in crate::kql) open spec fn numbered(
    columns: Seq<(Text, Type)>,
    name: Text,
    k: nat,
    fuel: nat,
) -> Text
    decreases fuel,
{
    let it = name + number_text(k);
    if fuel == 0 || !has_column(columns, it) {
        it
    } else {
        numbered(columns, name, k + 1, (fuel - 1) as nat)
    }
}

/// The right side's columns as a `join` gives them; `lookup` "doesn't repeat
/// columns from the `$right` table that are the basis for the join operation".
pub(in crate::kql) open spec fn right_columns(
    left: Tabled,
    right: Tabled,
    pairs: Seq<(Text, Text)>,
    looks_up: bool,
) -> Seq<(Text, Type)> {
    right.columns.filter(
        |c: (Text, Type)|
            !(looks_up && exists|k: int|
                0 <= k < pairs.len() && (#[trigger] pairs[k]).1 == c.0),
    ).map_values(|c: (Text, Type)| (right_name(left.columns, c.0), c.1))
}

/// A row of a `join` of a left row and a right one: the left's columns, and
/// the right's under their new names; a side that is `None` is all null.
pub(in crate::kql) open spec fn paired(
    left: Tabled,
    right: Tabled,
    pairs: Seq<(Text, Text)>,
    looks_up: bool,
    l: Option<Record>,
    r: Option<Record>,
) -> Record {
    let kept = right.columns.filter(
        |c: (Text, Type)|
            !(looks_up && exists|k: int|
                0 <= k < pairs.len() && (#[trigger] pairs[k]).1 == c.0),
    );
    let base = match l {
        Some(l) => l,
        None => Seq::empty(),
    };
    match r {
        Some(r) => {
            // Of a right side whose columns are not all known, the others
            // under their own names where the left has none of them.
            let others = r.filter(
                |c: (Text, Value)|
                    !own(c.0) && !has_column(right.columns, c.0) && !has_column(left.columns, c.0),
            );
            put_right(
                left,
                right,
                kept,
                if right.open {
                    over(base, others)
                } else {
                    base
                },
                r,
                kept.len(),
            )
        },
        None => base,
    }
}

/// The first `n` of the right side's columns put into a row.
pub(in crate::kql) open spec fn put_right(
    left: Tabled,
    right: Tabled,
    kept: Seq<(Text, Type)>,
    into: Record,
    r: Record,
    n: nat,
) -> Record
    decreases n,
{
    if 0 < n <= kept.len() {
        let c = kept[n - 1];
        set_value(
            left.stored,
            put_right(left, right, kept, into, r, (n - 1) as nat),
            right_name(left.columns, c.0),
            column(Value::Map(r), kept_as(right.stored, c.0)),
        )
    } else {
        into
    }
}

/// The pairs of rows that match, the left's in order.
pub(in crate::kql) open spec fn inner_rows(
    left: Tabled,
    right: Tabled,
    pairs: Seq<(Text, Text)>,
    looks_up: bool,
    ls: Seq<Record>,
    rs: Seq<Record>,
) -> Seq<Record> {
    Seq::new(
        ls.len(),
        |i: int|
            rs.filter(|r: Record| matches(left, right, pairs, ls[i], r)).map_values(
                |r: Record| paired(left, right, pairs, looks_up, Some(ls[i]), Some(r)),
            ),
    ).flatten()
}

/// The left rows that match no right row, or some.
pub(in crate::kql) open spec fn left_alone(
    left: Tabled,
    right: Tabled,
    pairs: Seq<(Text, Text)>,
    ls: Seq<Record>,
    rs: Seq<Record>,
    matched: bool,
) -> Seq<Record> {
    ls.filter(
        |l: Record|
            (exists|j: int| 0 <= j < rs.len() && matches(left, right, pairs, l, #[trigger] rs[j]))
                == matched,
    )
}

/// The right rows that match no left row, or some.
pub(in crate::kql) open spec fn right_alone(
    left: Tabled,
    right: Tabled,
    pairs: Seq<(Text, Text)>,
    ls: Seq<Record>,
    rs: Seq<Record>,
    matched: bool,
) -> Seq<Record> {
    rs.filter(
        |r: Record|
            (exists|i: int| 0 <= i < ls.len() && matches(left, right, pairs, #[trigger] ls[i], r))
                == matched,
    )
}

/// Whether two left rows have the same keys.
pub(in crate::kql) open spec fn same_left(
    left: Tabled,
    pairs: Seq<(Text, Text)>,
    a: Record,
    b: Record,
) -> bool {
    forall|k: int|
        0 <= k < pairs.len() ==> key(key_value(left, a, (#[trigger] pairs[k]).0)) == key(
            key_value(left, b, pairs[k].0),
        )
}

/// Whether `kept` is one row of `ls` for each key of them, as the engine
/// picks it: what `innerunique` keeps of the left.
pub(in crate::kql) open spec fn one_of_each(
    left: Tabled,
    pairs: Seq<(Text, Text)>,
    ls: Seq<Record>,
    kept: Seq<Record>,
) -> bool {
    &&& forall|i: int| 0 <= i < kept.len() ==> ls.contains(#[trigger] kept[i])
    &&& forall|j: int|
        0 <= j < ls.len() ==> exists|i: int|
            0 <= i < kept.len() && same_left(left, pairs, #[trigger] kept[i], #[trigger] ls[j])
    &&& forall|i: int, k: int|
        0 <= i < k < kept.len() ==> !same_left(left, pairs, #[trigger] kept[i], #[trigger] kept[k])
}

/// The kinds of `join` (and of `lookup`), by what each gives.
pub(in crate::kql) ghost enum Kind {
    InnerUnique,
    Inner,
    LeftOuter,
    RightOuter,
    FullOuter,
    LeftSemi,
    LeftAnti,
    RightSemi,
    RightAnti,
}

/// The kind a `join` or `lookup` says: "the default is `innerunique`", of
/// `lookup` "`leftouter`"; none of one that Kusto refuses.
pub(in crate::kql) open spec fn kind_of(j: Join) -> Option<Kind> {
    match j.kind {
        None => if j.looks_up {
            Some(Kind::LeftOuter)
        } else {
            Some(Kind::InnerUnique)
        },
        Some(k) => {
            let k = k@;
            if j.looks_up {
                if k == "leftouter"@ {
                    Some(Kind::LeftOuter)
                } else if k == "inner"@ {
                    Some(Kind::Inner)
                } else {
                    None
                }
            } else if k == "innerunique"@ {
                Some(Kind::InnerUnique)
            } else if k == "inner"@ {
                Some(Kind::Inner)
            } else if k == "leftouter"@ {
                Some(Kind::LeftOuter)
            } else if k == "rightouter"@ {
                Some(Kind::RightOuter)
            } else if k == "fullouter"@ {
                Some(Kind::FullOuter)
            } else if k == "leftsemi"@ {
                Some(Kind::LeftSemi)
            } else if k == "leftanti"@ || k == "anti"@ || k == "leftantisemi"@ {
                Some(Kind::LeftAnti)
            } else if k == "rightsemi"@ {
                Some(Kind::RightSemi)
            } else if k == "rightanti"@ || k == "rightantisemi"@ {
                Some(Kind::RightAnti)
            } else {
                None
            }
        },
    }
}

/// What a `join` of these rows gives, before any order.
pub(in crate::kql) open spec fn join_gives(
    left: Tabled,
    right: Tabled,
    pairs: Seq<(Text, Text)>,
    looks_up: bool,
    kind: Kind,
    ls: Seq<Record>,
    rs: Seq<Record>,
    out: Seq<Record>,
) -> bool {
    let inner = inner_rows(left, right, pairs, looks_up, ls, rs);
    let pad_left = left_alone(left, right, pairs, ls, rs, false).map_values(
        |l: Record| paired(left, right, pairs, looks_up, Some(l), None),
    );
    let pad_right = right_alone(left, right, pairs, ls, rs, false).map_values(
        |r: Record| paired(left, right, pairs, looks_up, None, Some(r)),
    );
    match kind {
        Kind::InnerUnique => exists|kept: Seq<Record>| #[trigger]
            one_of_each(left, pairs, ls, kept) && out == inner_rows(
                left,
                right,
                pairs,
                looks_up,
                kept,
                rs,
            ),
        Kind::Inner => out == inner,
        Kind::LeftOuter => out == inner + pad_left,
        Kind::RightOuter => out == inner + pad_right,
        Kind::FullOuter => out == inner + pad_left + pad_right,
        Kind::LeftSemi => out == left_alone(left, right, pairs, ls, rs, true),
        Kind::LeftAnti => out == left_alone(left, right, pairs, ls, rs, false),
        Kind::RightSemi => out == right_alone(left, right, pairs, ls, rs, true),
        Kind::RightAnti => out == right_alone(left, right, pairs, ls, rs, false),
    }
}

/// The columns of a `join` of these kind and sides.
pub(in crate::kql) open spec fn join_columns(
    before: Tabled,
    right: Tabled,
    pairs: Seq<(Text, Text)>,
    looks_up: bool,
    kind: Kind,
) -> Seq<(Text, Type)> {
    match kind {
        Kind::LeftSemi | Kind::LeftAnti => before.columns,
        Kind::RightSemi | Kind::RightAnti => right.columns,
        _ => before.columns + right_columns(before, right, pairs, looks_up),
    }
}

/// Whether a `join` may have other columns.
pub(in crate::kql) open spec fn join_open(before: Tabled, right: Tabled, kind: Kind) -> bool {
    match kind {
        Kind::LeftSemi | Kind::LeftAnti => before.open,
        Kind::RightSemi | Kind::RightAnti => right.open,
        _ => before.open || right.open,
    }
}

/// The names a `join`'s columns have in its rows.
pub(in crate::kql) open spec fn join_stored(before: Tabled, right: Tabled, kind: Kind) -> Map<
    Text,
    Text,
> {
    match kind {
        Kind::RightSemi | Kind::RightAnti => right.stored,
        _ => before.stored,
    }
}

/// "`join`" and "`lookup`": the left rows with the right ones whose keys they
/// share, as its kind says, in every order. The right side is asked of what
/// the left named, and what it names is named after it, as measured
/// ("`… | join (… | as X) on a | union X`").
pub(in crate::kql) open spec fn joined(q: Asked, before: Tabled, s: Stage) -> Tabled
    decreases s, 2nat, 0nat,
{
    match s.is {
        Does::Join(j) => match (j.right, j.on, kind_of(j)) {
            (Some(r), Some(on), Some(kind)) => match pairs_of(on@) {
                Some(pairs) => {
                    let right = source(after(q, before), r);
                    Tabled {
                        columns: join_columns(before, right, pairs, j.looks_up, kind),
                        open: join_open(before, right, kind),
                        stored: join_stored(before, right, kind),
                        may: in_any_order(
                            |f: Fate<Seq<Record>>|
                                exists|a: Fate<Seq<Record>>, b: Fate<Seq<Record>>| #[trigger]
                                    join_of(before, right, pairs, j.looks_up, kind, a, b, f),
                        ),
                        given: right.given,
                    }
                },
                // Kusto refuses an `on` that pairs other than by equality.
                None => refused_table(before),
            },
            // Kusto refuses a `join` without a right side, an `on` or a kind
            // it knows.
            _ => refused_table(before),
        },
        _ => before,
    }
}

/// Whether `f` is a `join` of outcomes `a` and `b` of the two sides.
pub(in crate::kql) open spec fn join_of(
    left: Tabled,
    right: Tabled,
    pairs: Seq<(Text, Text)>,
    looks_up: bool,
    kind: Kind,
    a: Fate<Seq<Record>>,
    b: Fate<Seq<Record>>,
    f: Fate<Seq<Record>>,
) -> bool {
    &&& (left.may)(a)
    &&& (right.may)(b)
    &&& match (a, b) {
        (Err(stop), _) => f == Err::<Seq<Record>, Stop>(stop),
        (_, Err(stop)) => f == Err::<Seq<Record>, Stop>(stop),
        (Ok(ls), Ok(rs)) => f matches Ok(out) && join_gives(
            left,
            right,
            pairs,
            looks_up,
            kind,
            ls,
            rs,
            out,
        ),
    }
}

} // verus!
