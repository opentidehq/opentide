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
use super::named::same_but_nulls;
#[cfg(verus_keep_ghost)]
use super::rows::{
    Rows, boxed, has_column, in_any_order, names_of, number_text, only_columns, refused_table,
    set_value,
};
#[cfg(verus_keep_ghost)]
use super::{Kept, after, as_kql_has, source};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Fate, Stop};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{
    Key, Record, Text, Value, column, holds, in_order, key, one, over, own, value_at, with,
};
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

/// The known columns of some tables.
pub(in crate::kql) open spec fn columns_in(all: Seq<Tabled>) -> Seq<Seq<(Text, Type)>> {
    all.map_values(|t: Tabled| t.columns)
}

/// Whether one of the tables gives a column of this name this type.
pub(in crate::kql) open spec fn has_typed(
    of: Seq<Seq<(Text, Type)>>,
    name: Text,
    ty: Type,
) -> bool {
    exists|i: int, m: int|
        0 <= i < of.len() && 0 <= m < of[i].len() && #[trigger] of[i][m] == (name, ty)
}

/// Whether the tables give a column of this name two types.
pub(in crate::kql) open spec fn clashes(of: Seq<Seq<(Text, Type)>>, name: Text) -> bool {
    exists|a: Type, b: Type|
        #![trigger has_typed(of, name, a), has_typed(of, name, b)]
        a != b && has_typed(of, name, a) && has_typed(of, name, b)
}

/// Whether every table has a column of this name.
pub(in crate::kql) open spec fn in_all(of: Seq<Seq<(Text, Type)>>, name: Text) -> bool {
    forall|i: int| 0 <= i < of.len() ==> has_column(#[trigger] of[i], name)
}

/// Whether no table has a column of this name.
pub(in crate::kql) open spec fn in_none(of: Seq<Seq<(Text, Type)>>, name: Text) -> bool {
    forall|i: int| 0 <= i < of.len() ==> !has_column(#[trigger] of[i], name)
}

/// The names of some columns, and after them those of the first `m` of others that are new.
pub(in crate::kql) open spec fn more_names(
    done: Seq<Text>,
    columns: Seq<(Text, Type)>,
    m: nat,
) -> Seq<Text>
    decreases m,
{
    if 0 < m <= columns.len() {
        let before = more_names(done, columns, (m - 1) as nat);
        if before.contains(columns[m - 1].0) {
            before
        } else {
            before.push(columns[m - 1].0)
        }
    } else {
        done
    }
}

/// The names of the columns of the first `n` tables, each once, in the order they first stand.
pub(in crate::kql) open spec fn names_in(of: Seq<Seq<(Text, Type)>>, n: nat) -> Seq<Text>
    decreases n,
{
    if 0 < n <= of.len() {
        more_names(names_in(of, (n - 1) as nat), of[n - 1], of[n - 1].len())
    } else {
        Seq::empty()
    }
}

/// The types that some tables give a name, each once, in the order they first stand: those
/// of `done`, and those of the first `m` of these columns.
pub(in crate::kql) open spec fn more_types(
    done: Seq<Type>,
    columns: Seq<(Text, Type)>,
    name: Text,
    m: nat,
) -> Seq<Type>
    decreases m,
{
    if 0 < m <= columns.len() {
        let before = more_types(done, columns, name, (m - 1) as nat);
        if columns[m - 1].0 != name || before.contains(columns[m - 1].1) {
            before
        } else {
            before.push(columns[m - 1].1)
        }
    } else {
        done
    }
}

/// The same of the first `n` tables.
pub(in crate::kql) open spec fn types_in(of: Seq<Seq<(Text, Type)>>, name: Text, n: nat) -> Seq<
    Type,
>
    decreases n,
{
    if 0 < n <= of.len() {
        more_types(types_in(of, name, (n - 1) as nat), of[n - 1], name, of[n - 1].len())
    } else {
        Seq::empty()
    }
}

/// A name with a number after it, itself for 0.
pub(in crate::kql) open spec fn with_number(name: Text, n: nat) -> Text {
    if n == 0 {
        name
    } else {
        name + number_text(n)
    }
}

/// Whether this is the first of `a`, `a1`, `a2`, … that no table has.
pub(in crate::kql) open spec fn is_first_free(
    of: Seq<Seq<(Text, Type)>>,
    name: Text,
    free: Text,
) -> bool {
    exists|n: nat| #[trigger]
        with_number(name, n) == free && in_none(of, free) && forall|k: nat|
            k < n ==> !in_none(of, #[trigger] with_number(name, k))
}

/// The name that a column of a table has after the `union`: its own, or, where the tables
/// give it two types, with its type ("`a_long`"), and a number where some table has that
/// already, as measured.
pub(in crate::kql) open spec fn union_name(
    of: Seq<Seq<(Text, Type)>>,
    name: Text,
    ty: Type,
) -> Text {
    if clashes(of, name) {
        choose|free: Text| #[trigger]
            is_first_free(of, name + "_"@ + super::super::values::type_name(ty), free)
    } else {
        name
    }
}

/// What a name of the tables' columns becomes: one column for each type, in the place of the
/// first. `inner` keeps those that every table has, of one type.
pub(in crate::kql) open spec fn columns_for(
    of: Seq<Seq<(Text, Type)>>,
    name: Text,
    inner: bool,
) -> Seq<(Text, Type)> {
    if inner && (clashes(of, name) || !in_all(of, name)) {
        Seq::empty()
    } else {
        types_in(of, name, of.len()).map_values(|ty: Type| (union_name(of, name, ty), ty))
    }
}

/// The columns that the first `n` names become.
pub(in crate::kql) open spec fn columns_until(
    of: Seq<Seq<(Text, Type)>>,
    inner: bool,
    n: nat,
) -> Seq<(Text, Type)>
    decreases n,
{
    let names = names_in(of, of.len());
    if 0 < n <= names.len() {
        columns_until(of, inner, (n - 1) as nat) + columns_for(of, names[n - 1], inner)
    } else {
        Seq::empty()
    }
}

/// The known columns of a `union` of tables with these.
pub(in crate::kql) open spec fn union_columns(of: Seq<Seq<(Text, Type)>>, inner: bool) -> Seq<
    (Text, Type),
> {
    columns_until(of, inner, names_in(of, of.len()).len())
}

/// The texts among the first `n` columns that the query names: "a `string` is never null",
/// so where a table has no such column it is "".
pub(in crate::kql) open spec fn texts_among(
    names: vstd::set::Set<Text>,
    columns: Seq<(Text, Type)>,
    n: nat,
) -> Seq<Kept>
    decreases n,
{
    if 0 < n <= columns.len() {
        let before = texts_among(names, columns, (n - 1) as nat);
        let (name, ty) = columns[n - 1];
        if ty == Type::Str && names.contains(name) {
            before.push(Kept { name, of: name, is_text: true })
        } else {
            before
        }
    } else {
        Seq::empty()
    }
}

/// A row of a table of a `union`, with each column that has another name after it under that
/// name alone.
pub(in crate::kql) open spec fn with_types_named(
    of: Seq<Seq<(Text, Type)>>,
    columns: Seq<(Text, Type)>,
    row: Record,
) -> Record {
    if exists|m: int| 0 <= m < columns.len() && clashes(of, (#[trigger] columns[m]).0) {
        let moved = columns.filter(|c: (Text, Type)| clashes(of, c.0));
        over(
            row.filter(|c: (Text, Value)| !(has_column(columns, c.0) && clashes(of, c.0))),
            moved.map_values(
                |c: (Text, Type)| (union_name(of, c.0, c.1), column(Value::Map(row), c.0)),
            ),
        )
    } else {
        row
    }
}

/// A row of a table with these columns as the `union` has it: of columns `known`, those alone
/// where `inner`, the name of its table in `tag`, and each text there.
pub(in crate::kql) open spec fn union_row(
    names: vstd::set::Set<Text>,
    of: Seq<Seq<(Text, Type)>>,
    columns: Seq<(Text, Type)>,
    known: Seq<(Text, Type)>,
    inner: bool,
    tag: Option<(Text, Text)>,
    row: Record,
) -> Record {
    let named = with_types_named(of, columns, row);
    let kept = if inner {
        only_columns(Map::empty(), named, names_of(known))
    } else {
        named
    };
    let tagged = match tag {
        Some((column_name, called)) => with(kept, column_name, Value::Str(called)),
        None => kept,
    };
    as_kql_has(texts_among(names, known, known.len()), tagged)
}

/// Whether a row of a table is this one with each column under its own name.
pub(in crate::kql) open spec fn is_named_row(
    stored: Map<Text, Text>,
    row: Record,
    out: Record,
) -> bool {
    if stored == Map::<Text, Text>::empty() {
        out == row
    } else {
        is_plain(stored, row, out)
    }
}

/// Whether `out` is a row of a table as the `union` has it. As after a `project`, it may lack
/// a column that is null, and a list of one may be read as its element
/// ([`same_but_nulls`]).
pub(in crate::kql) open spec fn is_union_row(
    names: vstd::set::Set<Text>,
    of: Seq<Seq<(Text, Type)>>,
    table: Tabled,
    known: Seq<(Text, Type)>,
    inner: bool,
    tag: Option<(Text, Text)>,
    row: Record,
    out: Record,
) -> bool {
    exists|plain: Record| #[trigger]
        is_named_row(table.stored, row, plain) && same_but_nulls(
            out,
            union_row(names, of, table.columns, known, inner, tag, plain),
        )
}

/// The name of a table with a number in the column of `withsource`.
pub(in crate::kql) open spec fn tag_of(tags: Option<(Text, Seq<Text>)>, i: int) -> Option<
    (Text, Text),
> {
    match tags {
        Some((column_name, names)) => Some((column_name, names[i])),
        None => None,
    }
}

/// Whether `f` is the rows of the tables in turn, each as [`is_union_row`] says, of outcomes
/// `fates` of the tables and with the rows `rows` of each; or where some table stops, its stop.
pub(in crate::kql) open spec fn union_gives(
    names: vstd::set::Set<Text>,
    all: Seq<Tabled>,
    known: Seq<(Text, Type)>,
    inner: bool,
    tags: Option<(Text, Seq<Text>)>,
    fates: Seq<Fate<Seq<Record>>>,
    rows: Seq<Seq<Record>>,
    f: Fate<Seq<Record>>,
) -> bool {
    &&& fates.len() == all.len()
    &&& forall|i: int| 0 <= i < all.len() ==> (#[trigger] all[i].may)(fates[i])
    &&& match f {
        Err(stop) => exists|i: int|
            0 <= i < fates.len() && #[trigger] fates[i] == Err::<Seq<Record>, Stop>(stop),
        Ok(out) => {
            &&& rows.len() == all.len()
            &&& rows.flatten() == out
            &&& forall|i: int|
                0 <= i < all.len() ==> #[trigger] are_union_rows(
                    names,
                    all,
                    known,
                    inner,
                    tags,
                    fates[i],
                    rows[i],
                    i,
                )
        },
    }
}

/// Whether these are the rows of the table with this number as the `union` has them.
pub(in crate::kql) open spec fn are_union_rows(
    names: vstd::set::Set<Text>,
    all: Seq<Tabled>,
    known: Seq<(Text, Type)>,
    inner: bool,
    tags: Option<(Text, Seq<Text>)>,
    fate: Fate<Seq<Record>>,
    rows: Seq<Record>,
    i: int,
) -> bool {
    fate matches Ok(of) && of.len() == rows.len() && forall|j: int|
        0 <= j < rows.len() ==> is_union_row(
            names,
            columns_in(all),
            all[i],
            known,
            inner,
            tag_of(tags, i),
            of[j],
            #[trigger] rows[j],
        )
}

/// The rows that a `union` gives, one table after the other.
pub(in crate::kql) open spec fn union_rows(
    names: vstd::set::Set<Text>,
    all: Seq<Tabled>,
    known: Seq<(Text, Type)>,
    inner: bool,
    tags: Option<(Text, Seq<Text>)>,
) -> Rows {
    |f: Fate<Seq<Record>>|
        exists|fates: Seq<Fate<Seq<Record>>>, rows: Seq<Seq<Record>>| #[trigger]
            union_gives(names, all, known, inner, tags, fates, rows, f)
}

/// What the last of some tables gave names to.
pub(in crate::kql) open spec fn last_given(q: Asked, all: Seq<Tabled>) -> Map<
    nat,
    super::super::Bound,
> {
    if all.len() > 0 {
        all.last().given
    } else {
        q.given
    }
}

/// "`union`": the rows of every table, in every order. A column that not
/// every table has is null where a table lacks it, a `string` ""; a name that the tables give
/// two types is a column for each ([`union_name`]); `kind=inner` keeps the
/// columns every table has; `withsource=T` names each row's table in `T`.
pub(in crate::kql) open spec fn unioned(
    q: Asked,
    all: Seq<Tabled>,
    inner: bool,
    tags: Option<(Text, Seq<Text>)>,
) -> Tabled {
    let columns = union_columns(columns_in(all), inner);
    let known = match tags {
        Some((column_name, _)) => tag_first(columns, column_name),
        None => columns,
    };
    let open = exists|i: int| 0 <= i < all.len() && (#[trigger] all[i]).open;
    let plain = Tabled {
        columns: known,
        open,
        stored: Map::empty(),
        may: in_any_order(union_rows(q.names, all, known, inner, tags)),
        given: last_given(q, all),
        untold: exists|i: int| 0 <= i < all.len() && (#[trigger] all[i]).untold,
        sorted: false,
        beside: None,
    };
    if tags matches Some((column_name, _)) && (has_column(columns, column_name) || !in_none(
        columns_in(all),
        column_name,
    )) {
        // Kusto refuses the name of a column for the name of the table, as measured.
        refused_table(plain)
    } else if inner && !open && columns.len() == 0 {
        // Kusto refuses `kind=inner` of tables with no column in common, as measured.
        refused_table(plain)
    } else if inner && open {
        // Which columns every table has, of tables whose columns are not all
        // known, no page here can say.
        Tabled {
            columns: Seq::empty(),
            may: boxed(q, "union"@, all.map_values(|t: Tabled| Seq::<Record>::empty())),
            ..plain
        }
    } else {
        plain
    }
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

/// The name a column of the right side has after a `join`: its own, or, where the left has
/// it, that with the first number that gives a name no column of `taken` has ("`a1`").
pub(in crate::kql) open spec fn right_name(
    left: Seq<(Text, Type)>,
    taken: Seq<(Text, Type)>,
    name: Text,
) -> Text {
    if !has_column(left, name) {
        name
    } else {
        numbered(taken, name, 1, taken.len() + 1)
    }
}

/// The first `n` of the right side's columns `kept`, as a `join` names them. Taken are the
/// names of both sides, also those of the right that come later or that `lookup` leaves out,
/// and those given before: beside `k, a`, the right's `k, a, a1` are `k1, a2, a1`, as measured.
pub(in crate::kql) open spec fn right_named(
    left: Seq<(Text, Type)>,
    right: Seq<(Text, Type)>,
    kept: Seq<(Text, Type)>,
    n: nat,
) -> Seq<(Text, Type)>
    decreases n,
{
    if 0 < n <= kept.len() {
        let before = right_named(left, right, kept, (n - 1) as nat);
        let (name, ty) = kept[n - 1];
        before.push((right_name(left, left + right + before, name), ty))
    } else {
        Seq::empty()
    }
}

/// The right side's columns that a `join` gives: all of them; `lookup` "doesn't repeat
/// columns from the `$right` table that are the basis for the join operation".
pub(in crate::kql) open spec fn right_kept(
    right: Tabled,
    pairs: Seq<(Text, Text)>,
    looks_up: bool,
) -> Seq<(Text, Type)> {
    right.columns.filter(
        |c: (Text, Type)|
            !(looks_up && exists|k: int| 0 <= k < pairs.len() && (#[trigger] pairs[k]).1 == c.0),
    )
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

/// The right side's columns as a `join` gives them, under their names.
pub(in crate::kql) open spec fn right_columns(
    left: Tabled,
    right: Tabled,
    pairs: Seq<(Text, Text)>,
    looks_up: bool,
) -> Seq<(Text, Type)> {
    let kept = right_kept(right, pairs, looks_up);
    right_named(left.columns, right.columns, kept, kept.len())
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
    let kept = right_kept(right, pairs, looks_up);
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
            right_named(left.columns, right.columns, kept, n)[n - 1].0,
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

/// Whether one of some left rows has the keys of another.
pub(in crate::kql) open spec fn has_same_left(
    left: Tabled,
    pairs: Seq<(Text, Text)>,
    kept: Seq<Record>,
    l: Record,
) -> bool {
    exists|i: int| 0 <= i < kept.len() && same_left(left, pairs, #[trigger] kept[i], l)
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
    &&& forall|j: int| 0 <= j < ls.len() ==> has_same_left(left, pairs, kept, #[trigger] ls[j])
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

/// Whether a kind gives rows of one side as they are.
pub(in crate::kql) open spec fn keeps_one(kind: Kind) -> bool {
    kind is LeftSemi || kind is LeftAnti || kind is RightSemi || kind is RightAnti
}

/// Whether a row says what another does to KQL: each column holds the same, where one that is
/// null and one that the row lacks are the same, and so are a list of one and its element.
/// The module's own columns, which no query reads, are their own matter. A column with a `.`
/// in its name has to be there, as in [`same_but_nulls`].
pub(in crate::kql) open spec fn says_alike(out: Record, want: Record) -> bool {
    &&& in_order(out)
    &&& forall|c: Text|
        !own(c) ==> one(#[trigger] value_at(out, c)) == one(value_at(want, c)) && (c.contains('.')
            ==> holds(out, c) == holds(want, c))
}

/// Whether `out` is the row `made` of a `join` with these columns: with each text that the
/// query names there, "" where neither side has it.
pub(in crate::kql) open spec fn is_join_row(
    names: vstd::set::Set<Text>,
    columns: Seq<(Text, Type)>,
    made: Record,
    out: Record,
) -> bool {
    says_alike(out, as_kql_has(texts_among(names, columns, columns.len()), made))
}

/// Whether these are the rows `made`, each as [`is_join_row`] says.
pub(in crate::kql) open spec fn are_join_rows(
    names: vstd::set::Set<Text>,
    columns: Seq<(Text, Type)>,
    made: Seq<Record>,
    out: Seq<Record>,
) -> bool {
    &&& made.len() == out.len()
    &&& forall|i: int|
        0 <= i < out.len() ==> is_join_row(names, columns, made[i], #[trigger] out[i])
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
                            join_rows(q.names, before, right, pairs, j.looks_up, kind),
                        ),
                        given: right.given,
                        untold: before.untold || right.untold,
                        sorted: false,
                        beside: before.beside,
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

/// The rows of a `join` of any outcomes of the two sides, before any order.
pub(in crate::kql) open spec fn join_rows(
    names: vstd::set::Set<Text>,
    left: Tabled,
    right: Tabled,
    pairs: Seq<(Text, Text)>,
    looks_up: bool,
    kind: Kind,
) -> Rows {
    |f: Fate<Seq<Record>>|
        exists|a: Fate<Seq<Record>>, b: Fate<Seq<Record>>| #[trigger]
            join_of(names, left, right, pairs, looks_up, kind, a, b, f)
}

/// Whether `out` is the rows of a `join` of rows `ls` and `rs`: of a kind that keeps those of
/// one side, these as they are; else each as [`is_join_row`] says.
pub(in crate::kql) open spec fn are_joined(
    names: vstd::set::Set<Text>,
    left: Tabled,
    right: Tabled,
    pairs: Seq<(Text, Text)>,
    looks_up: bool,
    kind: Kind,
    ls: Seq<Record>,
    rs: Seq<Record>,
    out: Seq<Record>,
) -> bool {
    if keeps_one(kind) {
        join_gives(left, right, pairs, looks_up, kind, ls, rs, out)
    } else {
        exists|made: Seq<Record>| #[trigger]
            join_gives(left, right, pairs, looks_up, kind, ls, rs, made) && are_join_rows(
                names,
                join_columns(left, right, pairs, looks_up, kind),
                made,
                out,
            )
    }
}

/// Whether `f` is a `join` of outcomes `a` and `b` of the two sides.
pub(in crate::kql) open spec fn join_of(
    names: vstd::set::Set<Text>,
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
        (Ok(ls), Ok(rs)) => f matches Ok(out) && are_joined(
            names,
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
