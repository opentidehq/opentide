//! The columns of a pipeline of KQL, apart from its rows: which
//! columns it has, of which types, whether it may have others, and the names
//! they have in its rows. [`tabled`](super::tabled) takes its columns from
//! here, and an expression its type (`toscalar` has the type of the first
//! column), so that what an expression's type is asks nothing of rows.
//!
//! Each stage's columns are the ones its own definition in the tables' meaning
//! gives; the functions they share are those of the tables' meaning.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::super::super::tree::{
    Argument, Body, Call, Does, Expr, Gives, Name, Of, Primary, Says, Source, Stage, Stands,
    Tabular,
};
#[cfg(verus_keep_ghost)]
use super::super::super::types::Type;
#[cfg(verus_keep_ghost)]
use super::super::values::anything;
#[cfg(verus_keep_ghost)]
use super::super::{Asked, Bound, Tabled, found, outside, type_of};
#[cfg(verus_keep_ghost)]
use super::finds::{
    clashes, common, is_said, is_smart, smart_columns, tag_first, tags, with_others,
};
#[cfg(verus_keep_ghost)]
use super::named::{fresh, gives_many, items_of, made_names, name_by};
#[cfg(verus_keep_ghost)]
use super::rows::{boxed_table, has_column, names_of, refused, refused_table, set_column};
#[cfg(verus_keep_ghost)]
use super::{
    after, columns_of, count_of, fewer, fills_rows, fitting, let_asks, on_row, range_type, renamed,
    reordered, search_tag, workspace,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
use vstd::prelude::*;

verus! {

/// A table of these columns, whose rows this file does not say.
pub(in crate::kql) open spec fn shape_of(
    q: Asked,
    columns: Seq<(Text, Type)>,
    open: bool,
    stored: Map<Text, Text>,
) -> Tabled {
    Tabled {
        columns,
        open,
        stored,
        may: refused(),
        given: q.given,
        untold: false,
        sorted: false,
        beside: None,
    }
}

// ------------------------------------------------------------------ the pipeline
/// The columns of a pipeline.
pub(in crate::kql) open spec fn shape(q: Asked, t: Tabular) -> Tabled
    decreases t, 1nat, 0nat,
{
    shape_staged(q, t, t.stages@.len())
}

/// The columns of a pipeline's table and its first `n` stages.
pub(in crate::kql) open spec fn shape_staged(q: Asked, t: Tabular, n: nat) -> Tabled
    decreases t, 0nat, n,
{
    if 0 < n <= t.stages@.len() {
        shape_step(q, shape_staged(q, t, (n - 1) as nat), t.stages@[n - 1])
    } else {
        shape_source(q, *t.source)
    }
}

// ------------------------------------------------------------------ the tables a pipeline begins with
/// The columns of a name of rows.
pub(in crate::kql) open spec fn shape_named(q: Asked, n: Name) -> Tabled
    decreases n, 0nat, 0nat,
{
    match n.stands {
        Stands::Nothing => workspace(q, n.text@),
        Stands::Let(l) => match l.of {
            Of::Table(t) => Tabled {
                given: q.given,
                ..shape(let_asks(q, l.at.start as int, t), t)
            },
            Of::Function(f) => if f.takes@.len() == 0 {
                match f.body {
                    Body::Table(t) => Tabled { given: q.given, ..shape(outside(q), t) },
                    _ => refused_table(boxed_table(q, n.text@, Seq::empty())),
                }
            } else {
                refused_table(boxed_table(q, n.text@, Seq::empty()))
            },
            _ => refused_table(boxed_table(q, n.text@, Seq::empty())),
        },
        Stands::Given(k) => if q.given.dom().contains(k as nat) {
            match q.given[k as nat] {
                Bound::Table(t) => Tabled { given: q.given, ..t },
                Bound::Value(..) => refused_table(boxed_table(q, n.text@, Seq::empty())),
            }
        } else {
            boxed_table(q, n.text@, Seq::empty())
        },
    }
}

/// The columns of the table an expression names, where it names one.
pub(in crate::kql) open spec fn shape_table_named(q: Asked, x: Expr) -> Option<Tabled>
    decreases x, 0nat, 0nat,
{
    match x.says {
        Says::Name(n) => if found(q.columns, n.text@) is Some {
            None
        } else {
            match n.stands {
                Stands::Given(k) => if q.given.dom().contains(k as nat) {
                    match q.given[k as nat] {
                        Bound::Table(t) => Some(t),
                        _ => None,
                    }
                } else {
                    None
                },
                Stands::Let(l) => match l.of {
                    Of::Table(t) => Some(shape(let_asks(q, l.at.start as int, t), t)),
                    _ => None,
                },
                Stands::Nothing => None,
            }
        },
        _ => None,
    }
}

/// The parameters of a function of the query's own as a call binds them, by
/// their types alone: a value of its declared type, or of its argument's;
/// rows of the table its argument names.
pub(in crate::kql) open spec fn shape_bound(q: Asked, c: Call, n: nat, shift: nat) -> Map<
    nat,
    Bound,
>
    decreases c, 1nat, n,
{
    match c.stands {
        Stands::Let(l) => match l.of {
            Of::Function(f) => if shift < n <= f.takes@.len() {
                let p = f.takes@[n - 1];
                let k = (n - 1 - shift) as nat;
                let at = if k < super::super::positional(c.args@, 0) {
                    Some(k)
                } else {
                    super::super::named(c.args@, p.name@, 0)
                };
                let from = match at {
                    Some(i) => if i < c.args@.len() {
                        match c.args@[i as int] {
                            Argument::Of(a) => type_of(q, a),
                            Argument::Named(_, Some(a), _) => type_of(q, a),
                            _ => Type::Unknown,
                        }
                    } else {
                        Type::Unknown
                    },
                    None => match p.default {
                        Some(d) => type_of(outside(q), d),
                        None => Type::Unknown,
                    },
                };
                shape_bound(q, c, (n - 1) as nat, shift).insert(
                    p.number as nat,
                    if p.is_table {
                        Bound::Table(shape_table_argument(q, c, at, p.name@))
                    } else {
                        Bound::Value(
                            anything(),
                            match p.ty {
                                Some(ty) => ty,
                                None => from,
                            },
                            None,
                        )
                    },
                )
            } else {
                q.given
            },
            _ => q.given,
        },
        _ => q.given,
    }
}

/// The columns of the table that the argument of a table's parameter names.
pub(in crate::kql) open spec fn shape_table_argument(
    q: Asked,
    c: Call,
    at: Option<nat>,
    parameter: Text,
) -> Tabled
    decreases c, 0nat, 0nat,
{
    let named = match at {
        Some(i) => if i < c.args@.len() {
            match c.args@[i as int] {
                Argument::Of(a) => shape_table_named(q, a),
                Argument::Named(_, Some(a), _) => shape_table_named(q, a),
                _ => None,
            }
        } else {
            None
        },
        None => None,
    };
    match named {
        Some(t) => t,
        None => boxed_table(q, parameter, Seq::empty()),
    }
}

/// The columns of what a function of the query's own gives as rows.
pub(in crate::kql) open spec fn shape_called(q: Asked, e: Expr) -> Tabled
    decreases e, 0nat, 4nat,
{
    match e.says {
        Says::Call(c) => match c.stands {
            Stands::Let(l) => match l.of {
                Of::Function(f) => match f.body {
                    Body::Table(t) => Tabled {
                        given: q.given,
                        ..shape(
                            Asked { given: shape_bound(q, c, f.takes@.len(), 0), ..outside(q) },
                            t,
                        )
                    },
                    _ => boxed_table(q, c.name@, Seq::empty()),
                },
                _ => refused_table(boxed_table(q, c.name@, Seq::empty())),
            },
            _ => boxed_table(q, c.name@, Seq::empty()),
        },
        _ => boxed_table(q, "call"@, Seq::empty()),
    }
}

/// The columns of `print`, of its first `n` items.
pub(in crate::kql) open spec fn shape_prints(q: Asked, s: Source, n: nat) -> Tabled
    decreases s, 0nat, n,
{
    match s.is {
        Primary::Print(items) => if 0 < n <= items@.len() {
            let before = shape_prints(q, s, (n - 1) as nat);
            match items@[n - 1].gives {
                Gives::Named(name, Some(e)) => Tabled {
                    columns: set_column(
                        before.columns,
                        name@,
                        type_of(super::super::outside(q), e),
                    ),
                    ..before
                },
                Gives::Unnamed(e) => Tabled {
                    columns: set_column(
                        before.columns,
                        "print_"@ + super::rows::number_text((n - 1) as nat),
                        type_of(super::super::outside(q), e),
                    ),
                    ..before
                },
                Gives::Named(_, None) => refused_table(before),
                Gives::Several(..) => Tabled { open: true, ..before },
            }
        } else {
            shape_of(q, Seq::empty(), false, Map::empty())
        },
        _ => boxed_table(q, "print"@, Seq::empty()),
    }
}

/// The tables of the first `n` legs of a `union` that a pipeline begins with.
pub(in crate::kql) open spec fn shape_source_legs(q: Asked, s: Source, n: nat) -> Seq<Tabled>
    decreases s, 1nat, n,
{
    match s.is {
        Primary::Union(u) => if 0 < n <= u.legs@.len() {
            let done = shape_source_legs(q, s, (n - 1) as nat);
            let given = if n == 1 {
                q.given
            } else {
                done.last().given
            };
            done.push(shape_source(Asked { given, ..q }, u.legs@[n - 1].of))
        } else {
            Seq::empty()
        },
        _ => Seq::empty(),
    }
}

/// The columns of the tables of a `search` or `find` that names them.
pub(in crate::kql) open spec fn shape_searched(q: Asked, s: Source, n: nat) -> Tabled
    decreases s, 0nat, n,
{
    match s.is {
        Primary::Search(sr) => if 0 < n <= sr.tables@.len() {
            let before = shape_searched(q, s, (n - 1) as nat);
            let leg = shape_named(q, sr.tables@[n - 1].1);
            shape_of(
                q,
                with_others(before.columns, leg.columns),
                before.open || leg.open,
                before.stored.union_prefer_right(leg.stored),
            )
        } else {
            shape_of(q, Seq::empty(), false, Map::empty())
        },
        _ => boxed_table(q, "search"@, Seq::empty()),
    }
}

/// The first `n` tables that a `search` or a `find` names, by their columns.
pub(in crate::kql) open spec fn named_shapes_of(q: Asked, s: Source, n: nat) -> Seq<Tabled>
    decreases s, 0nat, n,
{
    match s.is {
        Primary::Search(sr) => if 0 < n <= sr.tables@.len() {
            named_shapes_of(q, s, (n - 1) as nat).push(shape_named(q, sr.tables@[n - 1].1))
        } else {
            Seq::empty()
        },
        _ => Seq::empty(),
    }
}

/// The columns of a `search` or `find` that a pipeline begins with.
pub(in crate::kql) open spec fn shape_search(q: Asked, s: Source) -> Tabled
    decreases s, 1nat, 0nat,
{
    match s.is {
        Primary::Search(sr) => {
            let tag = search_tag(sr);
            let all = if sr.tables@.len() == 0 {
                shape_of(q, Seq::empty(), true, q.fields)
            } else {
                shape_searched(q, s, sr.tables@.len())
            };
            let tagged = Tabled { columns: tag_first(all.columns, tag), ..all };
            match sr.gives {
                Some(columns) => shape_of(
                    q,
                    tag_first(columns_of(columns@), tag),
                    false,
                    tagged.stored,
                ),
                None => if is_smart(sr) {
                    let legs = named_shapes_of(q, s, sr.tables@.len());
                    if is_said(legs, sr.asks) && !clashes(legs) {
                        shape_of(q, smart_columns(legs, tag), false, Map::empty())
                    } else {
                        shape_of(q, tag_first(common(legs), tag), true, tagged.stored)
                    }
                } else {
                    tagged
                },
            }
        },
        _ => boxed_table(q, "search"@, Seq::empty()),
    }
}

/// The columns of what a pipeline begins with.
pub(in crate::kql) open spec fn shape_source(q: Asked, s: Source) -> Tabled
    decreases s, 9nat, 0nat,
{
    match s.is {
        Primary::Named(n) => shape_named(q, n),
        Primary::Elsewhere(whole, own) => if whole@ == own@ && own@.contains('*') {
            fitting(q, own@)
        } else {
            boxed_table(q, whole@, Seq::empty())
        },
        Primary::Of(t) => shape(q, t),
        Primary::Print(items) => shape_prints(q, s, items@.len()),
        Primary::Union(u) => super::joined::unioned(
            q,
            shape_source_legs(q, s, u.legs@.len()),
            u.inner,
            match u.tag {
                Some(t) => Some((t@, super::joined::leg_names(u, None))),
                None => None,
            },
        ),
        Primary::Written(columns, values) => if !fills_rows(columns@, values@.len()) {
            refused_table(shape_of(q, columns_of(columns@), false, Map::empty()))
        } else {
            shape_of(q, columns_of(columns@), false, Map::empty())
        },
        Primary::External(columns, files) => if files@.len() > 0 {
            shape_of(q, columns_of(columns@), false, Map::empty())
        } else {
            refused_table(boxed_table(q, "externaldata"@, Seq::empty()))
        },
        Primary::Points(name, from, to, by) => shape_of(
            q,
            seq![
                (
                    name@,
                    range_type(
                        type_of(outside(q), *from),
                        type_of(outside(q), *to),
                        type_of(outside(q), *by),
                    ),
                ),
            ],
            false,
            Map::empty(),
        ),
        Primary::Call(e) => shape_called(q, *e),
        Primary::Qualified(e) => match e.says {
            Says::Call(c) => boxed_table(q, c.name@, Seq::empty()),
            _ => boxed_table(q, "workspace"@, Seq::empty()),
        },
        Primary::Once(t) => shape(q, t),
        Primary::Search(..) => shape_search(q, s),
        Primary::Value(e) => match shape_table_named(q, e) {
            Some(t) => t,
            None => refused_table(boxed_table(q, "value"@, Seq::empty())),
        },
        Primary::PrintsSeveral => boxed_table(q, "print"@, Seq::empty()),
        Primary::Unread(name) => boxed_table(q, name@, Seq::empty()),
    }
}

// ------------------------------------------------------------------ stages
/// The types of the columns that the first `n` items of an `extend`, a
/// `project` or a `distinct` make, each asked of the row as it was.
pub(in crate::kql) open spec fn item_types(q: Asked, before: Tabled, s: Stage, n: nat) -> Seq<Type>
    decreases s, 1nat, n,
{
    let items = match s.is {
        Does::Extend(items) => items@,
        Does::Project(items) => items@,
        Does::Distinct(_, items) => items@,
        _ => Seq::empty(),
    };
    if 0 < n <= items.len() {
        let done = item_types(q, before, s, (n - 1) as nat);
        match items[n - 1].gives {
            Gives::Named(_, Some(e)) => done.push(type_of(on_row(q, before, Seq::empty()), e)),
            Gives::Unnamed(e) => done.push(type_of(on_row(q, before, Seq::empty()), e)),
            Gives::Named(_, None) => done.push(Type::Unknown),
            Gives::Several(names, _) => done + Seq::new(names@.len(), |i: int| Type::Unknown),
        }
    } else {
        Seq::empty()
    }
}

/// Columns of these names and types.
pub(in crate::kql) open spec fn columns_typed(names: Seq<Text>, types: Seq<Type>) -> Seq<
    (Text, Type),
> {
    Seq::new(
        names.len(),
        |i: int|
            (
                names[i],
                if i < types.len() {
                    types[i]
                } else {
                    Type::Unknown
                },
            ),
    )
}

/// Some columns with the first `n` of others set.
pub(in crate::kql) open spec fn set_columns(
    columns: Seq<(Text, Type)>,
    more: Seq<(Text, Type)>,
    n: nat,
) -> Seq<(Text, Type)>
    decreases n,
{
    if 0 < n <= more.len() {
        set_column(set_columns(columns, more, (n - 1) as nat), more[n - 1].0, more[n - 1].1)
    } else {
        columns
    }
}

/// The columns after an `extend`: those before it, with its own.
pub(in crate::kql) open spec fn shape_extended(q: Asked, before: Tabled, s: Stage) -> Tabled
    decreases s, 2nat, 0nat,
{
    let made = columns_typed(
        made_names(before.columns, s),
        item_types(q, before, s, items_of(s).len()),
    );
    Tabled {
        columns: set_columns(before.columns, made, made.len()),
        open: before.open || gives_many(s),
        ..before
    }
}

/// The columns of a `project`, and of what a `distinct` lists.
pub(in crate::kql) open spec fn shape_projected(q: Asked, before: Tabled, s: Stage) -> Tabled
    decreases s, 2nat, 0nat,
{
    Tabled {
        columns: columns_typed(
            made_names(before.columns, s),
            item_types(q, before, s, items_of(s).len()),
        ),
        open: false,
        ..before
    }
}

/// The tables of the legs of a `union` stage, each asked of what the one before
/// it named.
pub(in crate::kql) open spec fn shape_legs(q: Asked, at: Stage, start: Tabled, n: nat) -> Seq<
    Tabled,
>
    decreases at, 1nat, n,
{
    match at.is {
        Does::Union(u) => if 0 < n <= u.legs@.len() {
            let done = shape_legs(q, at, start, (n - 1) as nat);
            let given = if n == 1 {
                start.given
            } else {
                done.last().given
            };
            done.push(shape_source(Asked { given, ..after(q, start) }, u.legs@[n - 1].of))
        } else {
            Seq::empty()
        },
        _ => Seq::empty(),
    }
}

/// The columns after the first `n` stages of an `mv-apply`'s pipeline.
pub(in crate::kql) open spec fn shape_applied(q: Asked, start: Tabled, s: Stage, n: nat) -> Tabled
    decreases s, 1nat, n,
{
    match s.is {
        Does::Apply(_, stages, _) => if 0 < n <= stages@.len() {
            shape_step(q, shape_applied(q, start, s, (n - 1) as nat), stages@[n - 1])
        } else {
            start
        },
        _ => start,
    }
}

/// The columns after `invoke`.
pub(in crate::kql) open spec fn shape_invoked(q: Asked, before: Tabled, s: Stage) -> Tabled
    decreases s, 0nat, 0nat,
{
    match s.is {
        Does::Invoke(c) => match c.stands {
            Stands::Let(l) => match l.of {
                Of::Function(f) => if f.takes@.len() > 0 && f.takes@[0].is_table {
                    match f.body {
                        Body::Table(t) => {
                            let given = shape_bound(after(q, before), c, f.takes@.len(), 1).insert(
                                f.takes@[0].number as nat,
                                Bound::Table(before),
                            );
                            Tabled {
                                given: before.given,
                                ..shape(Asked { given, ..outside(q) }, t)
                            }
                        },
                        _ => boxed_table(q, c.name@, seq![]),
                    }
                } else {
                    refused_table(boxed_table(q, c.name@, Seq::empty()))
                },
                _ => refused_table(boxed_table(q, c.name@, Seq::empty())),
            },
            _ => shape_of(q, Seq::empty(), true, Map::empty()),
        },
        _ => before,
    }
}

/// The columns a stage leaves.
pub(in crate::kql) open spec fn shape_step(q: Asked, before: Tabled, s: Stage) -> Tabled
    decreases s, 9nat, 0nat,
{
    match s.is {
        Does::Summarize(..) => if super::grouped::keyed_plainly(s) {
            Tabled {
                given: before.given,
                ..shape_of(q, super::grouped::summary_columns(q, before, s), false, Map::empty())
            }
        } else {
            refused_table(before)
        },
        Does::Where(Some(_)) => before,
        Does::Where(None) => refused_table(before),
        Does::Extend(_) => shape_extended(q, before, s),
        // It changes no row: it only says who reads the table.
        Does::Serialize | Does::Listed(_) => before,
        Does::Project(_) => shape_projected(q, before, s),
        Does::Fewer(keep, of) => fewer(q, before, keep, of@),
        Does::Reorder(of, _) => reordered(before, of@),
        Does::Rename(pairs) => renamed(before, pairs@),
        // What an `as` before it names stays known, as in the meaning of the stage.
        Does::Count(name) => Tabled {
            given: before.given,
            ..shape_of(q, seq![(name@, Type::Long)], false, Map::empty())
        },
        Does::Distinct(star, items) => if star && items@.len() == 0 {
            before
        } else if !star {
            shape_projected(q, before, s)
        } else {
            refused_table(before)
        },
        Does::Take(..) => before,
        Does::Top(..) => before,
        Does::Sort(_) => before,
        Does::SampleDistinct(n, of) => match (count_of(after(q, before), n), of) {
            (Some(_), Some(e)) => {
                let name = match name_by(before.columns, e) {
                    Some(name) => name,
                    None => fresh(before.columns),
                };
                shape_of(
                    q,
                    seq![(name, type_of(on_row(q, before, Seq::empty()), e))],
                    false,
                    before.stored,
                )
            },
            _ => refused_table(before),
        },
        Does::Render => before,
        Does::As(_, number) => match number {
            Some(k) => Tabled {
                given: before.given.insert(k as nat, Bound::Table(before)),
                ..before
            },
            None => before,
        },
        Does::Union(u) => super::joined::unioned(
            q,
            seq![before] + shape_legs(q, s, before, u.legs@.len()),
            u.inner,
            match u.tag {
                Some(t) => Some((t@, super::joined::leg_names(u, Some("union_arg0"@)))),
                None => None,
            },
        ),
        Does::Join(j) => match (j.right, j.on, super::joined::kind_of(j)) {
            (Some(r), Some(on), Some(kind)) => match super::joined::pairs_of(on@) {
                Some(pairs) => {
                    let right = shape_source(after(q, before), r);
                    Tabled {
                        columns: super::joined::join_columns(
                            before,
                            right,
                            pairs,
                            j.looks_up,
                            kind,
                        ),
                        open: super::joined::join_open(before, right, kind),
                        stored: super::joined::join_stored(before, right, kind),
                        may: refused(),
                        given: right.given,
                        untold: before.untold || right.untold,
                        sorted: false,
                        beside: before.beside,
                    }
                },
                None => refused_table(before),
            },
            _ => refused_table(before),
        },
        Does::Expand(x) => if super::expanded::well_listed(before, x) {
            Tabled {
                columns: super::expanded::expanded_columns(
                    before,
                    super::expanded::placed(before, x, true),
                    x.lists@.len(),
                ),
                ..before
            }
        } else {
            refused_table(before)
        },
        Does::Apply(x, stages, _) => if super::expanded::well_listed(before, x) {
            let shape = shape_applied(
                q,
                super::expanded::sub_table(before, x, Seq::empty()),
                s,
                stages@.len(),
            );
            Tabled {
                columns: super::expanded::applied_columns(
                    before,
                    super::expanded::as_named(before.columns, x, false),
                    shape,
                ),
                open: before.open || shape.open,
                ..before
            }
        } else {
            refused_table(before)
        },
        Does::Parse(p) => match p.of {
            Some(_) => Tabled {
                columns: super::parsed::piece_columns(before.columns, p.parts@, p.parts@.len()),
                ..before
            },
            None => refused_table(before),
        },
        Does::ParseKv(columns) => super::keyed::keyed_shape(before, columns_of(columns@)),
        Does::Search(..) => if has_column(before.columns, "$$table"@) {
            before
        } else {
            Tabled { columns: tag_first(before.columns, "$$table"@), ..before }
        },
        Does::Invoke(_) => shape_invoked(q, before, s),
        Does::Unread(_, keeps) => match keeps {
            super::super::super::tree::Keeps::Each => Tabled { open: true, ..before },
            super::super::super::tree::Keeps::Any => shape_of(q, Seq::empty(), true, Map::empty()),
        },
    }
}

} // verus!
