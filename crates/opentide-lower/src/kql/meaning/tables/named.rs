//! The names KQL gives columns that the query does not name, and the columns
//! that `extend`, `project` and `distinct` make.
//!
//! The names are the engine's own, measured (Kusto emulator 1.0.9860,
//! 2026-12-30; queries and answers with #5243). Which function or aggregate
//! names its column after its argument is the vendor's own table of result
//! names; where its published grammar and the engine differ (`summarize … by
//! i+1` counts the columns of its input, `distinct` counts twice), the engine
//! wins.
//!
//! Every item of a stage reads the row as it comes to the stage: `extend
//! a=a+1, b=a` gives `b` what `a` was.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::super::super::tree::{Argument, Call, Does, Expr, Gives, Item, Says, Stage};
#[cfg(verus_keep_ghost)]
use super::super::super::types::Type;
#[cfg(verus_keep_ghost)]
use super::super::{Asked, Tabled, shown, value};
#[cfg(verus_keep_ghost)]
use super::at_row;
#[cfg(verus_keep_ghost)]
use super::joined::numbered;
#[cfg(verus_keep_ghost)]
use super::rows::{Rows, has_column, number_text, row_by_row, set_value};
#[cfg(verus_keep_ghost)]
use crate::esql::value::doubled;
#[cfg(verus_keep_ghost)]
use crate::told::outcomes;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Fate, Stop, as_map};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, in_order, one};
use vstd::prelude::*;

verus! {

// ------------------------------------------------------------------ by the expression
/// Whether a call gives its column the name of its first argument, as KQL
/// names `bin(t, 1h)` `t` and `tostring(b)` `b`, where nothing names it.
pub(in crate::kql) open spec fn keeps_first_name(name: Text) -> bool {
    converts_name(name) || rounds_name(name) || name == "split"@ || name == "parse_csv"@ || name
        == "parsejson"@ || name == "parse_json"@ || name == "parse_xml"@ || name
        == "format_datetime"@ || name == "format_timespan"@ || name == "format_bytes"@ || name
        == "startofday"@ || name == "binary_and"@ || name == "binary_or"@ || name == "binary_xor"@
        || name == "binary_not"@ || name == "binary_shift_right"@ || name == "binary_shift_left"@
        || name == "bitset_count_ones"@ || name == "__hll_normalize"@ || name == "series_fir"@
        || name == "series_outliers"@ || name == "series_iir"@ || name == "series_fill_backward"@
        || name == "series_fill_forward"@ || name == "series_fill_const"@ || name
        == "series_fill_linear"@
}

/// The conversions among them.
pub(in crate::kql) open spec fn converts_name(name: Text) -> bool {
    name == "tostring"@ || name == "tolong"@ || name == "toint"@ || name == "toreal"@ || name
        == "todouble"@ || name == "tobool"@ || name == "toboolean"@ || name == "todatetime"@ || name
        == "totimespan"@ || name == "totime"@ || name == "toguid"@ || name == "todynamic"@ || name
        == "toobject"@ || name == "todecimal"@ || name == "tohex"@
}

/// The functions of a number among them.
pub(in crate::kql) open spec fn rounds_name(name: Text) -> bool {
    name == "bin"@ || name == "floor"@ || name == "bin_at"@ || name == "bin_auto"@ || name
        == "round"@ || name == "ceiling"@ || name == "pow"@ || name == "sqrt"@ || name == "log"@
        || name == "log2"@ || name == "log10"@ || name == "exp"@ || name == "exp2"@ || name
        == "exp10"@ || name == "cos"@ || name == "sin"@ || name == "tan"@ || name == "acos"@ || name
        == "asin"@ || name == "atan"@ || name == "atan2"@ || name == "abs"@ || name == "rand"@
        || name == "gamma"@ || name == "loggamma"@ || name == "erf"@ || name == "erfc"@
}

/// What a call writes before the name of its first argument, of those that
/// name their column so: `strlen(s)` is `strlen_s`, `gettype(s)` `type_s`.
pub(in crate::kql) open spec fn before_first_name(name: Text) -> Option<Text> {
    if name == "strlen"@ || name == "string_size"@ || name == "percentile_tdigest"@ || name
        == "dcount_hll"@ {
        Some(name)
    } else if name == "gettype"@ {
        Some("type"@)
    } else if name == "treepath"@ {
        Some("tree"@)
    } else if name == "repeat"@ {
        Some("repeat"@)
    } else if name == "percentiles_array_tdigest"@ {
        Some("percentile_tdigest"@)
    } else {
        None
    }
}

/// The name of an argument that is an expression.
pub(in crate::kql) open spec fn argument_name(
    columns: Seq<(Text, Type)>,
    c: Call,
    i: int,
) -> Option<Text>
    decreases c, 0nat,
{
    if 0 <= i < c.args@.len() {
        match c.args@[i] {
            Argument::Of(a) => name_by(columns, a),
            // `sum(y=c)` is `sum_y`, as measured.
            Argument::Named(said, Some(_), _) => Some(said@),
            _ => None,
        }
    } else {
        None
    }
}

/// The name KQL gives the column of an expression that nothing names, where
/// it gives one by the expression: a column its own (`x`), a member `d_k`
/// (`d.k`, `d["k"]`), a call by its first argument, `column_ifexists("a", b)`
/// the column that it gives.
pub(in crate::kql) open spec fn name_by(columns: Seq<(Text, Type)>, e: Expr) -> Option<Text>
    decreases e, 0nat,
{
    match e.says {
        Says::Name(n) => Some(n.text@),
        Says::Member(a, b) => match name_by(columns, *a) {
            Some(x) => Some(x + "_"@ + b@),
            None => None,
        },
        Says::Index(a, at) => match (name_by(columns, *a), at.says) {
            (Some(x), Says::Literal(l)) => if l.key@.len() > 0 {
                Some(x + "_"@ + l.key@)
            } else {
                None
            },
            _ => None,
        },
        Says::Call(c) => {
            let name = c.name@;
            if keeps_first_name(name) || ((name == "make_datetime"@ || name == "make_timespan"@)
                && c.args@.len() == 1) {
                argument_name(columns, c, 0)
            } else if name == "ingestion_time"@ {
                Some("$$IngestionTime"@)
            } else if name == "column_ifexists"@ || name == "columnifexists"@ {
                match written_name(c) {
                    Some(x) => if has_column(columns, x) {
                        Some(x)
                    } else {
                        argument_name(columns, c, 1)
                    },
                    None => None,
                }
            } else {
                match (before_first_name(name), argument_name(columns, c, 0)) {
                    (Some(p), Some(x)) => Some(p + "_"@ + shown(x)),
                    _ => None,
                }
            }
        },
        // A name with digits that the engine makes anew for each query.
        Says::Scalar(_) => Some("__scalar_"@),
        _ => None,
    }
}

/// The column whose name a call's first argument writes as a text.
pub(in crate::kql) open spec fn written_name(c: Call) -> Option<Text> {
    if c.args@.len() > 0 {
        match c.args@[0] {
            Argument::Of(a) => match a.says {
                Says::Literal(l) => Some(doubled(l.strings@)),
                _ => None,
            },
            _ => None,
        }
    } else {
        None
    }
}

// ------------------------------------------------------------------ `ColumnN`
/// The first number from `k` on whose `ColumnN` no column has; `fuel` bounds
/// the search, of which the number of columns is enough.
pub(in crate::kql) open spec fn free_number(columns: Seq<(Text, Type)>, k: nat, fuel: nat) -> nat
    decreases fuel,
{
    if fuel == 0 || !has_column(columns, column_n(k)) {
        k
    } else {
        free_number(columns, k + 1, (fuel - 1) as nat)
    }
}

/// `Column1`, `Column2`, ….
pub(in crate::kql) open spec fn column_n(k: nat) -> Text {
    "Column"@ + number_text(k)
}

/// The first `ColumnN` that no column has.
pub(in crate::kql) open spec fn fresh(columns: Seq<(Text, Type)>) -> Text {
    column_n(free_number(columns, 1, columns.len() + 1))
}

/// Whether an item is named by nothing: it is the next `ColumnN`.
pub(in crate::kql) open spec fn is_nameless(columns: Seq<(Text, Type)>, it: Item) -> bool {
    match it.gives {
        Gives::Unnamed(e) => name_by(columns, e) is None,
        _ => false,
    }
}

/// The number of the last `ColumnN` among the first `n` items, of `start`
/// before them: each takes the next that none of `counted` has. The items'
/// own names are not looked at: `project Column1=l, l+1` numbers a clash.
pub(in crate::kql) open spec fn last_number(
    columns: Seq<(Text, Type)>,
    counted: Seq<(Text, Type)>,
    items: Seq<Item>,
    start: nat,
    n: nat,
) -> nat
    decreases n,
{
    if 0 < n <= items.len() {
        let before = last_number(columns, counted, items, start, (n - 1) as nat);
        if is_nameless(columns, items[n - 1]) {
            free_number(counted, before + 1, counted.len() + 1)
        } else {
            before
        }
    } else {
        start
    }
}

/// The names of the first `n` items before a clash is numbered: each its own,
/// its expression's, or the next `ColumnN` that none of `counted` has.
pub(in crate::kql) open spec fn first_names(
    columns: Seq<(Text, Type)>,
    counted: Seq<(Text, Type)>,
    items: Seq<Item>,
    n: nat,
) -> Seq<Text>
    decreases n,
{
    if 0 < n <= items.len() {
        let done = first_names(columns, counted, items, (n - 1) as nat);
        match items[n - 1].gives {
            Gives::Named(name, _) => done.push(name@),
            Gives::Unnamed(e) => done.push(
                match name_by(columns, e) {
                    Some(name) => name,
                    None => column_n(last_number(columns, counted, items, 0, n)),
                },
            ),
            Gives::Several(names, _) => done + names@.map_values(|x: String| x@),
        }
    } else {
        Seq::empty()
    }
}

/// Columns of these names, of no known type.
pub(in crate::kql) open spec fn untyped(names: Seq<Text>) -> Seq<(Text, Type)> {
    names.map_values(|x: Text| (x, Type::Unknown))
}

/// The first `n` names numbered apart: one that an earlier has gets the first
/// number with which none of all has it. `project r, abs(r), r1=1` is `r`,
/// `r2`, `r1`.
pub(in crate::kql) open spec fn apart(names: Seq<Text>, n: nat) -> Seq<Text>
    decreases n,
{
    if 0 < n <= names.len() {
        let done = apart(names, (n - 1) as nat);
        let all = untyped(done + names);
        done.push(
            if has_column(untyped(done), names[n - 1]) {
                numbered(all, names[n - 1], 1, all.len() + 1)
            } else {
                names[n - 1]
            },
        )
    } else {
        Seq::empty()
    }
}

// ------------------------------------------------------------------ extend, project, distinct
/// The items of an `extend`, a `project` or a `distinct`.
pub(in crate::kql) open spec fn items_of(s: Stage) -> Seq<Item> {
    match s.is {
        Does::Extend(items) => items@,
        Does::Project(items) => items@,
        Does::Distinct(_, items) => items@,
        _ => Seq::empty(),
    }
}

/// The names of the columns that these items make, after a table of these
/// columns: `extend` counts the table's `ColumnN`, `project` does not (its
/// output has none of them), and `distinct` counts them and those it had
/// named itself: `distinct i+1` is `Column2`.
pub(in crate::kql) open spec fn made_names(columns: Seq<(Text, Type)>, s: Stage) -> Seq<Text> {
    let items = items_of(s);
    let n = items.len();
    match s.is {
        Does::Extend(_) => first_names(columns, columns, items, n),
        Does::Project(_) => {
            let names = first_names(columns, Seq::empty(), items, n);
            apart(names, names.len())
        },
        _ => {
            let once = first_names(columns, columns, items, n);
            let names = first_names(columns, columns + untyped(once), items, n);
            apart(names, names.len())
        },
    }
}

/// Whether an item names its column, or is a column: Kusto refuses two of one
/// name, and numbers any other.
pub(in crate::kql) open spec fn says_name(it: Item) -> Option<Text> {
    match it.gives {
        Gives::Named(name, _) => Some(name@),
        Gives::Unnamed(e) => match e.says {
            Says::Name(n) => Some(n.text@),
            _ => None,
        },
        Gives::Several(..) => None,
    }
}

/// Whether Kusto refuses these items: one without an expression, two that
/// say one name, or in `extend` two that come to one name.
pub(in crate::kql) open spec fn refuses_items(columns: Seq<(Text, Type)>, s: Stage) -> bool {
    let items = items_of(s);
    let names = made_names(columns, s);
    ||| exists|k: int| 0 <= k < items.len() && lacks_value(#[trigger] items[k])
    ||| exists|j: int, k: int|
        0 <= j < k < items.len() && says_name(#[trigger] items[j]) is Some && says_name(items[j])
            == says_name(#[trigger] items[k])
    ||| s.is is Extend && exists|j: int, k: int|
        0 <= j < k < names.len() && #[trigger] names[j] == #[trigger] names[k]
}

/// Whether an item names a column and gives it no expression.
pub(in crate::kql) open spec fn lacks_value(it: Item) -> bool {
    match it.gives {
        Gives::Named(_, e) => e is None,
        _ => false,
    }
}

/// Whether an item is `(a, b) = f(…)`, of a function that gives several
/// values: its rows are a box's.
pub(in crate::kql) open spec fn gives_many(s: Stage) -> bool {
    exists|k: int| 0 <= k < items_of(s).len() && (#[trigger] items_of(s)[k]).gives is Several
}

/// Whether `vs` are what the items come to at the row with this number, each
/// asked of the row as it comes to the stage.
pub(in crate::kql) open spec fn items_at(
    q: Asked,
    t: Tabled,
    s: Stage,
    rows: Seq<Record>,
    i: int,
    vs: Seq<Fate<Value>>,
) -> bool
    decreases s, 0nat, 0nat,
{
    let items = match s.is {
        Does::Extend(items) => items@,
        Does::Project(items) => items@,
        Does::Distinct(_, items) => items@,
        _ => Seq::empty(),
    };
    &&& vs.len() == items.len()
    &&& forall|k: int|
        0 <= k < items.len() ==> match items[k].gives {
            Gives::Named(_, Some(e)) => value(at_row(q, t, rows, i), e)(#[trigger] vs[k]),
            Gives::Unnamed(e) => value(at_row(q, t, rows, i), e)(#[trigger] vs[k]),
            _ => false,
        }
}

/// A row with its first `n` items set.
pub(in crate::kql) open spec fn put_items(
    stored: Map<Text, Text>,
    into: Record,
    names: Seq<Text>,
    vs: Seq<Fate<Value>>,
    n: nat,
) -> Record
    decreases n,
{
    if 0 < n <= names.len() && n <= vs.len() {
        set_value(
            stored,
            put_items(stored, into, names, vs, (n - 1) as nat),
            names[n - 1],
            vs[n - 1]->Ok_0,
        )
    } else {
        into
    }
}

/// What a row gives where its items come to `vs`: the row with them
/// (`extend`), or a row of them alone. What stops one of them stops it, and a stop of the
/// run before one of the row, as `outcomes::in_order` has it.
pub(in crate::kql) open spec fn item_row(
    t: Tabled,
    s: Stage,
    row: Record,
    vs: Seq<Fate<Value>>,
) -> Fate<Seq<Record>> {
    let names = made_names(t.columns, s);
    match outcomes::in_order(vs) {
        Err(stop) => Err(stop),
        Ok(_) => Ok(
            seq![
                put_items(
                    t.stored,
                    if s.is is Extend {
                        row
                    } else {
                        Seq::empty()
                    },
                    names,
                    vs,
                    names.len(),
                ),
            ],
        ),
    }
}

/// Whether a row is another one but for columns with no value that it does not have, and
/// lists of one that either has as they came where the other has the element. To KQL a column that is null and one that a row
/// lacks are the same, and [`super::super::read`] says how such a list is read. A column with
/// a `.` in its name has to be there: where it is not, the name reads a part of the column
/// before the `.`.
pub(in crate::kql) open spec fn same_but_nulls(a: Record, b: Record) -> bool {
    &&& in_order(a)
    &&& forall|c: Text| #[trigger]
        as_map(a).contains_key(c) ==> as_map(b).contains_key(c) && (as_map(a)[c] == as_map(b)[c]
            || one(as_map(a)[c]) == as_map(b)[c] || as_map(a)[c] == one(as_map(b)[c]))
    &&& forall|c: Text| #[trigger]
        as_map(b).contains_key(c) && !as_map(a).contains_key(c) ==> one(as_map(b)[c]) is Missing
            && !c.contains('.')
}

/// Whether a row is another one but for the columns that these items name, and of those only as
/// [`same_but_nulls`] has it: `extend a = tostring(a)` may leave a column as the row has it.
pub(in crate::kql) open spec fn same_but_named(items: Seq<Item>, a: Record, b: Record) -> bool {
    &&& same_but_nulls(a, b)
    &&& forall|c: Text|
        !is_named(items, c) ==> #[trigger] as_map(a).contains_key(c) == as_map(b).contains_key(c)
            && (as_map(a).contains_key(c) ==> as_map(a)[c] == as_map(b)[c])
}

/// Whether one of some items gives a column of this name a value.
pub(in crate::kql) open spec fn is_named(items: Seq<Item>, c: Text) -> bool {
    exists|k: int|
        0 <= k < items.len() && ((#[trigger] items[k]).gives matches Gives::Named(name, _) && name@
            == c)
}

/// Whether `g` is the row that a stage makes, `made`: of `extend` that row as it is, or with a
/// column that it gives its own value as it was; of the stages that make a row of their items
/// alone, it may lack a column that is null.
pub(in crate::kql) open spec fn is_made(
    s: Stage,
    g: Fate<Seq<Record>>,
    made: Fate<Seq<Record>>,
) -> bool {
    ||| g == made
    ||| !(s.is is Extend) && match (g, made) {
        (Ok(a), Ok(b)) => a.len() == 1 && b.len() == 1 && same_but_nulls(a[0], b[0]),
        _ => false,
    }
    ||| s.is is Extend && match (g, made) {
        (Ok(a), Ok(b)) => a.len() == 1 && b.len() == 1 && same_but_named(items_of(s), a[0], b[0]),
        _ => false,
    }
}

/// Whether `g` is what the row with this number gives.
pub(in crate::kql) open spec fn made_at(
    q: Asked,
    t: Tabled,
    s: Stage,
    rows: Seq<Record>,
) -> spec_fn(int, Fate<Seq<Record>>) -> bool
    decreases s, 0nat, 1nat,
{
    |i: int, g: Fate<Seq<Record>>|
        exists|vs: Seq<Fate<Value>>|
            items_at(q, t, s, rows, i, vs) && is_made(s, g, #[trigger] item_row(t, s, rows[i], vs))
}

/// What `extend`, `project` and the columns of `distinct` make of rows, row
/// by row.
pub(in crate::kql) open spec fn made_rows(q: Asked, t: Tabled, s: Stage) -> spec_fn(
    Seq<Record>,
) -> Rows
    decreases s, 0nat, 2nat,
{
    |rows: Seq<Record>| row_by_row(rows.len(), made_at(q, t, s, rows))
}

} // verus!
