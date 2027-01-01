//! What `filter`, `columns`, `let`, `sort`, `limit` and `parse` give, and what an expression reads
//! of the whole table.
//!
//! The words in quotation marks are the profile's (`data/catalogs/s1ql/mir/powerquery.toml`). Where
//! no page says, the comment says so. A command that goes row by row gives the rows in any place
//! (`which`): the place of a row in a table says nothing.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_s1ql::hunt::{Flag, Piece, Set, Whole, Window};
#[cfg(verus_keep_ghost)]
use opentide_s1ql::reading::{Against, Part, Says};
#[cfg(verus_keep_ghost)]
use opentide_semantics::aggregate::{mean, summed, total};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::is_order;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{extreme, present};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, listed, one, value_at};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Dialect, Dir, NoMatch, Place};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::super::kind::Kind;
#[cfg(verus_keep_ghost)]
use super::super::super::meaning::{case_of, core, groups, holds, kept, kind_of, mapping, value};
#[cfg(verus_keep_ghost)]
use super::{Flow, Hunted, Row, alike, first_rows, in_turn, on, same_rows, second, seen, taken};

verus! {

// ---- filter
/// `filter x`: "the rows its expression is true of". `alone` is as `meaning::holds` has it.
pub open spec fn filtered(
    s: Hunted,
    part: Part,
    found: Seq<Value>,
    alone: bool,
    before: Flow,
) -> Flow {
    Flow { rows: before.rows.filter(|r: Row| holds(on(s, r.cols, found), part, alone)), ..before }
}

// ---- Names of the columns that a command makes
/// Whether some names can not be the columns of a command: one is empty, one begins with the `$`
/// of a parameter, or two are one. No page says what comes of it.
pub open spec fn unusable(names: Seq<Text>) -> bool {
    ||| exists|i: int|
        0 <= i < names.len() && ((#[trigger] names[i]).len() == 0 || names[i][0] == '$')
    ||| exists|i: int, j: int|
        0 <= i < j < names.len() && #[trigger] names[i] == #[trigger] names[j]
}

/// The names of the assignments of `columns` or `let`.
pub open spec fn set_names(sets: Seq<Set>) -> Seq<Text> {
    sets.map_values(|x: Set| x.name@)
}

/// Whether `columns` is a box: a name that is empty or given twice.
pub open spec fn columns_is_box(sets: Seq<Set>) -> bool {
    unusable(set_names(sets))
}

/// The same of `let`.
pub open spec fn let_is_box(sets: Seq<Set>) -> bool {
    unusable(set_names(sets))
}

/// The names of the columns of a format of `parse`, one for each `$name$`.
pub open spec fn column_names(pieces: Seq<Piece>) -> Seq<Text> {
    pieces.filter(|p: Piece| p is Column).map_values(
        |p: Piece|
            match p {
                Piece::Column(name, _) => name@,
                Piece::Text(_) => Seq::empty(),
            },
    )
}

/// The same of `parse`: no column, more than 32 columns, or a name that is empty or given twice.
pub open spec fn parse_is_box(pieces: Seq<Piece>) -> bool {
    let names = column_names(pieces);
    names.len() == 0 || names.len() > 32 || unusable(names)
}

// ---- What an expression reads of the whole table
/// Whether an expression reads a column that a command made, anywhere in it.
pub open spec fn mentions(of: Part, name: Text) -> bool
    decreases of, 1nat,
{
    match of.says {
        Says::Column(column, _) => column@ == name,
        Says::All(parts) | Says::Any(parts) | Says::Each(_, parts) | Says::Call(
            _,
            _,
            parts,
        ) => some_mentions(parts@, name),
        Says::Not(of) | Says::Minus(of) | Says::Path(of, _) => mentions(*of, name),
        Says::Math(a, _, b) | Says::Either(_, a, b) | Says::Over(_, a, _, b) => mentions(*a, name)
            || mentions(*b, name),
        Says::Choose(when, a, b) => mentions(*when, name) || mentions(*a, name) || mentions(
            *b,
            name,
        ),
        Says::Compare(of, _, Against::Part(with)) => mentions(*of, name) || mentions(*with, name),
        Says::Compare(of, _, Against::List(_)) => mentions(*of, name),
        _ => false,
    }
}

/// Whether one of them does.
pub open spec fn some_mentions(of: Seq<Part>, name: Text) -> bool
    decreases of, 0nat,
{
    exists|i: int| 0 <= i < of.len() && mentions(#[trigger] of[i], name)
}

/// What an aggregate over the table gives of these values: a sum is 0 where there is none, and
/// nulls are left out. The mean, the least and the greatest of no value are null. `None` where a
/// value is a text: the profile says `NaN` of the aggregates of a `group`, and of these no page
/// says.
pub open spec fn over_values(gives: Whole, read: Seq<Value>) -> Option<Value> {
    let numbers = summed(present(read));
    if exists|i: int| 0 <= i < read.len() && (#[trigger] read[i]) is Str {
        None
    } else {
        Some(
            match gives {
                Whole::Count => Value::Int(read.len() as int),
                Whole::Sum => if numbers.len() == 0 {
                    Value::Int(0)
                } else {
                    total(numbers)
                },
                Whole::Mean => if numbers.len() == 0 {
                    Value::Missing
                } else {
                    mean(numbers)
                },
                Whole::Min => extreme(present(read), false),
                Whole::Max => extreme(present(read), true),
            },
        )
    }
}

/// What a window gives over the rows with these numbers; `None` where nothing says: it needs a
/// value and has none to read. A count is the number of the rows, also where it is written with an
/// expression.
pub open spec fn window_value(
    s: Hunted,
    w: Window,
    found: Seq<Value>,
    from: Flow,
    rows: Seq<int>,
) -> Option<Value> {
    if w.gives is Count {
        Some(Value::Int(rows.len() as int))
    } else {
        match w.of {
            None => None,
            Some(of) => over_values(
                w.gives,
                Seq::new(
                    rows.len(),
                    |j: int| one(value(on(s, from.rows[rows[j]].cols, found), of)),
                ),
            ),
        }
    }
}

/// Whether `to`, whose row at `i` is the one at `which[i]` of `from`, has what a window of the rows
/// up to each gives, in this order of the rows.
pub open spec fn window_in(
    s: Hunted,
    w: Window,
    found: Seq<Value>,
    from: Flow,
    to: Flow,
    which: Seq<int>,
    turn: Seq<int>,
) -> bool {
    &&& in_turn(from, turn)
    &&& forall|i: int, p: int|
        #![trigger to.rows[i], turn[p]]
        0 <= i < to.rows.len() && 0 <= p < turn.len() && turn[p] == which[i] ==> (window_value(
            s,
            w,
            found,
            from,
            turn.take(p + 1),
        ) matches Some(v) ==> value_at(to.rows[i].cols, w.column@) == v)
}

/// Whether a row has what a window over the whole table gives, which it reads in some order: of
/// values that are equal, as `1` and `1.0`, each row may be given another.
pub open spec fn window_whole(
    s: Hunted,
    w: Window,
    found: Seq<Value>,
    from: Flow,
    row: Record,
) -> bool {
    exists|turn: Seq<int>| #[trigger]
        is_order(turn, from.rows.len()) && (window_value(s, w, found, from, turn) matches Some(v)
            ==> value_at(row, w.column@) == v)
}

/// Whether the rows have what a window gives. "A window from the first row to each, in the order
/// of the table" (`running_*`) has one order for all of them, ties in any, which may differ from
/// one window to the next; "a window over the whole table" (`overall_*`, `percent_of_total`)
/// reads all rows for each.
pub open spec fn window_held(
    s: Hunted,
    w: Window,
    found: Seq<Value>,
    from: Flow,
    to: Flow,
    which: Seq<int>,
) -> bool {
    if w.so_far {
        exists|turn: Seq<int>| #[trigger] window_in(s, w, found, from, to, which, turn)
    } else {
        forall|i: int|
            0 <= i < to.rows.len() ==> window_whole(s, w, found, from, (#[trigger] to.rows[i]).cols)
    }
}

/// Whether one of these windows is of this step and holds its aggregate under this name.
pub open spec fn set_in(of: Seq<Window>, steps: Seq<nat>, t: nat, name: Text) -> bool {
    exists|k: int| 0 <= k < of.len() && steps[k] == t && (#[trigger] of[k]).column@ == name
}

/// Whether one of these windows, of any step, holds its aggregate under this name.
pub open spec fn is_window(of: Seq<Window>, name: Text) -> bool {
    exists|k: int| 0 <= k < of.len() && (#[trigger] of[k]).column@ == name
}

/// Whether `to` has the rows of `from` in some places, each with the windows of one step beside its
/// own columns: those that a query can name, and the windows of other steps.
pub open spec fn one_step(
    s: Hunted,
    of: Seq<Window>,
    found: Seq<Value>,
    steps: Seq<nat>,
    t: nat,
    from: Flow,
    to: Flow,
    which: Seq<int>,
) -> bool {
    &&& to == (Flow { rows: to.rows, ..from })
    &&& is_order(which, from.rows.len())
    &&& to.rows.len() == from.rows.len()
    &&& forall|i: int|
        0 <= i < to.rows.len() ==> (#[trigger] to.rows[i]).rank == from.rows[which[i]].rank
    &&& forall|i: int, name: Text|
        0 <= i < to.rows.len() && (seen(name) || is_window(of, name)) && !set_in(
            of,
            steps,
            t,
            name,
        ) ==> #[trigger] value_at(
            to.rows[i].cols,
            name,
        ) == value_at(from.rows[which[i]].cols, name)
    &&& forall|k: int|
        0 <= k < of.len() && steps[k] == t ==> window_held(
            s,
            #[trigger] of[k],
            found,
            from,
            to,
            which,
        )
}

/// The same for some places.
pub open spec fn stepped(
    s: Hunted,
    of: Seq<Window>,
    found: Seq<Value>,
    steps: Seq<nat>,
    t: nat,
    from: Flow,
    to: Flow,
) -> bool {
    exists|which: Seq<int>| #[trigger] one_step(s, of, found, steps, t, from, to, which)
}

/// Whether a window comes after another: its expression reads the other's column.
pub open spec fn reads_window(of: Seq<Window>, k: int, j: int) -> bool {
    of[k].of matches Some(part) && mentions(part, of[j].column@)
}

/// Whether the tables go from `before` to `wide` one step at a time. `steps` says in which step each
/// window is made: after those that its expression reads. A step may make none.
pub open spec fn made_in(
    s: Hunted,
    of: Seq<Window>,
    found: Seq<Value>,
    steps: Seq<nat>,
    tables: Seq<Flow>,
) -> bool {
    &&& steps.len() == of.len()
    &&& tables.len() > 0
    &&& forall|k: int| 0 <= k < of.len() ==> #[trigger] steps[k] + 1 < tables.len()
    &&& forall|k: int, j: int|
        0 <= k < of.len() && 0 <= j < of.len() && #[trigger] reads_window(of, k, j) ==> steps[j]
            < steps[k]
    &&& forall|t: nat|
        t + 1 < tables.len() ==> #[trigger] stepped(
            s,
            of,
            found,
            steps,
            t,
            tables[t as int],
            tables[t as int + 1],
        )
}

/// What the expressions of a command read of the whole table, each beside the row's own columns. The
/// rows, their ranks and what is known of the table stay.
pub open spec fn widened(
    s: Hunted,
    of: Seq<Window>,
    found: Seq<Value>,
    before: Flow,
    wide: Flow,
) -> bool {
    exists|steps: Seq<nat>, tables: Seq<Flow>| #[trigger]
        made_in(s, of, found, steps, tables) && tables[0] == before && tables.last() == wide
}

// ---- columns
/// Whether a row has the columns of `columns` of another, and no other that a query can name.
/// A name that only copies is `kept`.
pub open spec fn columns_row(
    s: Hunted,
    sets: Seq<Set>,
    found: Seq<Value>,
    from: Row,
    to: Row,
) -> bool {
    &&& to.rank == from.rank
    &&& forall|k: int|
        0 <= k < sets.len() ==> value_at(to.cols, (#[trigger] sets[k]).name@) == kept(
            on(s, from.cols, found),
            sets[k].value,
        )
    &&& forall|name: Text|
        seen(name) && !set_names(sets).contains(name) ==> #[trigger] value_at(to.cols, name)
            == Value::Missing
}

/// Whether the rows of `after` are those of `wide` at these places, as `columns` makes them.
pub open spec fn columns_rows(
    s: Hunted,
    sets: Seq<Set>,
    found: Seq<Value>,
    wide: Flow,
    after: Flow,
    which: Seq<int>,
) -> bool {
    &&& is_order(which, wide.rows.len())
    &&& after.rows.len() == wide.rows.len()
    &&& forall|i: int|
        0 <= i < after.rows.len() ==> columns_row(
            s,
            sets,
            found,
            wide.rows[which[i]],
            #[trigger] after.rows[i],
        )
}

/// `columns a, b = x`: "a map that keeps only the columns it names". The order stays; the rows
/// are no events any more, and `timestamp` is no longer the event's own.
pub open spec fn columns(
    s: Hunted,
    sets: Seq<Set>,
    found: Seq<Value>,
    wide: Flow,
    after: Flow,
) -> bool {
    &&& after == (Flow { rows: after.rows, events: false, clock: false, ..wide })
    &&& exists|which: Seq<int>| #[trigger] columns_rows(s, sets, found, wide, after, which)
}

// ---- let
/// The elements that `expand` makes rows of: an empty array and a null have none (measured).
pub open spec fn elements_of(v: Value) -> Seq<Value> {
    if v is Missing {
        Seq::empty()
    } else {
        listed(v)
    }
}

/// Whether a name is one that a `let` expands.
pub open spec fn is_expanded(expand: Seq<String>, name: Text) -> bool {
    exists|j: int| 0 <= j < expand.len() && (#[trigger] expand[j])@ == name
}

/// Whether one of the assignments is expanded.
pub open spec fn expands(sets: Seq<Set>, expand: Seq<String>) -> bool {
    exists|k: int| 0 <= k < sets.len() && is_expanded(expand, (#[trigger] sets[k]).name@)
}

/// Whether the row at `a` gives a row for the element at `e`. Without `expand` each row gives one.
/// Several expanded columns are read side by side, so there are as many as the longest has.
pub open spec fn gives_row(
    s: Hunted,
    sets: Seq<Set>,
    expand: Seq<String>,
    found: Seq<Value>,
    rows: Seq<Row>,
    a: int,
    e: int,
) -> bool {
    &&& 0 <= a < rows.len()
    &&& if expands(sets, expand) {
        &&& 0 <= e
        &&& exists|k: int|
            0 <= k < sets.len() && is_expanded(expand, (#[trigger] sets[k]).name@) && e
                < elements_of(value(on(s, rows[a].cols, found), sets[k].value)).len()
    } else {
        e == 0
    }
}

/// Whether these are the rows and elements that give a row, each once.
pub open spec fn every_element(
    s: Hunted,
    sets: Seq<Set>,
    expand: Seq<String>,
    found: Seq<Value>,
    rows: Seq<Row>,
    origin: Seq<(int, int)>,
) -> bool {
    &&& origin.no_duplicates()
    &&& forall|i: int|
        0 <= i < origin.len() ==> gives_row(
            s,
            sets,
            expand,
            found,
            rows,
            (#[trigger] origin[i]).0,
            origin[i].1,
        )
    &&& forall|a: int, e: int|
        #[trigger] gives_row(s, sets, expand, found, rows, a, e) ==> origin.contains((a, e))
}

/// What an assignment of `let` gives the row of the element at `e`. It reads the row before the
/// command. An expanded name holds the element, `missing` where its array is shorter than another.
pub open spec fn assigned_value(
    s: Hunted,
    set: Set,
    expand: Seq<String>,
    found: Seq<Value>,
    row: Record,
    e: int,
) -> Value {
    if is_expanded(expand, set.name@) {
        let all = elements_of(value(on(s, row, found), set.value));
        if e < all.len() {
            one(all[e])
        } else {
            Value::Missing
        }
    } else {
        kept(on(s, row, found), set.value)
    }
}

/// Whether a row is another with the columns of `let` beside its own.
pub open spec fn assigned_row(
    s: Hunted,
    sets: Seq<Set>,
    expand: Seq<String>,
    found: Seq<Value>,
    from: Row,
    e: int,
    to: Row,
) -> bool {
    &&& to.rank == from.rank
    &&& forall|k: int|
        0 <= k < sets.len() ==> value_at(to.cols, (#[trigger] sets[k]).name@) == assigned_value(
            s,
            sets[k],
            expand,
            found,
            from.cols,
            e,
        )
    &&& forall|name: Text|
        seen(name) && !set_names(sets).contains(name) ==> #[trigger] value_at(to.cols, name)
            == value_at(from.cols, name)
}

/// Whether the rows of `after` come from these rows and elements of `wide`.
pub open spec fn assigned_rows(
    s: Hunted,
    sets: Seq<Set>,
    expand: Seq<String>,
    found: Seq<Value>,
    wide: Flow,
    after: Flow,
    origin: Seq<(int, int)>,
) -> bool {
    &&& every_element(s, sets, expand, found, wide.rows, origin)
    &&& after.rows.len() == origin.len()
    &&& forall|i: int|
        0 <= i < after.rows.len() ==> assigned_row(
            s,
            sets,
            expand,
            found,
            wide.rows[origin[i].0],
            origin[i].1,
            #[trigger] after.rows[i],
        )
}

/// `let a = x`, and `expand`: "a map that adds its columns; an expand() at the top of one gives a
/// row for each element". The order stays and the rows are still events; `timestamp` is no longer
/// the event's own where it is set.
pub open spec fn assigned(
    s: Hunted,
    sets: Seq<Set>,
    expand: Seq<String>,
    found: Seq<Value>,
    wide: Flow,
    after: Flow,
) -> bool {
    &&& after == (Flow {
        rows: after.rows,
        clock: wide.clock && !set_names(sets).contains("timestamp"@),
        ..wide
    })
    &&& exists|origin: Seq<(int, int)>| #[trigger]
        assigned_rows(s, sets, expand, found, wide, after, origin)
}

// ---- sort
/// What a value is ordered as: "texts ignoring letter case", in lower case by the case mapping
/// that is open (`case-mapping`). A text is what is known to be one, or, of no known kind, a value
/// that is one.
pub open spec fn rank_value(s: Hunted, kind: Option<Kind>, v: Value) -> Value {
    if kind == Some(Kind::Text) || (kind is None && v is Str) {
        let case = mapping(on(s, Seq::empty(), Seq::empty()));
        core(s.env, means::Function::Lower { case: means::Choice::Set(case) }, seq![v])
    } else {
        v
    }
}

/// How each key of a `sort` is ordered: "ascending unless a key has -", and "where it [a null]
/// stands in a sort is open" (`null-order`: first, else last).
pub open spec fn sort_ways(s: Hunted, keys: Seq<(Part, bool)>) -> Seq<(Dir, Place)> {
    Seq::new(
        keys.len(),
        |k: int|
            (
                if keys[k].1 {
                    Dir::Desc
                } else {
                    Dir::Asc
                },
                if second(s, "null-order"@) {
                    Place::Last
                } else {
                    Place::First
                },
            ),
    )
}

/// What a row stands by after a `sort`.
pub open spec fn sort_rank(
    s: Hunted,
    keys: Seq<(Part, bool)>,
    found: Seq<Value>,
    row: Record,
) -> Seq<Value> {
    // "a list of one value is that value in every key".
    Seq::new(
        keys.len(),
        |k: int| one(rank_value(s, kind_of(keys[k].0), kept(on(s, row, found), keys[k].0))),
    )
}

/// Whether a row is another as `sort` leaves it.
pub open spec fn sorted_row(
    s: Hunted,
    keys: Seq<(Part, bool)>,
    found: Seq<Value>,
    from: Row,
    to: Row,
) -> bool {
    &&& alike(to.cols, from.cols)
    &&& to.rank == sort_rank(s, keys, found, from.cols)
}

/// Whether the rows of `after` are those of `wide` at these places, ranked anew.
pub open spec fn sorted_rows(
    s: Hunted,
    keys: Seq<(Part, bool)>,
    found: Seq<Value>,
    wide: Flow,
    after: Flow,
    which: Seq<int>,
) -> bool {
    &&& is_order(which, wide.rows.len())
    &&& after.rows.len() == wide.rows.len()
    &&& forall|i: int|
        0 <= i < after.rows.len() ==> sorted_row(
            s,
            keys,
            found,
            wide.rows[which[i]],
            #[trigger] after.rows[i],
        )
}

/// `sort a, -b`: "sort orders the table". Its rows are the same, ranked by the keys; they are no
/// events any more.
pub open spec fn sorted(
    s: Hunted,
    keys: Seq<(Part, bool)>,
    found: Seq<Value>,
    wide: Flow,
    after: Flow,
) -> bool {
    &&& after == (Flow {
        rows: after.rows,
        ways: sort_ways(s, keys),
        sorted: true,
        events: false,
        ..wide
    })
    &&& exists|which: Seq<int>| #[trigger] sorted_rows(s, keys, found, wide, after, which)
}

// ---- limit
/// How many rows a `limit` keeps at most: "limit keeps 10 rows where it names no number", and
/// "never more than 100,000", which "nolimit raises".
pub open spec fn most(s: Hunted, number: Option<u32>) -> nat {
    let n: nat = match number {
        Some(n) => n as nat,
        None => 10,
    };
    if !s.nolimit && n > 100_000 {
        100_000
    } else {
        n
    }
}

/// `limit 5`: "the first rows of the table's order". They are no events any more.
pub open spec fn limited(s: Hunted, number: Option<u32>, before: Flow, after: Flow) -> bool {
    &&& first_rows(before, most(s, number), Flow { events: before.events, ..after })
    &&& !after.events
}

// ---- parse
/// Whether a format has a column without a flag.
pub open spec fn has_unsaid(pieces: Seq<Piece>) -> bool {
    exists|i: int|
        0 <= i < pieces.len() && (#[trigger] pieces[i] matches Piece::Column(_, Flag::Unsaid))
}

/// The pattern that a column of a format takes. `$name=digits$` is `\d+`. Which characters an
/// identifier takes is open (`identifier-pattern`: `\w+`, else a letter or `_` and then any of
/// those and digits), and so is what `$name$` matches (`placeholder`: as little as may be, at the
/// end of the format all; else no white space). Where a format has both, the answer to
/// `placeholder` is that of both.
pub open spec fn column_pattern(s: Hunted, pieces: Seq<Piece>, flag: Flag, last: bool) -> Text {
    match flag {
        Flag::Digits => "\\d+"@,
        Flag::Identifier => {
            let other = if has_unsaid(pieces) {
                second(s, "placeholder"@)
            } else {
                second(s, "identifier-pattern"@)
            };
            if other {
                "[A-Za-z_][A-Za-z0-9_]*"@
            } else {
                "\\w+"@
            }
        },
        Flag::Unsaid => if second(s, "placeholder"@) {
            "\\S*"@
        } else if last {
            ".*"@
        } else {
            ".*?"@
        },
        Flag::Regex(pattern) => pattern@,
    }
}

/// What a part of a format is in the regular expression: a text is itself, and a column a group.
pub open spec fn piece_pattern(s: Hunted, pieces: Seq<Piece>, i: int) -> Text {
    match pieces[i] {
        Piece::Text(text) => text@,
        Piece::Column(_, flag) => "("@ + column_pattern(s, pieces, flag, i == pieces.len() - 1)
            + ")"@,
    }
}

/// The regular expression of the first `n` parts of a format.
pub open spec fn format_pattern(s: Hunted, pieces: Seq<Piece>, n: nat) -> Text
    decreases n,
{
    if n == 0 || n > pieces.len() {
        Seq::empty()
    } else {
        format_pattern(s, pieces, (n - 1) as nat) + piece_pattern(s, pieces, n - 1)
    }
}

/// How many groups a part of a format has: a column is one, and has those of its flag's pattern.
pub open spec fn groups_of(piece: Piece) -> nat {
    match piece {
        Piece::Text(text) => groups(text@),
        Piece::Column(_, Flag::Regex(pattern)) => groups(pattern@) + 1,
        Piece::Column(..) => 1,
    }
}

/// How many the first `n` parts have.
pub open spec fn groups_before(pieces: Seq<Piece>, n: nat) -> nat
    decreases n,
{
    if n == 0 || n > pieces.len() {
        0
    } else {
        groups_before(pieces, (n - 1) as nat) + groups_of(pieces[n - 1])
    }
}

/// The number of the group of the column at `i`: one more than the groups before it, those inside
/// a text or the pattern of a flag too.
pub open spec fn group_at(pieces: Seq<Piece>, i: int) -> nat {
    groups_before(pieces, i as nat) + 1
}

/// What the column at `i` takes of a text: "a capture for each $name$ of one regular expression
/// made of the format, which ignores letter case", in Java's dialect; `missing` where it does not
/// match.
pub open spec fn captured_at(s: Hunted, pieces: Seq<Piece>, i: int, v: Value) -> Value {
    core(
        s.env,
        means::Function::Capture {
            pattern: format_pattern(s, pieces, pieces.len()),
            flags: Seq::empty(),
            dialect: means::Choice::Set(Dialect::Java),
            case: means::Choice::Set(case_of(on(s, Seq::empty(), Seq::empty()), false)),
            group: Some(means::CaptureGroup::Number(group_at(pieces, i))),
            no_match: means::Choice::Set(NoMatch::Missing),
            all: means::Choice::Set(false),
            max: None,
        },
        seq![v],
    )
}

/// Whether the part at `i` is a column, and a row holds under its name what it takes of `v`.
pub open spec fn takes(s: Hunted, pieces: Seq<Piece>, i: int, v: Value, row: Record) -> bool {
    match pieces[i] {
        Piece::Column(name, _) => value_at(row, name@) == captured_at(s, pieces, i, v),
        Piece::Text(_) => true,
    }
}

/// Whether a row is another with the columns of a format beside its own.
pub open spec fn parsed_row(
    s: Hunted,
    text: Part,
    pieces: Seq<Piece>,
    found: Seq<Value>,
    from: Row,
    to: Row,
) -> bool {
    let v = value(on(s, from.cols, found), text);
    &&& to.rank == from.rank
    &&& forall|i: int|
        #![trigger pieces[i]]
        0 <= i < pieces.len() ==> takes(s, pieces, i, v, to.cols)
    &&& forall|name: Text|
        seen(name) && !column_names(pieces).contains(name) ==> #[trigger] value_at(to.cols, name)
            == value_at(from.cols, name)
}

/// Whether the rows of `after` are those of `wide` at these places, parsed.
pub open spec fn parsed_rows(
    s: Hunted,
    text: Part,
    pieces: Seq<Piece>,
    found: Seq<Value>,
    wide: Flow,
    after: Flow,
    which: Seq<int>,
) -> bool {
    &&& is_order(which, wide.rows.len())
    &&& after.rows.len() == wide.rows.len()
    &&& forall|i: int|
        0 <= i < after.rows.len() ==> parsed_row(
            s,
            text,
            pieces,
            found,
            wide.rows[which[i]],
            #[trigger] after.rows[i],
        )
}

/// `parse "…" from x`. The order stays and the rows are still events; `timestamp` is no longer the
/// event's own where a column has that name.
pub open spec fn parsed(
    s: Hunted,
    text: Part,
    pieces: Seq<Piece>,
    found: Seq<Value>,
    wide: Flow,
    after: Flow,
) -> bool {
    &&& after == (Flow {
        rows: after.rows,
        clock: wide.clock && !column_names(pieces).contains("timestamp"@),
        ..wide
    })
    &&& exists|which: Seq<int>| #[trigger] parsed_rows(s, text, pieces, found, wide, after, which)
}

} // verus!

#[cfg(verus_keep_ghost)]
mod checks {
    use super::*;

    verus! {

    /// `limit 1` of two rows without an order may give the second, and not both.
    proof fn limit_one(s: Hunted, a: Row, b: Row)
        requires
            a.rank.len() == 0,
            b.rank.len() == 0,
        ensures
            ({
                let before = Flow {
                    rows: seq![a, b],
                    ways: Seq::empty(),
                    sorted: false,
                    events: true,
                    clock: true,
                };
                &&& limited(s, Some(1u32), before, Flow { rows: seq![b], events: false, ..before })
                &&& !limited(s, Some(1u32), before, Flow { events: false, ..before })
            }),
    {
        let before = Flow {
            rows: seq![a, b],
            ways: Seq::empty(),
            sorted: false,
            events: true,
            clock: true,
        };
        let turn = seq![1int, 0int];
        assert(is_order(turn, 2));
        assert(in_turn(before, turn));
        assert(taken(before.rows, turn, 1) =~= seq![b]);
        assert(same_rows(seq![b], taken(before.rows, turn, 1)));
    }

    /// A `limit` without a number keeps 10 rows.
    proof fn limit_unsaid(s: Hunted)
        ensures
            most(s, None) == 10,
    {
    }

    /// A count over the whole of a table of two rows is 2 on each: 1 is refused.
    proof fn count_refused(s: Hunted, w: Window, from: Flow, to: Flow, which: Seq<int>)
        requires
            w.gives is Count,
            !w.so_far,
            from.rows.len() == 2,
            to.rows.len() == 2,
            is_order(which, 2),
            value_at(to.rows[0].cols, w.column@) == Value::Int(1),
        ensures
            !window_held(s, w, Seq::empty(), from, to, which),
    {
        assert forall|turn: Seq<int>| !#[trigger] window_in(
            s,
            w,
            Seq::empty(),
            from,
            to,
            which,
            turn,
        ) by {
            if window_in(s, w, Seq::empty(), from, to, which, turn) {
                assert(turn.len() == 2);
                assert(turn[0] != turn[1]);
                assert(0 <= turn[0] < 2 && 0 <= turn[1] < 2);
                assert(0 <= which[0] < 2);
                let p: int = if turn[0] == which[0] {
                    0
                } else {
                    1
                };
                assert(turn[p] == which[0]);
                let _ = to.rows[0];
                assert(window_value(s, w, Seq::empty(), from, turn) == Some(Value::Int(2)));
            }
        }
    }

    /// A number is ranked as it is, and a format without a column is a box.
    proof fn small_things(s: Hunted)
        ensures
            rank_value(s, None, Value::Int(3)) == Value::Int(3),
            parse_is_box(Seq::empty()),
            !columns_is_box(Seq::empty()),
    {
        reveal(Seq::filter);
        assert(column_names(Seq::empty()).len() == 0);
    }

    } // verus!
}
