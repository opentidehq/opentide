//! What each plan node does with its inputs' tables (specs/mir.md, "Plans").

use vstd::prelude::*;

use crate::aggregate::*;
use crate::env::*;
use crate::keys::*;
use crate::module::Agg;
use crate::number::*;
use crate::truth::Truth;
use crate::value::*;
use crate::words::*;

verus! {

/// "In a name, `*` is any run of characters."
pub open spec fn fits_name(pattern: Text, source: Text) -> bool
    decreases pattern.len(), source.len(),
{
    if pattern.len() == 0 {
        source.len() == 0
    } else if pattern[0] == '*' {
        fits_name(pattern.skip(1), source) || (source.len() > 0 && fits_name(
            pattern,
            source.skip(1),
        ))
    } else {
        source.len() > 0 && source[0] == pattern[0] && fits_name(pattern.skip(1), source.skip(1))
    }
}

/// "And one that starts with `-` leaves out the sources it matches."
pub open spec fn named(names: Seq<Text>, source: Text) -> bool {
    let leaves_out = |n: Text| n.len() > 0 && n[0] == '-';
    &&& exists|i: int|
        0 <= i < names.len() && !leaves_out(names[i]) && fits_name(#[trigger] names[i], source)
    &&& !exists|i: int|
        0 <= i < names.len() && leaves_out(names[i]) && fits_name(
            (#[trigger] names[i]).skip(1),
            source,
        )
}

/// The columns of a stored row: "a field […] that is null is a column the row
/// lacks".
pub open spec fn stored(fields: Record) -> Record {
    fields.filter(|c: (Text, Value)| !(c.1 is Missing))
}

/// The row of an event: its fields, "and four columns of the module's own".
pub open spec fn event_row(v: Event) -> Record {
    with(
        with(
            with(
                with(stored(v.fields), "$time"@, Value::Time(v.time)),
                "$arrived"@,
                Value::Time(v.arrived),
            ),
            "$id"@,
            Value::Str(v.id),
        ),
        "$source"@,
        Value::Str(v.source),
    )
}

/// "One row per event of the named sources whose clock is in the window."
pub open spec fn source(
    events: Seq<Event>,
    names: Seq<Text>,
    clock: Clock,
    from: Value,
    to: Value,
    edges: Edges,
) -> Table {
    let read = |v: Event|
        {
            let at = if clock is Time {
                v.time
            } else {
                v.arrived
            };
            &&& named(names, v.source)
            &&& match one(from) {
                Value::Time(t) => t < at || (t == at && first_in(edges)),
                _ => true,
            }
            &&& match one(to) {
                Value::Time(t) => at < t || (t == at && last_in(edges)),
                _ => true,
            }
        };
    events.filter(read).map_values(
        |v: Event| Tuple { row: event_row(v), behind: Set::empty().insert(v.id) },
    )
}

/// Rows no event stands behind.
pub open spec fn unbacked(rows: Seq<Record>) -> Table {
    rows.map_values(|row: Record| Tuple { row, behind: Set::empty() })
}

/// "The rows whose predicate is true."
#[verifier::opaque_outside_module]
pub open spec fn filter(table: Table, says: Says, at: Scope) -> Fate<Table> {
    match passing(says, table, all_rows(table), at) {
        Ok(rows) => Ok(those(table, rows)),
        Err(stop) => Err(stop),
    }
}

/// Whether a `map` names a column: "when `keep` lists it or a pattern of
/// `keep_like` matches it". A pattern "is compared with the whole name of a
/// column", and "never matches one of the module's own columns".
pub open spec fn names_it(of: crate::module::Naming, column: Text) -> bool {
    ||| of.names.contains(column)
    ||| !own(column) && exists|i: int|
        0 <= i < of.like.len() && fits_name(#[trigger] of.like[i], column)
}

/// The columns that stay: "`keep` lists the only input columns that stay,
/// `drop` those that go".
pub open spec fn staying(
    row: Record,
    keep: Option<crate::module::Naming>,
    drop: crate::module::Naming,
) -> Record {
    row.filter(
        |c: (Text, Value)|
            !names_it(drop, c.0) && match keep {
                Some(of) => names_it(of, c.0),
                None => true,
            },
    )
}

/// "Each row with the new columns. […] set columns always stay."
#[verifier::opaque_outside_module]
pub open spec fn map(
    table: Table,
    sets: Sets,
    keep: Option<crate::module::Naming>,
    drop: crate::module::Naming,
    at: Scope,
) -> Fate<Table> {
    each_row(
        table.len(),
        |i: int|
            {
                let t = table[i];
                match read_all(sets.map_values(|s: (Text, Reads)| s.1), at.on(i as nat, t.row)) {
                    Err(stop) => Err(stop),
                    Ok(values) => Ok(
                        seq![
                            Tuple {
                                row: over(
                                    staying(t.row, keep, drop),
                                    Seq::new(sets.len(), |k: int| (sets[k].0, values[k])),
                                ),
                                ..t
                            },
                        ],
                    ),
                }
            },
    )
}

/// The longest of some lists.
pub open spec fn longest(lists: Seq<Seq<Value>>) -> nat
    decreases lists.len(),
{
    if lists.len() == 0 {
        0
    } else {
        let (a, b) = (longest(lists.drop_last()), lists.last().len());
        if a < b {
            b
        } else {
            a
        }
    }
}

/// The rows one row gives: "one row per element of a list column; a value that
/// is no list is one element. Several columns are read in step, the shorter
/// ones padded with `missing`".
pub open spec fn expanded(
    t: Tuple,
    columns: Seq<(Text, Text)>,
    index: Option<Text>,
    missing: DropKeep,
    empty: DropKeep,
    maps: Maps,
) -> Table {
    let values = columns.map_values(|c: (Text, Text)| column(Value::Map(t.row), c.0));
    let lists = values.map_values(
        |v: Value|
            match v {
                Value::Missing => Seq::empty(),
                Value::Map(r) => if maps is Entries {
                    r.map_values(|x: (Text, Value)| Value::Map(seq![x]))
                } else {
                    seq![v]
                },
                _ => listed(v),
            },
    );
    let some_missing = exists|i: int| 0 <= i < values.len() && (#[trigger] values[i]) is Missing;
    let many = longest(lists);
    let stays = if some_missing {
        missing is Keep
    } else {
        empty is Keep
    };
    let many = if many == 0 && stays {
        1
    } else {
        many
    };
    Seq::new(
        many,
        |i: int|
            {
                let new = Seq::new(
                    columns.len(),
                    |c: int|
                        (
                            columns[c].1,
                            if i < lists[c].len() {
                                one(lists[c][i])
                            } else {
                                Value::Missing
                            },
                        ),
                );
                let row = over(t.row, new);
                Tuple {
                    row: match index {
                        Some(name) => with(row, name, Value::Int(i)),
                        None => row,
                    },
                    ..t
                }
            },
    )
}

/// "One row per window `[start, start + size)`, start on the grid `origin +
/// k·step`, that holds the row's time."
#[verifier::opaque_outside_module]
pub open spec fn hop(
    table: Table,
    time: Reads,
    size: int,
    step: int,
    origin: int,
    partial: DropKeep,
    run: Run,
    names: (Text, Text),
    at: Scope,
) -> Fate<Table> {
    each_row(
        table.len(),
        |i: int|
            {
                let t = table[i];
                match time(at.on(i as nat, t.row)) {
                    Err(stop) => Err(stop),
                    Ok(v) => match one(v) {
                        Value::Time(when) if step > 0 && size > 0 => {
                            let (low, high) = (
                                down(when - size - origin, step) + 1,
                                down(when - origin, step),
                            );
                            let windows = Seq::new(
                                if high < low {
                                    0
                                } else {
                                    (high - low + 1) as nat
                                },
                                |k: int| origin + (low + k) * step,
                            );
                            // "`drop` for a language that does not judge a window
                            // that reaches past what the run reads."
                            let judged = windows.filter(
                                |start: int|
                                    partial is Keep || ((run.start matches Some(s) ==> s <= start)
                                        && (run.end matches Some(e) ==> start + size <= e)),
                            );
                            Ok(
                                judged.map_values(
                                    |start: int|
                                        Tuple {
                                            row: with(
                                                with(t.row, names.0, Value::Time(start)),
                                                names.1,
                                                Value::Time(start + size),
                                            ),
                                            ..t
                                        },
                                ),
                            )
                        },
                        _ => Ok(Seq::empty()),
                    },
                }
            },
    )
}

/// "Every row of every input; the tag column holds the input's number, from
/// 0."
#[verifier::opaque_outside_module]
pub open spec fn union(tables: Seq<Table>, tag: Option<Text>) -> Table {
    Seq::new(
        tables.len(),
        |i: int|
            tables[i].map_values(
                |t: Tuple|
                    match tag {
                        Some(name) => Tuple { row: with(t.row, name, Value::Int(i)), ..t },
                        None => t,
                    },
            ),
    ).flatten()
}

/// The aggregates over some rows, as columns. The node's one order of its rows
/// is picked at `turn`.
pub open spec fn aggregates(
    e: Env,
    aggs: Seq<AggregateOf>,
    table: Table,
    rows: Seq<int>,
    turn: Site,
    at: Scope,
) -> Fate<Record> {
    match each(aggs.len(), |i: int| aggregate(e, aggs[i], table, rows, turn, at)) {
        Err(stop) => Err(stop),
        Ok(values) => Ok(Seq::new(aggs.len(), |i: int| (aggs[i].agg.name, values[i]))),
    }
}

/// "One row per combination of keys: the keys and the aggregates."
#[verifier::opaque_outside_module]
pub open spec fn group(
    e: Env,
    table: Table,
    names: Seq<Text>,
    by: KeyedBy,
    aggs: Seq<AggregateOf>,
    max_groups: Option<nat>,
    past: Option<PastGroups>,
    on_empty: Option<OnEmpty>,
    at: Scope,
) -> Fate<Table> {
    match grouped_by(by, table, at.part(0), table.len()) {
        Err(stop) => Err(stop),
        Ok(found) => {
            let alone = found.alone.map_values(
                |i: int| Group { values: Seq::empty(), rows: seq![i] },
            );
            let all = found.groups + alone;
            // "With no keys, all rows are one group, and `on_empty` says whether
            // no input still gives a row."
            let all = if all.len() == 0 && names.len() == 0 && on_empty == Some(OnEmpty::Row) {
                seq![Group { values: Seq::empty(), rows: Seq::empty() }]
            } else {
                all
            };
            // "Past `max_groups` the engine picks the groups that stay, and with
            // `partial` these may lack rows."
            let (kept, may_lack) = match max_groups {
                Some(most) if most < all.len() => (
                    shuffled(e, at.site.at(Crumb::Part(1)), all).take(most as int),
                    past == Some(PastGroups::Partial),
                ),
                _ => (all, false),
            };
            each_row(
                kept.len(),
                |k: int|
                    {
                        let g = kept[k];
                        let here = at.part(2).part(k as nat);
                        let rows = if may_lack {
                            some_of(e, here.site, g.rows)
                        } else {
                            g.rows
                        };
                        // A row that stands alone has its own key's values.
                        let values = if g.values.len() < names.len() && g.rows.len() == 1 {
                            read_all(
                                by.terms,
                                at.part(0).on(g.rows[0] as nat, table[g.rows[0]].row),
                            )
                        } else {
                            Ok(g.values)
                        };
                        let own = at.part(3).part(k as nat);
                        match both(values, aggregates(e, aggs, table, rows, at.part(3).site, own)) {
                            Err(stop) => Err(stop),
                            Ok((values, more)) => Ok(
                                seq![
                                    Tuple {
                                        row: over(
                                            over(
                                                Seq::empty(),
                                                Seq::new(
                                                    names.len(),
                                                    |c: int| (names[c], with_ints(values[c])),
                                                ),
                                            ),
                                            more,
                                        ),
                                        behind: behind(those(table, rows)),
                                    },
                                ],
                            ),
                        }
                    },
            )
        },
    }
}

/// Some of the rows, one or more, as the engine picks: those before the first
/// that its order of one row more puts at the end.
pub open spec fn some_of(e: Env, site: Site, rows: Seq<int>) -> Seq<int> {
    let order = picked(e, site, rows.len() + 1);
    let end = order.index_of(rows.len() as int);
    let stay = order.take(end).map_values(|i: int| rows[i]);
    if 0 < end <= rows.len() {
        stay
    } else {
        rows
    }
}

/// A predicate that may be left out, on a row.
pub open spec fn holds_on(says: Option<Says>, table: Table, row: int, at: Scope) -> Fate<bool> {
    match says {
        None => Ok(false),
        Some(says) => match says(at.on(row as nat, table[row].row)) {
            Ok(t) => Ok(t is True),
            Err(stop) => Err(stop),
        },
    }
}

/// The parts a partition falls into: it "starts again before a row for which
/// `before` is true, and after one for which `after` is". "A `window` whose
/// `reset` it stops for a row leaves out that row alone."
pub open spec fn parts(
    table: Table,
    rows: Seq<Placed>,
    before: Option<Says>,
    after: Option<Says>,
    at: Scope,
) -> Fate<Seq<Seq<Placed>>>
    decreases rows.len(),
{
    if rows.len() == 0 {
        Ok(seq![Seq::empty()])
    } else {
        let last = rows.last();
        match parts(table, rows.drop_last(), before, after, at) {
            Err(stop) => Err(stop),
            Ok(done) => match both(
                holds_on(before, table, last.row, at.part(0)),
                holds_on(after, table, last.row, at.part(1)),
            ) {
                Err(Stop::Row) => Ok(done),
                Err(stop) => Err(stop),
                Ok((b, a)) => {
                    let open = if b {
                        done.push(seq![last])
                    } else {
                        done.drop_last().push(done.last().push(last))
                    };
                    Ok(
                        if a {
                            open.push(Seq::empty())
                        } else {
                            open
                        },
                    )
                },
            },
        }
    }
}

/// A frame, its term by what it reads.
pub ghost struct FrameOf {
    /// "From the row at distance a to the row at distance b, counted from this
    /// one"; `None` for no limit.
    pub rows: (Option<int>, Option<int>),
    /// "Rows whose term is from a to b away from this row's."
    pub span: Option<(Reads, Option<Value>, Option<Value>, Edges)>,
}

/// Whether a value is from `low` to `high` away from another. Of a row that a
/// limit of the other kind measures, "none is in its frame".
pub open spec fn near_by(
    from: Value,
    to: Value,
    low: Option<Value>,
    high: Option<Value>,
    edges: Edges,
) -> bool {
    match distance(from, to) {
        None => false,
        Some(away) => {
            &&& match low {
                None => true,
                Some(low) => measures(low, from) && match against(away, low) {
                    Order::Before => false,
                    Order::Tied => first_in(edges),
                    Order::After => true,
                },
            }
            &&& match high {
                None => true,
                Some(high) => measures(high, from) && match against(away, high) {
                    Order::Before => true,
                    Order::Tied => last_in(edges),
                    Order::After => false,
                },
            }
        },
    }
}

/// The rows of a part that the frame of its row `i` holds.
pub open spec fn framed(frame: FrameOf, table: Table, part: Seq<Placed>, i: int, at: Scope) -> Fate<
    Seq<int>,
> {
    let clamp = |n: int|
        if n < 0 {
            0
        } else if n > part.len() {
            part.len() as int
        } else {
            n
        };
    let from = match frame.rows.0 {
        Some(a) => clamp(i + a),
        None => 0,
    };
    let to = match frame.rows.1 {
        Some(b) => clamp(i + b + 1),
        None => part.len() as int,
    };
    let near = if from <= to {
        part.subrange(from, to)
    } else {
        Seq::empty()
    }.map_values(|p: Placed| p.row);
    match frame.span {
        None => Ok(near),
        Some((of, low, high, edges)) => match of(
            at.on(part[i].row as nat, table[part[i].row].row),
        ) {
            Err(stop) => Err(stop),
            Ok(here) => each_row(
                near.len(),
                |k: int|
                    match of(at.on(near[k] as nat, table[near[k]].row)) {
                        Err(stop) => Err(stop),
                        Ok(there) => Ok(
                            if near_by(here, there, low, high, edges) {
                                seq![near[k]]
                            } else {
                                Seq::empty()
                            },
                        ),
                    },
            ),
        },
    }
}

/// An aggregate of a `window`, for the row `i` of a part. The node's one order
/// of its rows is picked at `turn`.
pub open spec fn windowed(
    e: Env,
    a: AggregateOf,
    frame: FrameOf,
    order: Seq<By>,
    table: Table,
    part: Seq<Placed>,
    i: int,
    turn: Site,
    at: Scope,
) -> Fate<Value> {
    // "`missing` where there is no such row, where its `of` is `missing`, and
    // where a box dropped it."
    let there = |j: int|
        match a.of {
            Some(of) if 0 <= j < part.len() => match of(
                own_scope(a.agg, at.part(1)).on(part[j].row as nat, table[part[j].row].row),
            ) {
                Err(Stop::Row) => Ok(Value::Missing),
                found => found,
            },
            _ => Ok(Value::Missing),
        };
    match a.agg.agg {
        Agg::RowNumber => Ok(Value::Int(i + 1)),
        Agg::Rank => Ok(
            Value::Int(
                1 + part.filter(
                    |p: Placed| places(order, p.place, part[i].place, order.len()) is Before,
                ).len() as int,
            ),
        ),
        Agg::Lag(n) => there(i - n),
        Agg::Lead(n) => there(i + n),
        _ => match framed(frame, table, part, i, at.part(0)) {
            Err(stop) => Err(stop),
            Ok(rows) => aggregate(e, a, table, rows, turn, at.part(1)),
        },
    }
}

/// "Every input row, with aggregates over its frame." A row that stands alone
/// has its aggregates `missing`.
#[verifier::opaque_outside_module]
pub open spec fn window(
    e: Env,
    table: Table,
    by: KeyedBy,
    order: Seq<By>,
    frame: FrameOf,
    before: Option<Says>,
    after: Option<Says>,
    aggs: Seq<AggregateOf>,
    at: Scope,
) -> Fate<Table> {
    match grouped_by(by, table, at.part(0), table.len()) {
        Err(stop) => Err(stop),
        Ok(found) => {
            let alone = found.alone.map_values(
                |i: int|
                    Tuple {
                        row: over(
                            table[i].row,
                            aggs.map_values(|a: AggregateOf| (a.agg.name, Value::Missing)),
                        ),
                        ..table[i]
                    },
            );
            let of_group = |g: int|
                match ordered(e, order, table, found.groups[g].rows, at.part(1)) {
                    Err(stop) => Err(stop),
                    Ok(rows) => match parts(table, rows, before, after, at.part(2)) {
                        Err(stop) => Err(stop),
                        Ok(parts) => each_row(
                            parts.len(),
                            |p: int|
                                each_row(
                                    parts[p].len(),
                                    |i: int|
                                        match each(
                                            aggs.len(),
                                            |a: int|
                                                windowed(
                                                    e,
                                                    aggs[a],
                                                    frame,
                                                    order,
                                                    table,
                                                    parts[p],
                                                    i,
                                                    at.part(1).site,
                                                    at.part(3).part(parts[p][i].row as nat),
                                                ),
                                        ) {
                                            Err(stop) => Err(stop),
                                            Ok(values) => {
                                                let t = table[parts[p][i].row];
                                                Ok(
                                                    seq![
                                                        Tuple {
                                                            row: over(
                                                                t.row,
                                                                Seq::new(
                                                                    aggs.len(),
                                                                    |a: int|
                                                                        (
                                                                            aggs[a].agg.name,
                                                                            values[a],
                                                                        ),
                                                                ),
                                                            ),
                                                            ..t
                                                        },
                                                    ],
                                                )
                                            },
                                        },
                                ),
                        ),
                    },
                };
            match each_row(found.groups.len(), of_group) {
                Err(stop) => Err(stop),
                Ok(rows) => Ok(alone + rows),
            }
        },
    }
}

/// The partitions of a node: the groups, and each row that stands alone.
pub open spec fn partitions(found: Groups) -> Seq<Seq<int>> {
    found.groups.map_values(|g: Group| g.rows) + found.alone.map_values(|i: int| seq![i])
}

/// What opens and closes a session.
pub ghost struct Sessions {
    /// "A row opens a new session when `starts` is true of it."
    pub starts: Option<Says>,
    /// "When `ends` was true of the row before."
    pub ends: Option<Says>,
    /// "When its distance in `time` from the previous row […] passes
    /// `max_gap`."
    pub max_gap: Option<Value>,
    /// "Or the session's first […] `max_span`."
    pub max_span: Option<Value>,
    /// "When the session holds `max_rows`."
    pub max_rows: Option<nat>,
    /// "What a distance equal to the limit does."
    pub edge: Option<Edge>,
    /// The time of a row.
    pub time: Reads,
}

/// Where the reading of a partition stands.
pub ghost struct Session {
    /// How many sessions there were.
    pub nth: nat,
    /// How many rows the last one holds.
    pub held: nat,
    /// The time of its first row.
    pub first: Value,
    /// The time of the row before.
    pub before: Value,
    /// Whether the next row opens one whatever it is.
    pub ended: bool,
}

/// Whether a value is further from another than a limit that is there: of a
/// limit that measures nothing, "no row is beyond it".
pub open spec fn far(from: Value, to: Value, limit: Option<Value>, edge: Option<Edge>) -> bool {
    match limit {
        Some(limit) => match measured(from, to, limit) {
            Some(away) => past(away, limit, edge),
            None => false,
        },
        None => false,
    }
}

/// The rows of a partition so far, with their session's number and its first
/// time, and where the reading stands. It is read "as if" a row that a box
/// drops "were not there".
pub open spec fn sessions(
    s: Sessions,
    table: Table,
    rows: Seq<Placed>,
    start: nat,
    at: Scope,
) -> Fate<(Session, Seq<(int, nat, Value)>)>
    decreases rows.len(),
{
    if rows.len() == 0 {
        Ok(
            (
                Session {
                    nth: start,
                    held: 0,
                    first: Value::Missing,
                    before: Value::Missing,
                    ended: true,
                },
                Seq::empty(),
            ),
        )
    } else {
        let row = rows.last().row;
        match sessions(s, table, rows.drop_last(), start, at) {
            Err(stop) => Err(stop),
            Ok((was, done)) => match both(
                both(
                    holds_on(s.starts, table, row, at.part(0)),
                    holds_on(s.ends, table, row, at.part(1)),
                ),
                (s.time)(at.part(2).on(row as nat, table[row].row)),
            ) {
                Err(Stop::Row) => Ok((was, done)),
                Err(stop) => Err(stop),
                Ok(((starts, ends), time)) => {
                    let opens = was.ended || starts || s.max_rows == Some(was.held) || far(
                        was.before,
                        time,
                        s.max_gap,
                        s.edge,
                    ) || far(was.first, time, s.max_span, s.edge);
                    let now = Session {
                        nth: if opens {
                            was.nth + 1
                        } else {
                            was.nth
                        },
                        held: if opens {
                            1
                        } else {
                            was.held + 1
                        },
                        first: if opens {
                            time
                        } else {
                            was.first
                        },
                        before: time,
                        ended: ends,
                    };
                    Ok((now, done.push((row, now.nth, now.first))))
                },
            },
        }
    }
}

/// The sessions of the first `n` partitions, numbered through.
pub open spec fn all_sessions(
    e: Env,
    s: Sessions,
    table: Table,
    of: Seq<Seq<int>>,
    order: Seq<By>,
    at: Scope,
    n: nat,
) -> Fate<(nat, Seq<(int, nat, Value)>)>
    decreases n,
{
    if n == 0 {
        Ok((0, Seq::empty()))
    } else {
        match all_sessions(e, s, table, of, order, at, (n - 1) as nat) {
            Err(stop) => Err(stop),
            Ok((many, done)) => match ordered(e, order, table, of[n - 1], at.part(0)) {
                Err(stop) => Err(stop),
                Ok(rows) => match sessions(s, table, rows, many, at.part(1)) {
                    Err(stop) => Err(stop),
                    Ok((last, more)) => Ok((last.nth, done + more)),
                },
            },
        }
    }
}

/// "Every input row with the number of its session, and in `first` the `time`
/// of the session's first row."
#[verifier::opaque_outside_module]
pub open spec fn session(
    e: Env,
    table: Table,
    by: KeyedBy,
    order: Seq<By>,
    s: Sessions,
    name: Text,
    first: Option<Text>,
    at: Scope,
) -> Fate<Table> {
    match grouped_by(by, table, at.part(0), table.len()) {
        Err(stop) => Err(stop),
        Ok(found) => {
            // Which partition is counted first is the engine's to pick.
            let of = shuffled(e, at.site.at(Crumb::Part(1)), partitions(found));
            match all_sessions(e, s, table, of, order, at.part(2), of.len()) {
                Err(stop) => Err(stop),
                Ok((_, rows)) => Ok(
                    rows.map_values(
                        |r: (int, nat, Value)|
                            {
                                let row = with(table[r.0].row, name, Value::Int(r.1 as int));
                                Tuple {
                                    row: match first {
                                        Some(first) => with(row, first, r.2),
                                        None => row,
                                    },
                                    ..table[r.0]
                                }
                            },
                    ),
                ),
            }
        },
    }
}

/// The first of some steps whose `when` is true.
pub open spec fn first_step(steps: Seq<(Says, Sets)>, at: Scope, i: nat) -> Fate<Option<int>>
    decreases steps.len() - i,
{
    if i >= steps.len() {
        Ok(None)
    } else {
        match (steps[i as int].0)(at.part(i)) {
            Err(stop) => Err(stop),
            Ok(Truth::True) => Ok(Some(i as int)),
            Ok(_) => first_step(steps, at, i + 1),
        }
    }
}

/// The state after some rows of a partition, the events behind it, and the
/// rows output so far. "The first step whose `when` is true sets the state; its
/// terms and predicates read the row and the state before it."
pub open spec fn scanned(
    table: Table,
    rows: Seq<Placed>,
    state: Record,
    steps: Seq<(Says, Sets)>,
    emit: Says,
    at: Scope,
) -> Fate<(Record, Set<Text>, Table)>
    decreases rows.len(),
{
    if rows.len() == 0 {
        Ok((state, Set::empty(), Seq::empty()))
    } else {
        match scanned(table, rows.drop_last(), state, steps, emit, at) {
            Err(stop) => Err(stop),
            Ok((state, from, out)) => {
                let i = rows.last().row;
                let t = table[i];
                let here = at.on(i as nat, over(t.row, state));
                let stepped = match first_step(steps, here.part(0), 0) {
                    Err(stop) => Err(stop),
                    Ok(None) => Ok((state, from)),
                    Ok(Some(k)) => match set(state, steps[k].1, here.part(1).part(k as nat)) {
                        Err(stop) => Err(stop),
                        Ok(new) => Ok((new, from.union(t.behind))),
                    },
                };
                match stepped {
                    Err(Stop::Row) => Ok((state, from, out)),
                    Err(stop) => Err(stop),
                    Ok((new, since)) => {
                        let row = over(t.row, new);
                        // "Each row for which `emit` is true of the row and the
                        // new state is output with both."
                        match emit(at.part(2).on(i as nat, row)) {
                            Ok(Truth::True) => Ok(
                                (
                                    new,
                                    since,
                                    out.push(Tuple { row, behind: t.behind.union(since) }),
                                ),
                            ),
                            Ok(_) => Ok((new, since, out)),
                            // "As if that row were not there."
                            Err(Stop::Row) => Ok((state, from, out)),
                            Err(stop) => Err(stop),
                        }
                    },
                }
            },
        }
    }
}

/// "For each partition, rows in `order` update a state that starts at
/// `state`."
#[verifier::opaque_outside_module]
pub open spec fn scan(
    e: Env,
    table: Table,
    by: KeyedBy,
    order: Seq<By>,
    state: Sets,
    steps: Seq<(Says, Sets)>,
    emit: Says,
    at: Scope,
) -> Fate<Table> {
    match (grouped_by(by, table, at.part(0), table.len()), set(Seq::empty(), state, at.part(1))) {
        (Err(stop), _) => Err(stop),
        (_, Err(stop)) => Err(stop),
        (Ok(found), Ok(state)) => {
            let of = partitions(found);
            each_row(
                of.len(),
                |p: int|
                    match ordered(e, order, table, of[p], at.part(2)) {
                        Err(stop) => Err(stop),
                        Ok(rows) => match scanned(table, rows, state, steps, emit, at.part(3)) {
                            Err(stop) => Err(stop),
                            Ok((_, _, out)) => Ok(out),
                        },
                    },
            )
        },
    }
}

/// The point `from + k·step`, a value of the type of `from`.
pub open spec fn point(from: Value, step: Value, k: int) -> Value {
    let ((n, d), (m, e)) = (fraction(from), fraction(step));
    match from {
        Value::Time(t) => time(t + k * m),
        Value::Duration(t) => duration(t + k * m),
        Value::Int(t) if step is Int => int_value(t + k * m),
        _ => real_value(n * e + k * m * d, d * e),
    }
}

/// "Every point `from + k·step` below `to`": none where the two have no
/// distance, or the step is of the other kind.
pub open spec fn points(from: Value, to: Value, step: Value) -> Seq<Value> {
    match measured(from, to, step) {
        None => Seq::empty(),
        Some((n, d)) => {
            let (m, e) = fraction(step);
            if n <= 0 || m <= 0 {
                Seq::empty()
            } else {
                // The least k at which `k·step` is the whole distance or more.
                Seq::new((-down(-(n * e), d * m)) as nat, |k: int| point(from, step, k))
            }
        },
    }
}

/// "The input, and one row for every point […] that a combination of `keys` in
/// the input has no row for, holding `set`. […] No event stands behind an added
/// row."
#[verifier::opaque_outside_module]
pub open spec fn fill(
    table: Table,
    names: Seq<Text>,
    axis: Text,
    from: Value,
    to: Value,
    step: Value,
    sets: Sets,
    on_empty: Option<OnEmpty>,
    at: Scope,
) -> Fate<Table> {
    let combination = |t: Tuple| names.map_values(|n: Text| value_at(t.row, n));
    // "With no `keys` there is one combination, and `on_empty` says whether an
    // empty input still has it."
    let all = if table.len() == 0 && names.len() == 0 && on_empty == Some(OnEmpty::Row) {
        seq![Seq::empty()]
    } else {
        different_keys(table.map_values(combination))
    };
    let (from, to, step) = (one(from), one(to), one(step));
    let grid = points(from, to, step);
    let added = each_row(
        all.len(),
        |c: int|
            each_row(
                grid.len(),
                |k: int|
                    if exists|i: int|
                        0 <= i < table.len() && as_keys(combination(#[trigger] table[i]))
                            == as_keys(all[c]) && key(value_at(table[i].row, axis)) == key(
                            grid[k],
                        ) {
                        Ok(Seq::empty())
                    } else {
                        let row = with(
                            over(
                                Seq::empty(),
                                Seq::new(names.len(), |n: int| (names[n], all[c][n])),
                            ),
                            axis,
                            grid[k],
                        );
                        match set(row, sets, at.part(c as nat).on(k as nat, row)) {
                            Err(stop) => Err(stop),
                            Ok(row) => Ok(seq![Tuple { row, behind: Set::empty() }]),
                        }
                    },
            ),
    );
    match added {
        Err(stop) => Err(stop),
        Ok(added) => Ok(table + added),
    }
}

/// "The first n rows of each `per` group in `order`. […] Past n, the rest are
/// cut; the run gives no rows; or the platform turns the rule off." A row that
/// stands alone is let through uncounted.
#[verifier::opaque_outside_module]
pub open spec fn keep(
    e: Env,
    table: Table,
    n: nat,
    per: KeyedBy,
    order: Seq<By>,
    ties: KeepTies,
    past: PastKeep,
    at: Scope,
) -> Fate<Table> {
    match grouped_by(per, table, at.part(0), table.len()) {
        Err(stop) => Err(stop),
        Ok(found) => {
            let of_group = |g: int|
                match ordered(e, order, table, found.groups[g].rows, at.part(1)) {
                    Err(stop) => Err(stop),
                    Ok(rows) => if rows.len() <= n {
                        Ok(rows)
                    } else {
                        match past {
                            PastKeep::Fail => Err(Stop::Run),
                            PastKeep::Off => Err(Stop::Off),
                            PastKeep::Cut => if ties is All && n > 0 {
                                Ok(
                                    rows.filter(
                                        |p: Placed|
                                            !(places(
                                                order,
                                                p.place,
                                                rows[n - 1].place,
                                                order.len(),
                                            ) is After),
                                    ),
                                )
                            } else {
                                Ok(rows.take(n as int))
                            },
                        }
                    },
                };
            match each_row(found.groups.len(), of_group) {
                Err(stop) => Err(stop),
                Ok(rows) => Ok(
                    those(table, found.alone) + those(table, rows.map_values(|p: Placed| p.row)),
                ),
            }
        },
    }
}

/// A right row with its columns' new names: a column that is renamed counts
/// before one that has the name already, whatever their order.
pub open spec fn renamed(row: Record, names: Map<Text, Text>) -> Record {
    merged(row.filter(|c: (Text, Value)| !names.contains_key(c.0)), moved(row, names))
}

/// The columns that are renamed, by their new names.
pub open spec fn moved(row: Record, names: Map<Text, Text>) -> Record {
    row.filter(|c: (Text, Value)| names.contains_key(c.0)).map_values(
        |c: (Text, Value)| (names[c.0], c.1),
    )
}

/// Two rows as one: where both have a column, the value of the one that wins,
/// and "where that one is missing, the other's".
pub open spec fn merged(row: Record, wins: Record) -> Record {
    over(row, wins.filter(|c: (Text, Value)| !(value_at(wins, c.0) is Missing) || !holds(row, c.0)))
}

/// Both rows as one: "when a column is on both sides […], `clash` says whose
/// value stays".
pub open spec fn paired(left: Record, right: Record, clash: Clash) -> Record {
    match clash {
        Clash::Right => merged(left, right),
        Clash::Left => merged(right, left),
    }
}

/// Whether two rows share a key: "it matches when one element is shared"; a
/// row that stands alone "matches no other row".
pub open spec fn share(a: Seq<RowKey>, b: Seq<RowKey>) -> bool {
    exists|i: int, j: int|
        0 <= i < a.len() && 0 <= j < b.len() && (#[trigger] a[i]) is Some && (
        #[trigger] b[j]) is Some && as_keys(a[i]->0) == as_keys(b[j]->0)
}

/// The keys of every row of a side; none for a row that goes.
pub open spec fn side_keys(by: KeyedBy, table: Table, at: Scope) -> Fate<Seq<Seq<RowKey>>> {
    each(
        table.len(),
        |i: int|
            match row_keys(by, at.on(i as nat, table[i].row)) {
                Err(Stop::Row) => Ok(Seq::empty()),
                out => out,
            },
    )
}

/// "Pairs of rows equal on every `on` pair for which `where` is true", "and
/// the unmatched rows of their side".
#[verifier::opaque_outside_module]
pub open spec fn join(
    kind: crate::words::JoinKind,
    left: Table,
    right: Table,
    left_by: KeyedBy,
    right_by: KeyedBy,
    condition: Option<Says>,
    names: Map<Text, Text>,
    clash: Clash,
    at: Scope,
) -> Fate<Table> {
    match (side_keys(left_by, left, at.part(0)), side_keys(right_by, right, at.part(1))) {
        (Err(stop), _) => Err(stop),
        (_, Err(stop)) => Err(stop),
        (Ok(left_keys), Ok(right_keys)) => {
            // For each left row, the right rows it matches.
            let matches = each(
                left.len(),
                |i: int|
                    each_row(
                        right.len(),
                        |j: int|
                            if !share(left_keys[i], right_keys[j]) {
                                Ok(Seq::empty())
                            } else {
                                match condition {
                                    None => Ok(seq![j]),
                                    // "It reads the sides with `\"of\": \"left\"`
                                    // and `\"of\": \"right\"`."
                                    Some(says) => match says(
                                        at.part(2).part(i as nat).on(j as nat, Seq::empty()).beside(
                                            "left"@,
                                            left[i].row,
                                        ).beside("right"@, right[j].row),
                                    ) {
                                        Ok(Truth::True) => Ok(seq![j]),
                                        Ok(_) => Ok(Seq::empty()),
                                        Err(stop) => Err(stop),
                                    },
                                }
                            },
                    ),
            );
            match matches {
                Err(stop) => Err(stop),
                Ok(matches) => {
                    let other = |j: int| renamed(right[j].row, names);
                    let pairs = Seq::new(
                        left.len(),
                        |i: int|
                            matches[i].map_values(
                                |j: int|
                                    Tuple {
                                        row: paired(left[i].row, other(j), clash),
                                        behind: left[i].behind.union(right[j].behind),
                                    },
                            ),
                    ).flatten();
                    // A row whose key drops it is not there at all.
                    let with_match = those(
                        left,
                        all_rows(left).filter(|i: int| matches[i].len() > 0),
                    );
                    let without = those(
                        left,
                        all_rows(left).filter(
                            |i: int| matches[i].len() == 0 && left_keys[i].len() > 0,
                        ),
                    );
                    let right_alone = all_rows(right).filter(
                        |j: int|
                            right_keys[j].len() > 0 && !exists|i: int|
                                0 <= i < left.len() && (#[trigger] matches[i]).contains(j),
                    ).map_values(|j: int| Tuple { row: other(j), ..right[j] });
                    Ok(
                        match kind {
                            crate::words::JoinKind::Inner => pairs,
                            crate::words::JoinKind::Left => pairs + without,
                            crate::words::JoinKind::Right => pairs + right_alone,
                            crate::words::JoinKind::Full => pairs + without + right_alone,
                            crate::words::JoinKind::Semi => with_match,
                            crate::words::JoinKind::Anti => without,
                        },
                    )
                },
            }
        },
    }
}

/// "For each input row, the inner plan's rows with that row's parameters,
/// joined to the row; a column on both sides is the inner plan's. `max` limits
/// how many input rows run."
#[verifier::opaque_outside_module]
pub open spec fn apply(
    e: Env,
    table: Table,
    params: Sets,
    inner: spec_fn(Scope) -> Fate<Table>,
    left: bool,
    max: Option<nat>,
    past: Option<PastApply>,
    at: Scope,
) -> Fate<Table> {
    let over_it = max matches Some(most) && most < table.len();
    if over_it && past == Some(PastApply::Fail) {
        Err(Stop::Run)
    } else {
        let rows = if over_it {
            shuffled(e, at.site.at(Crumb::Part(0)), all_rows(table)).take(max->0 as int)
        } else {
            all_rows(table)
        };
        each_row(
            rows.len(),
            |k: int|
                {
                    let t = table[rows[k]];
                    let here = at.on(rows[k] as nat, t.row);
                    match set(Seq::empty(), params, here.part(0)) {
                        Err(stop) => Err(stop),
                        Ok(given) => match inner(
                            Scope { row: Seq::empty(), ..here.part(1).given(given) },
                        ) {
                            Err(stop) => Err(stop),
                            Ok(found) => Ok(
                                if found.len() == 0 && left {
                                    seq![t]
                                } else {
                                    found.map_values(
                                        |r: Tuple|
                                            Tuple {
                                                row: merged(t.row, r.row),
                                                behind: t.behind.union(r.behind),
                                            },
                                    )
                                },
                            ),
                        },
                    }
                },
        )
    }
}

/// "The columns of the end rows are `first.column` and `last.column`, and
/// their own `$x` are `$first.x` and `$last.x`."
pub open spec fn under(prefix: Text, name: Text) -> Text {
    if own(name) {
        seq!['$'] + prefix + seq!['.'] + name.skip(1)
    } else {
        prefix + seq!['.'] + name
    }
}

/// A row's columns under a name.
pub open spec fn prefixed(prefix: Text, row: Record) -> Record {
    over(Seq::empty(), row.map_values(|c: (Text, Value)| (under(prefix, c.0), c.1)))
}

/// What a `path` knows of a link row.
pub ghost struct Link {
    /// Its number.
    pub row: int,
    /// Its `from`.
    pub from: Key,
    /// Its `to`.
    pub to: Key,
    /// Its `time`, where one is given.
    pub time: Option<Key>,
    /// Whether a chain may start with it.
    pub starts: bool,
    /// Whether one may end with it.
    pub ends: bool,
}

/// The chains that go on from this one, itself included: "each row's `to`
/// equals the next row's `from`, no row is used twice and, where `time` is
/// given, it does not decrease".
pub open spec fn chains(links: Seq<Link>, chain: Seq<int>, max: Option<nat>, most: nat) -> Seq<
    Seq<int>,
>
    decreases most, 1nat, 0nat,
{
    if most == 0 || max == Some(chain.len()) {
        seq![chain]
    } else {
        seq![chain] + longer(links, chain, max, most, links.len())
    }
}

/// Those that go on with one of the first `n` links.
pub open spec fn longer(
    links: Seq<Link>,
    chain: Seq<int>,
    max: Option<nat>,
    most: nat,
    n: nat,
) -> Seq<Seq<int>>
    decreases most, 0nat, n,
{
    if n == 0 || most == 0 {
        Seq::empty()
    } else {
        let j = n - 1;
        let (here, next) = (links[chain.last()], links[j]);
        let goes_on = !chain.contains(j) && !(next.from is Missing) && next.from == here.to
            && match (here.time, next.time) {
            (Some(a), Some(b)) => !(keys(b, a) is Before),
            _ => true,
        };
        longer(links, chain, max, most, j as nat) + if goes_on {
            chains(links, chain.push(j), max, (most - 1) as nat)
        } else {
            Seq::empty()
        }
    }
}

/// "One row per chain of min to max link rows", read "as if" a row that a box
/// drops "were not there".
#[verifier::opaque_outside_module]
pub open spec fn path(
    table: Table,
    from: Reads,
    to: Reads,
    min: nat,
    max: Option<nat>,
    time: Option<Reads>,
    start: Option<Says>,
    end: Option<Says>,
    names: (Text, Text, Text),
    at: Scope,
) -> Fate<Table> {
    let read = each_row(
        table.len(),
        |i: int|
            {
                let here = |n: nat| at.part(n).on(i as nat, table[i].row);
                match both(
                    both(from(here(0)), to(here(1))),
                    both(
                        match time {
                            Some(time) => time(here(2)),
                            None => Ok(Value::Missing),
                        },
                        both(
                            holds_on(start, table, i, at.part(3)),
                            holds_on(end, table, i, at.part(4)),
                        ),
                    ),
                ) {
                    Err(stop) => Err(stop),
                    Ok(((f, t), (when, (starts, ends)))) => Ok(
                        seq![
                            Link {
                                row: i,
                                from: key(f),
                                to: key(t),
                                time: match time {
                                    Some(_) => Some(key(when)),
                                    None => None,
                                },
                                // "`start` is a test on the first row, `end` on
                                // the last."
                                starts: starts || start is None,
                                ends: ends || end is None,
                            },
                        ],
                    ),
                }
            },
    );
    match read {
        Err(stop) => Err(stop),
        Ok(links) => {
            let all = Seq::new(links.len(), |i: int| i).filter(
                |i: int| links[i].starts && max != Some(0nat),
            ).map_values(|i: int| chains(links, seq![i], max, links.len())).flatten();
            Ok(
                all.filter(|c: Seq<int>| min <= c.len() && links[c.last()].ends).map_values(
                    |c: Seq<int>|
                        Tuple {
                            row: with(
                                over(
                                    prefixed(names.0, table[links[c[0]].row].row),
                                    prefixed(names.1, table[links[c.last()].row].row),
                                ),
                                names.2,
                                Value::Int(c.len() as int),
                            ),
                            behind: behind(those(table, c.map_values(|i: int| links[i].row))),
                        },
                ),
            )
        },
    }
}

} // verus!
