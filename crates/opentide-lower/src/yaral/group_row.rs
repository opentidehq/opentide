//! The row that a `group` gives and the columns of `outcome` over it fit what the pages ask of
//! the group: each `match` variable, each count and each outcome so far stands in it under its
//! own name.
//!
//! What is proved: a row that has them fits (`fits` at `Ctx::Grouped`, [`lemma_asked_fits`]); a
//! line of `outcome` adds the column of its variable and changes no other
//! ([`lemma_line_adds`]); so after each line the row fits what the pages ask then, and each
//! column has the value of its line ([`lemma_lines_told`]).
//!
//! Only ghost code: a normal build has none of it.
use opentide_core::ByteSpan;
use opentide_semantics::demand::lemma_place;
use opentide_semantics::env::Scope;
use opentide_semantics::formed::admits;
use opentide_semantics::kept_columns::{lemma_over, lemma_with};
use opentide_semantics::meaning::World;
use opentide_semantics::value::{
    Record, Text, Value, below, column, holds, one, over, place, value_at, with,
};
use opentide_yaral::reading::{Line, Part};
use vstd::prelude::*;

use super::conditions::lines_ready;
use super::expr::ready;
use super::fits::{
    answers_boxes, comes_from, count_column, fits, grows, has_counted, input_grows, proved_in,
    result_column, widens,
};
use super::found::{Assigned, ask_by, held_by, is_asked, is_found, sets_of, values_by};
use super::lines::{Columns, Steps, asked_at, assigned, is_bare, line_makes, steps_through};
use super::meaning::asked::Asked;
use super::meaning::fields::seen;
use super::meaning::stages::outcomes::assign_all;
use super::meaning::{counted, held, value};
use super::sifted::{pairs_with, reads_name, turned_told};
use super::{Ctx, Lowering};
use crate::form::{Term, Value as _};
use crate::told::rows::within;
use crate::told::worth;

verus! {

// ---- Columns by their names
/// Whether a name has no dot, so that no other column is looked into for it.
pub(super) open spec fn is_flat(name: Text) -> bool {
    !name.contains('.')
}

proof fn lemma_nothing_below(row: Record, name: Text, most: nat)
    requires
        is_flat(name),
    ensures
        below(Value::Map(row), name, most) is Missing,
    decreases most,
{
    if 1 < most <= name.len() {
        assert(name.contains(name[most - 1]));
        lemma_nothing_below(row, name, (most - 1) as nat);
    }
}

/// A column that a row has, or whose name has no dot, is read as what the row has there.
pub(super) proof fn lemma_column(row: Record, name: Text)
    requires
        is_flat(name) || holds(row, name),
    ensures
        column(Value::Map(row), name) == value_at(row, name),
{
    reveal(column);
    if !holds(row, name) {
        lemma_nothing_below(row, name, name.len());
    }
}

// ---- What a group's row has
/// What of `fits` is not said of a row: the run, the query and where each variable is from.
pub(super) open spec fn env_fits(l: Lowering, q: Asked, w: World) -> bool {
    &&& q.env == w.env
    &&& q.own == w.module.tokenizers
    &&& q.now == w.run.now
    &&& q.search == l.search
    &&& q.grouped
    &&& q.query == l.session.source()
    &&& l.session.large().len() == 0
    &&& admits(w.module, w.env)
    &&& answers_boxes(q, w)
    &&& l.profile.says().language == "yaral"@
    &&& forall|i: int|
        0 <= i < l.inputs@.len() ==> comes_from(
            (#[trigger] l.inputs@[i]).source,
            seen(q, l.inputs@[i].var@).from,
        )
}

/// Whether a row has the value of each variable that the groups' columns are read for, and the
/// number of each `#` variable.
pub(super) open spec fn has_asked(l: Lowering, q: Asked, row: Record) -> bool {
    &&& forall|name: Text| #[trigger]
        result_column(l, name, Ctx::Grouped) ==> is_flat(name) && one(value_at(row, name)) == held(
            q,
            name,
        )
    &&& forall|name: Text| #[trigger]
        has_counted(l, name) ==> holds(row, count_column(name)) && one(
            value_at(row, count_column(name)),
        ) == counted(q, name)
}

/// A row that has them fits what is asked of the group.
pub(super) proof fn lemma_asked_fits(l: Lowering, q: Asked, w: World, s: Scope)
    requires
        env_fits(l, q, w),
        has_asked(l, q, s.row),
    ensures
        fits(l, Ctx::Grouped, q, w, s),
{
    use opentide_semantics::module as means;

    assert forall|name: Text| #[trigger]
        result_column(l, name, Ctx::Grouped) implies crate::told::gives(
        w,
        means::Term::Field(name, None),
        s,
        held(q, name),
    ) by {
        lemma_column(s.row, name);
        crate::told::lemma_plain_gives(w, means::Term::Field(name, None), s, held(q, name));
    }
    assert forall|name: Text|
        #![trigger counted(q, name)]
        has_counted(l, name) implies crate::told::gives(
        w,
        means::Term::Field(count_column(name), None),
        s,
        counted(q, name),
    ) by {
        lemma_column(s.row, count_column(name));
        crate::told::lemma_plain_gives(
            w,
            means::Term::Field(count_column(name), None),
            s,
            counted(q, name),
        );
    }
}

// ---- One lowering before another
/// Whether a lowering is an earlier one of the same query: only the names that are defined may
/// differ, and what may grow has.
pub(super) open spec fn comes_before(was: Lowering, is: Lowering) -> bool {
    widens(was, Lowering { defined: was.defined, ..is })
}

pub(super) proof fn lemma_before_on(a: Lowering, b: Lowering, c: Lowering)
    requires
        comes_before(a, b),
        comes_before(b, c),
    ensures
        comes_before(a, c),
{
    let (ab, bc, ac) = (
        Lowering { defined: a.defined, ..b },
        Lowering { defined: b.defined, ..c },
        Lowering { defined: a.defined, ..c },
    );
    assert forall|name: Text| #[trigger] has_counted(a, name) implies has_counted(ac, name) by {
        assert(has_counted(ab, name));
        assert(has_counted(b, name));
        assert(has_counted(bc, name));
    }
    assert forall|i: int| 0 <= i < a.inputs@.len() implies input_grows(
        a.inputs@[i],
        #[trigger] ac.inputs@[i],
    ) by {
        assert(input_grows(a.inputs@[i], ab.inputs@[i]));
        assert(input_grows(b.inputs@[i], bc.inputs@[i]));
    }
}

/// What fits a later lowering fits an earlier one.
proof fn lemma_asked_before(was: Lowering, is: Lowering, q: Asked, w: World, row: Record)
    requires
        comes_before(was, is),
        env_fits(is, q, w),
        has_asked(is, q, row),
    ensures
        env_fits(was, q, w),
        has_asked(was, q, row),
{
    let now = Lowering { defined: was.defined, ..is };
    assert forall|name: Text| #[trigger] has_counted(was, name) implies holds(
        row,
        count_column(name),
    ) && one(value_at(row, count_column(name))) == counted(q, name) by {
        assert(has_counted(now, name));
        assert(has_counted(is, name));
    }
    assert forall|i: int| 0 <= i < was.inputs@.len() implies comes_from(
        (#[trigger] was.inputs@[i]).source,
        seen(q, was.inputs@[i].var@).from,
    ) by {
        assert(input_grows(was.inputs@[i], now.inputs@[i]));
    }
    assert forall|name: Text| #[trigger] result_column(was, name, Ctx::Grouped) implies is_flat(
        name,
    ) && one(value_at(row, name)) == held(q, name) by {
        assert(result_column(is, name, Ctx::Grouped));
    }
}

// ---- One line more
/// A column of a variable beside those there: the row has what the variables then hold.
pub(super) proof fn lemma_line_adds(l: Lowering, q: Asked, row: Record, x: Text, v: Value)
    requires
        has_asked(l, q, row),
        is_flat(x),
        one(v) == v,
    ensures
        has_asked(l, Asked { held: q.held.insert(x, v), ..q }, with(row, x, v)),
{
    let next = Asked { held: q.held.insert(x, v), ..q };
    let now = with(row, x, v);
    assert forall|name: Text| #[trigger] result_column(l, name, Ctx::Grouped) implies is_flat(name)
        && one(value_at(now, name)) == held(next, name) by {
        lemma_with(row, x, v, name);
    }
    assert forall|name: Text| #[trigger] has_counted(l, name) implies holds(now, count_column(name))
        && one(value_at(now, count_column(name))) == counted(next, name) by {
        lemma_with(row, x, v, count_column(name));
        reveal_strlit("$count.");
        let whole = count_column(name);
        assert(whole.len() == 7 + name.len() && whole[6] == '.');
        assert(whole.contains('.'));
    }
}

// ---- The lines
/// Whether each of the first `m` lines is an aggregate alone, and each after them an expression
/// of what they and the lines before it gave.
pub(super) open spec fn in_turn(lines: Seq<Line>, m: int) -> bool {
    &&& 0 <= m <= lines.len()
    &&& forall|k: int|
        0 <= k < lines.len() ==> (assigned(#[trigger] lines[k]) matches Some((_, of)) && (k < m
            <==> is_bare(of)))
}

/// What the lines from the `m`th on assign.
pub(super) open spec fn told_from(lines: Seq<Line>, m: int) -> Seq<Assigned> {
    Seq::new((lines.len() - m) as nat, |i: int| assigned(lines[m + i])->0)
}

/// What is asked after some of these lines is what is asked after as many of the lines.
pub(super) proof fn lemma_asked_by(q: Asked, lines: Seq<Line>, m: int, i: int)
    requires
        0 <= m,
        0 <= i <= lines.len() - m,
        forall|k: int| m <= k < lines.len() ==> assigned(#[trigger] lines[k]) is Some,
    ensures
        ask_by(asked_at(q, lines, m), told_from(lines, m), i) == asked_at(q, lines, m + i),
    decreases i,
{
    let told = told_from(lines, m);
    let from = asked_at(q, lines, m);
    if i == 0 {
        assert(told.take(0).len() == 0);
        assert(ask_by(from, told, 0).held == from.held);
    } else {
        lemma_asked_by(q, lines, m, i - 1);
        assert(told.take(i).drop_last() =~= told.take(i - 1));
        assert(told.take(i).last() == told[i - 1]);
        let next = lines.take(m + i);
        assert(next.drop_last() =~= lines.take(m + i - 1));
        assert(next.last() == lines[m + i - 1]);
        let (x, of) = assigned(lines[m + i - 1])->0;
        assert(told[i - 1] == (x, of));
        assert(Asked { held: held_by(from, told.take(i - 1)), ..from } == asked_at(
            q,
            lines,
            m + i - 1,
        ));
    }
}

/// The columns after the group, or those of each row.
pub(super) open spec fn made_of(of: Columns, aggregating: bool) -> Seq<(String, Term, ByteSpan)> {
    if aggregating {
        of.after
    } else {
        of.rows
    }
}

/// Where the expressions of a query's lines are read.
pub(super) open spec fn ctx_of(aggregating: bool) -> Ctx {
    if aggregating {
        Ctx::Grouped
    } else {
        Ctx::Above
    }
}

/// Whether some columns are those of the lines from the `m`th on: the name of each, and a term
/// that is the value of its expression.
pub(super) open spec fn are_told_by(
    steps: Steps,
    lines: Seq<Line>,
    m: int,
    aggregating: bool,
    columns: Seq<(String, Term, ByteSpan)>,
) -> bool {
    forall|i: int|
        0 <= i < columns.len() ==> {
            let (name, of) = assigned(lines[m + i])->0;
            &&& (#[trigger] columns[i]).0@ == name
            &&& super::expr::gives_value(
                steps.at[m + i],
                steps.mid[m + i],
                columns[i].1,
                of,
                ctx_of(aggregating),
                0,
            )
        }
}

/// The lines make those columns, one each.
pub(super) proof fn lemma_columns_told(
    steps: Steps,
    lines: Seq<Line>,
    m: int,
    grouped: bool,
    aggregating: bool,
    n: int,
)
    requires
        steps_through(steps, lines, grouped, aggregating),
        aggregating ==> grouped || m == lines.len(),
        in_turn(lines, m),
        0 <= n <= lines.len(),
    ensures
        made_of(steps.made[n], aggregating).len() == if n <= m {
            0
        } else {
            n - m
        },
        are_told_by(steps, lines, m, aggregating, made_of(steps.made[n], aggregating)),
        n <= m ==> steps.made[n].aggregates.len() == n,
    decreases n,
{
    if n > 0 {
        let k = n - 1;
        lemma_columns_told(steps, lines, m, grouped, aggregating, k);
        assert(line_makes(
            steps.at[k],
            steps.mid[k],
            steps.at[k + 1],
            steps.made[k],
            steps.made[k + 1],
            lines[k],
            grouped,
            aggregating,
        ));
        assert(assigned(lines[k]) is Some);
        let (had, now) = (made_of(steps.made[k], aggregating), made_of(steps.made[n], aggregating));
        if k >= m {
            assert forall|i: int| 0 <= i < had.len() implies #[trigger] now[i] == had[i] by {
                assert(now.take(had.len() as int)[i] == had[i]);
            }
        }
    }
}

/// Each lowering of the lines comes before the last.
pub(super) proof fn lemma_steps_before(
    steps: Steps,
    lines: Seq<Line>,
    grouped: bool,
    aggregating: bool,
    k: int,
    n: int,
)
    requires
        steps_through(steps, lines, grouped, aggregating),
        0 <= k <= n <= lines.len(),
    ensures
        comes_before(steps.at[k], steps.at[n]),
        k < n ==> comes_before(steps.mid[k], steps.at[n]),
        proved_in(steps.at[k]) ==> proved_in(steps.at[n]),
    decreases n - k,
{
    if k < n {
        assert(line_makes(
            steps.at[k],
            steps.mid[k],
            steps.at[k + 1],
            steps.made[k],
            steps.made[k + 1],
            lines[k],
            grouped,
            aggregating,
        ));
        let (a, b, c) = (steps.at[k], steps.mid[k], steps.at[k + 1]);
        assert(comes_before(a, b)) by {
            assert forall|i: int| 0 <= i < a.inputs@.len() implies input_grows(
                a.inputs@[i],
                #[trigger] b.inputs@[i],
            ) by {}
        }
        assert(comes_before(b, c)) by {
            assert forall|i: int| 0 <= i < b.inputs@.len() implies input_grows(
                b.inputs@[i],
                #[trigger] c.inputs@[i],
            ) by {
                let same = Lowering { defined: b.defined, ..c };
                assert(input_grows(b.inputs@[i], same.inputs@[i]) || input_grows(
                    b.inputs@[i],
                    c.inputs@[i],
                ));
            }
        }
        lemma_before_on(a, b, c);
        lemma_steps_before(steps, lines, grouped, aggregating, k + 1, n);
        lemma_before_on(a, c, steps.at[n]);
        lemma_before_on(b, c, steps.at[n]);
    } else {
        assert forall|i: int| 0 <= i < steps.at[k].inputs@.len() implies input_grows(
            steps.at[k].inputs@[i],
            #[trigger] steps.at[k].inputs@[i],
        ) by {}
    }
}

/// Whether the expressions can be asked of a group: what each reads is there when it is asked,
/// its value is no list of one element, which a column is not read as, and its variable has a
/// name without a dot.
pub(super) open spec fn lines_asked(
    steps: Steps,
    lines: Seq<Line>,
    m: int,
    ctx: Ctx,
    q: Asked,
) -> bool {
    forall|k: int|
        m <= k < lines.len() ==> {
            let (x, of) = assigned(#[trigger] lines[k])->0;
            let before = asked_at(q, lines, k);
            &&& ready(steps.at[k], ctx, before, of, 0)
            &&& is_flat(x)
            &&& one(value(before, of, 0)) == value(before, of, 0)
        }
}

/// Whether each term has its value also before the columns that it does not read, which one
/// `map` may set with it. Of one expression this says nothing.
pub(super) open spec fn told_apart(
    w: World,
    columns: Seq<(String, Term)>,
    at: Scope,
    row: Record,
    values: Seq<Value>,
) -> bool {
    forall|i: int, b: int|
        #![trigger columns[i], pairs_with(columns, values).take(b)]
        0 <= b < i < columns.len() && (forall|c: int|
            b <= c < i ==> !#[trigger] reads_name(columns[i].1.formal(), columns[c].0@)) ==> worth(
            w,
            columns[i].1,
            Scope { row: over(row, pairs_with(columns, values).take(b)), ..at },
            values[i],
        )
}

/// After each line the row has what the variables then hold.
#[verifier::spinoff_prover]
proof fn lemma_after_lines(
    steps: Steps,
    lines: Seq<Line>,
    m: int,
    aggregating: bool,
    columns: Seq<(String, Term, ByteSpan)>,
    l: Lowering,
    q: Asked,
    w: World,
    row: Record,
    i: int,
)
    requires
        in_turn(lines, m),
        columns.len() == lines.len() - m,
        are_told_by(steps, lines, m, aggregating, columns),
        lines_asked(steps, lines, m, Ctx::Grouped, q),
        env_fits(l, asked_at(q, lines, m), w),
        has_asked(l, asked_at(q, lines, m), row),
        0 <= i <= columns.len(),
    ensures
        ({
            let told = told_from(lines, m);
            let values = values_by(asked_at(q, lines, m), told);
            let now = over(row, pairs_with(sets_of(columns), values).take(i));
            &&& env_fits(l, asked_at(q, lines, m + i), w)
            &&& has_asked(l, asked_at(q, lines, m + i), now)
        }),
    decreases i,
{
    hide(ready);
    let told = told_from(lines, m);
    let from = asked_at(q, lines, m);
    let values = values_by(from, told);
    let pairs = pairs_with(sets_of(columns), values);
    if i == 0 {
        assert(pairs.take(0).len() == 0);
    } else {
        let k = m + i - 1;
        lemma_after_lines(steps, lines, m, aggregating, columns, l, q, w, row, i - 1);
        lemma_asked_by(q, lines, m, i - 1);
        let (x, of) = assigned(lines[k])->0;
        let before = asked_at(q, lines, k);
        assert(told[i - 1] == (x, of));
        assert(values[i - 1] == value(before, of, 0));
        assert(columns[i - 1].0@ == x);
        assert(pairs[i - 1] == (x, values[i - 1]));
        assert(pairs.take(i).drop_last() =~= pairs.take(i - 1));
        assert(pairs.take(i).last() == pairs[i - 1]);
        lemma_line_adds(l, before, over(row, pairs.take(i - 1)), x, values[i - 1]);
        let next = lines.take(k + 1);
        assert(next.drop_last() =~= lines.take(k));
        assert(next.last() == lines[k]);
        let after = asked_at(q, lines, k + 1);
        assert(after == Asked { held: before.held.insert(x, values[i - 1]), ..before });
        assert forall|v: Text| #[trigger] seen(after, v) == seen(before, v) by {}
    }
}

/// The columns of `outcome` over the row of a group have the values that the pages give their
/// variables, and with them the row fits what is asked of the group after every line, in every
/// lowering that comes later.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_lines_told(
    steps: Steps,
    lines: Seq<Line>,
    grouped: bool,
    m: int,
    l: Lowering,
    q: Asked,
    w: World,
    at: Scope,
    row: Record,
)
    requires
        steps_through(steps, lines, grouped, true),
        grouped || m == lines.len(),
        proved_in(steps.at[0]),
        in_turn(lines, m),
        lines_asked(steps, lines, m, Ctx::Grouped, q),
        comes_before(steps.at[lines.len() as int], l),
        env_fits(l, asked_at(q, lines, m), w),
        has_asked(l, asked_at(q, lines, m), row),
        told_apart(
            w,
            sets_of(steps.made[lines.len() as int].after),
            at,
            row,
            values_by(asked_at(q, lines, m), told_from(lines, m)),
        ),
    ensures
        ({
            let set = sets_of(steps.made[lines.len() as int].after);
            let told = told_from(lines, m);
            let values = values_by(asked_at(q, lines, m), told);
            let end = asked_at(q, lines, lines.len() as int);
            &&& turned_told(w, set, at, row, values)
            &&& ask_by(asked_at(q, lines, m), told, told.len() as int) == end
            &&& forall|here: Scope| #[trigger]
                here.row == over(row, pairs_with(set, values)) ==> fits(
                    l,
                    Ctx::Grouped,
                    end,
                    w,
                    here,
                )
        }),
{
    hide(ready);
    hide(fits);
    hide(env_fits);
    hide(has_asked);
    hide(comes_before);
    let n = lines.len() as int;
    let columns = steps.made[n].after;
    let set = sets_of(columns);
    let told = told_from(lines, m);
    let from = asked_at(q, lines, m);
    let values = values_by(from, told);
    let pairs = pairs_with(set, values);
    lemma_columns_told(steps, lines, m, grouped, true, n);
    assert forall|i: int| 0 <= i < columns.len() implies worth(
        w,
        #[trigger] set[i].1,
        Scope { row: over(row, pairs.take(i)), ..at },
        values[i],
    ) by {
        let k = m + i;
        let here = Scope { row: over(row, pairs.take(i)), ..at };
        let before = asked_at(q, lines, k);
        lemma_after_lines(steps, lines, m, true, columns, l, q, w, row, i);
        lemma_asked_by(q, lines, m, i);
        lemma_steps_before(steps, lines, grouped, true, 0, k);
        lemma_steps_before(steps, lines, grouped, true, k, n);
        lemma_before_on(steps.mid[k], steps.at[n], l);
        lemma_asked_before(steps.mid[k], l, before, w, here.row);
        lemma_asked_fits(steps.mid[k], before, w, here);
        let (x, of) = assigned(lines[k])->0;
        assert(columns[i].0@ == x);
        assert(told[i] == (x, of));
        assert(ready(steps.at[k], Ctx::Grouped, before, of, 0));
        assert(values[i] == value(before, of, 0));
        assert(super::meaning::value_in(before, of, 0, None) == value(before, of, 0));
        assert(set[i].1 == columns[i].1);
    }
    assert(turned_told(w, set, at, row, values)) by {
        assert forall|i: int, b: int|
            #![trigger set[i], pairs.take(b)]
            0 <= b <= i < set.len() && (forall|c: int|
                b <= c < i ==> !#[trigger] reads_name(set[i].1.formal(), set[c].0@)) implies worth(
            w,
            set[i].1,
            Scope { row: over(row, pairs.take(b)), ..at },
            values[i],
        ) by {
            if b == i {
                assert(worth(
                    w,
                    set[i].1,
                    Scope { row: over(row, pairs.take(i)), ..at },
                    values[i],
                ));
            }
        }
    }
    lemma_asked_by(q, lines, m, n - m);
    lemma_after_lines(steps, lines, m, true, columns, l, q, w, row, n - m);
    assert(pairs.take(n - m) =~= pairs);
    let end = asked_at(q, lines, n);
    assert forall|here: Scope| #[trigger] here.row == over(row, pairs) implies fits(
        l,
        Ctx::Grouped,
        end,
        w,
        here,
    ) by {
        lemma_asked_fits(l, end, w, here);
    }
}

/// Whether what each expression is worth does not change with the lines between the `m`th and it:
/// it can be asked before any of them, and is then worth what it is behind them. An expression
/// that reads aggregates and `match` alone is so, and one that reads the line before is not.
pub(super) open spec fn stand_apart(steps: Steps, lines: Seq<Line>, m: int, q: Asked) -> bool {
    forall|j: int, k: int|
        #![trigger asked_at(q, lines, j), lines[k]]
        m <= j <= k < lines.len() ==> {
            let (x, of) = assigned(lines[k])->0;
            &&& ready(steps.at[k], Ctx::Grouped, asked_at(q, lines, j), of, 0)
            &&& value(asked_at(q, lines, j), of, 0) == value(asked_at(q, lines, k), of, 0)
        }
}

/// The term of each such expression has its value also before the columns between: the premise
/// of [`lemma_lines_told`] about them.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_told_apart(
    steps: Steps,
    lines: Seq<Line>,
    grouped: bool,
    m: int,
    l: Lowering,
    q: Asked,
    w: World,
    at: Scope,
    row: Record,
)
    requires
        steps_through(steps, lines, grouped, true),
        grouped || m == lines.len(),
        proved_in(steps.at[0]),
        in_turn(lines, m),
        lines_asked(steps, lines, m, Ctx::Grouped, q),
        stand_apart(steps, lines, m, q),
        comes_before(steps.at[lines.len() as int], l),
        env_fits(l, asked_at(q, lines, m), w),
        has_asked(l, asked_at(q, lines, m), row),
    ensures
        told_apart(
            w,
            sets_of(steps.made[lines.len() as int].after),
            at,
            row,
            values_by(asked_at(q, lines, m), told_from(lines, m)),
        ),
{
    hide(ready);
    hide(fits);
    hide(env_fits);
    hide(has_asked);
    hide(comes_before);
    let n = lines.len() as int;
    let columns = steps.made[n].after;
    let set = sets_of(columns);
    let told = told_from(lines, m);
    let values = values_by(asked_at(q, lines, m), told);
    let pairs = pairs_with(set, values);
    lemma_columns_told(steps, lines, m, grouped, true, n);
    assert forall|i: int, b: int|
        #![trigger set[i], pairs.take(b)]
        0 <= b < i < set.len() implies worth(
        w,
        set[i].1,
        Scope { row: over(row, pairs.take(b)), ..at },
        values[i],
    ) by {
        let k = m + i;
        let here = Scope { row: over(row, pairs.take(b)), ..at };
        let before = asked_at(q, lines, m + b);
        lemma_after_lines(steps, lines, m, true, columns, l, q, w, row, b);
        lemma_asked_by(q, lines, m, i);
        lemma_steps_before(steps, lines, grouped, true, 0, k);
        lemma_steps_before(steps, lines, grouped, true, k, n);
        lemma_before_on(steps.mid[k], steps.at[n], l);
        lemma_asked_before(steps.mid[k], l, before, w, here.row);
        lemma_asked_fits(steps.mid[k], before, w, here);
        let (x, of) = assigned(lines[k])->0;
        assert(columns[i].0@ == x);
        assert(told[i] == (x, of));
        assert(lines[k] == lines[m + i]);
        assert(ready(steps.at[k], Ctx::Grouped, before, of, 0));
        assert(values[i] == value(asked_at(q, lines, k), of, 0));
        assert(super::meaning::value_in(before, of, 0, None) == values[i]);
        assert(set[i].1 == columns[i].1);
    }
}

} // verus!
