//! The lines of `outcome`: what each makes, in their order, against what the pages say that
//! its variable then holds (`meaning::stages::outcomes::assign_all`).
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::get;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
#[cfg(verus_keep_ghost)]
use opentide_yaral::reading::{Kind, Line, Part, Says};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::aggs_read::{has_function, is_said_of, is_total_but, reads_one};
#[cfg(verus_keep_ghost)]
use super::boxes::lemma_grows_on;
#[cfg(verus_keep_ghost)]
use super::expr::{covered, gives_value, lemma_same_ready, ready};
#[cfg(verus_keep_ghost)]
use super::fits::{fits, grows, input_grows, lemma_fits_fewer, proved_in};
#[cfg(verus_keep_ghost)]
use super::kinds::{is_aggregate, typed_as};
#[cfg(verus_keep_ghost)]
use super::meaning::asked::Asked;
#[cfg(verus_keep_ghost)]
use super::meaning::stages::outcomes::{assign_all, assignment};
#[cfg(verus_keep_ghost)]
use super::meaning::value_in as meant;
#[cfg(verus_keep_ghost)]
use super::needs::reads_every;
#[cfg(verus_keep_ghost)]
use super::parts::{preorder, values_of};
#[cfg(verus_keep_ghost)]
use super::query::Outcomes;
#[cfg(verus_keep_ghost)]
use super::{Ctx, Lowering};
#[cfg(verus_keep_ghost)]
use crate::form::{Agg, Aggregate, Term, Value as _};
#[cfg(verus_keep_ghost)]
use crate::told::worth;

verus! {

/// What the lines have made so far: the aggregates of the group, the columns after it and the
/// columns of each row.
pub(super) ghost struct Columns {
    pub aggregates: Seq<Aggregate>,
    pub after: Seq<(String, Term, ByteSpan)>,
    pub rows: Seq<(String, Term, ByteSpan)>,
}

/// The columns of what `outcome` gives.
pub(super) open spec fn columns_of(of: Outcomes) -> Columns {
    Columns { aggregates: of.aggregates@, after: of.after@, rows: of.rows@ }
}

/// The variable that a line assigns and its expression, where no parentheses stand around the
/// line.
pub(super) open spec fn assigned(line: Line) -> Option<(Text, Part)> {
    if line.says matches Says::Part(part) && part.at == line.at {
        assignment(line)
    } else {
        None
    }
}

/// Whether an expression is one call of an aggregate.
pub(super) open spec fn is_bare(of: Part) -> bool {
    of.is matches Kind::Call(call) && is_aggregate(call.name@)
}

/// Whether an aggregate is called anywhere in an expression.
pub(super) open spec fn totals_somewhere(of: Part) -> bool {
    exists|k: int| 0 <= k < preorder(of).len() && is_bare(#[trigger] preorder(of)[k])
}

/// Whether the expression of a line is one that is proved: an aggregate of one argument alone,
/// or an expression whose value is.
pub(super) open spec fn is_line(l: Lowering, of: Part, aggregating: bool) -> bool {
    if is_bare(of) {
        &&& aggregating
        &&& of.is matches Kind::Call(call) && reads_one(call, 1) && has_function(l, call.name@)
    } else {
        covered(of, 0)
    }
}

/// Whether each line is.
pub(super) open spec fn are_lines(l: Lowering, lines: Seq<Line>, aggregating: bool) -> bool {
    forall|k: int|
        0 <= k < lines.len() ==> (assigned(#[trigger] lines[k]) matches Some((_, of)) ==> is_line(
            l,
            of,
            aggregating,
        ))
}

/// Whether a list is another and a column of this name after it, whose term is the value of an
/// expression.
pub(super) open spec fn adds_value(
    was: Lowering,
    mid: Lowering,
    had: Seq<(String, Term, ByteSpan)>,
    now: Seq<(String, Term, ByteSpan)>,
    name: Text,
    of: Part,
    ctx: Ctx,
) -> bool {
    &&& now.len() == had.len() + 1
    &&& now.take(had.len() as int) == had
    &&& now[had.len() as int].0@ == name
    &&& gives_value(was, mid, now[had.len() as int].1, of, ctx, 0)
}

/// What a line makes: an aggregate alone is one of the group under the name of the line; else
/// the value of its expression is a column after the group, or, where nothing is grouped, of
/// each row. Of a line that is neither, in a query that aggregates without `match`, nothing is
/// said here.
pub(super) open spec fn adds(
    was: Lowering,
    mid: Lowering,
    had: Columns,
    now: Columns,
    name: Text,
    of: Part,
    grouped: bool,
    aggregating: bool,
) -> bool {
    if is_bare(of) {
        &&& now.after == had.after && now.rows == had.rows
        &&& now.aggregates.len() == had.aggregates.len() + 1
        &&& now.aggregates.take(had.aggregates.len() as int) == had.aggregates
        &&& of.is matches Kind::Call(call) && is_total_but(
            was,
            mid,
            now.aggregates[had.aggregates.len() as int],
            call.name@,
            name,
            values_of(call.args@)[0],
            1,
            reads_every(was, values_of(call.args@)[0]),
        )
    } else if !aggregating {
        &&& now.aggregates == had.aggregates && now.after == had.after
        &&& adds_value(was, mid, had.rows, now.rows, name, of, Ctx::Above)
    } else if grouped {
        &&& now.rows == had.rows
        &&& had.aggregates.len() <= now.aggregates.len()
        &&& now.aggregates.take(had.aggregates.len() as int) == had.aggregates
        &&& !totals_somewhere(of) ==> now.aggregates == had.aggregates
        &&& adds_value(was, mid, had.after, now.after, name, of, Ctx::Grouped)
    } else {
        true
    }
}

/// Whether the names that are defined are all that has changed, but for what may grow.
pub(super) open spec fn defines(mid: Lowering, is: Lowering, name: Text) -> bool {
    &&& grows(mid, Lowering { defined: mid.defined, ..is })
    &&& is.defined.at(name) is Some
    &&& forall|other: Text|
        other != name ==> #[trigger] is.defined.at(other) == mid.defined.at(other)
}

/// Whether a line of `outcome` made this, where `mid` is the lowering as its expression left
/// it.
pub(super) open spec fn line_makes(
    was: Lowering,
    mid: Lowering,
    is: Lowering,
    had: Columns,
    now: Columns,
    line: Line,
    grouped: bool,
    aggregating: bool,
) -> bool {
    &&& grows(was, mid)
    &&& match assigned(line) {
        Some((name, of)) => defines(mid, is, name) && typed_as(
            was,
            of,
            is.defined.at(name)->0 is Enum,
        ) && adds(
            was,
            mid,
            had,
            now,
            name,
            of,
            grouped,
            aggregating,
        ),
        None => grows(mid, is) && now == had,
    }
}

/// The steps of a lowering through the lines of `outcome`: before each line and after the last,
/// what was made by then, and the lowering as each expression left it.
pub(super) ghost struct Steps<'a, 's> {
    pub at: Seq<Lowering<'a, 's>>,
    pub made: Seq<Columns>,
    pub mid: Seq<Lowering<'a, 's>>,
}

/// Whether each line made what it says, one after the other.
pub(super) open spec fn steps_through(
    steps: Steps,
    lines: Seq<Line>,
    grouped: bool,
    aggregating: bool,
) -> bool {
    &&& steps.at.len() == lines.len() + 1
    &&& steps.made.len() == lines.len() + 1
    &&& steps.mid.len() == lines.len()
    &&& steps.made[0] == (Columns { aggregates: seq![], after: seq![], rows: seq![] })
    &&& forall|k: int|
        0 <= k < lines.len() ==> line_makes(
            steps.at[k],
            #[trigger] steps.mid[k],
            steps.at[k + 1],
            steps.made[k],
            steps.made[k + 1],
            lines[k],
            grouped,
            aggregating,
        )
}

/// One line more.
pub(super) proof fn lemma_one_step(
    steps: Steps,
    lines: Seq<Line>,
    i: int,
    mid: Lowering,
    is: Lowering,
    now: Columns,
    grouped: bool,
    aggregating: bool,
)
    requires
        0 <= i < lines.len(),
        steps_through(steps, lines.take(i), grouped, aggregating),
        line_makes(steps.at[i], mid, is, steps.made[i], now, lines[i], grouped, aggregating),
    ensures
        steps_through(
            Steps { at: steps.at.push(is), made: steps.made.push(now), mid: steps.mid.push(mid) },
            lines.take(i + 1),
            grouped,
            aggregating,
        ),
{
    let next = Steps {
        at: steps.at.push(is),
        made: steps.made.push(now),
        mid: steps.mid.push(mid),
    };
    let all = lines.take(i + 1);
    assert forall|k: int| 0 <= k < all.len() implies line_makes(
        next.at[k],
        #[trigger] next.mid[k],
        next.at[k + 1],
        next.made[k],
        next.made[k + 1],
        all[k],
        grouped,
        aggregating,
    ) by {
        if k < i {
            assert(next.mid[k] == steps.mid[k]);
            assert(all[k] == lines.take(i)[k]);
        }
    }
}

/// What the pages ask of a row when a line is read: its variables have what the lines before
/// it gave them.
pub(super) open spec fn asked_at(q: Asked, lines: Seq<Line>, k: int) -> Asked {
    Asked { held: assign_all(q, lines.take(k)), ..q }
}

/// The column that a line makes has the value that the pages say its variable then holds, on a
/// row that has what the lines before it made.
pub(super) proof fn lemma_line_assigns(
    steps: Steps,
    lines: Seq<Line>,
    grouped: bool,
    aggregating: bool,
    k: int,
    q: Asked,
    w: World,
    s: Scope,
)
    requires
        steps_through(steps, lines, grouped, aggregating),
        0 <= k < lines.len(),
        proved_in(steps.at[k]),
        aggregating ==> grouped,
        assigned(lines[k]) matches Some((_, of)) && !is_bare(of) && ready(
            steps.at[k],
            if aggregating {
                Ctx::Grouped
            } else {
                Ctx::Above
            },
            asked_at(q, lines, k),
            of,
            0,
        ),
        fits(
            steps.mid[k],
            if aggregating {
                Ctx::Grouped
            } else {
                Ctx::Above
            },
            asked_at(q, lines, k),
            w,
            s,
        ),
    ensures
        ({
            let (name, _) = assigned(lines[k])->0;
            let made = if aggregating {
                steps.made[k + 1].after
            } else {
                steps.made[k + 1].rows
            };
            &&& made.len() > 0 && made.last().0@ == name
            &&& worth(w, made.last().1, s, assign_all(q, lines.take(k + 1))[name])
        }),
{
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
    let next = lines.take(k + 1);
    assert(next.drop_last() =~= lines.take(k));
    assert(next.last() == lines[k]);
    let (name, of) = assigned(lines[k])->0;
    assert(assign_all(q, next)[name] == super::meaning::value(asked_at(q, lines, k), of, 0));
}

/// What an expression is worth does not depend on the aggregates that wait for a name.
pub(super) proof fn lemma_value_aside(
    was: Lowering,
    start: Lowering,
    mid: Lowering,
    is: Lowering,
    term: Term,
    of: Part,
)
    requires
        proved_in(was),
        start == (Lowering { aggregating: start.aggregating, ..was }),
        is == (Lowering { aggregating: is.aggregating, ..mid }),
        gives_value(start, mid, term, of, Ctx::Grouped, 0),
    ensures
        gives_value(was, is, term, of, Ctx::Grouped, 0),
{
    assert forall|i: int| 0 <= i < was.inputs@.len() implies input_grows(
        was.inputs@[i],
        #[trigger] start.inputs@[i],
    ) by {}
    assert forall|i: int| 0 <= i < mid.inputs@.len() implies input_grows(
        mid.inputs@[i],
        #[trigger] is.inputs@[i],
    ) by {}
    lemma_grows_on(was, start, mid);
    lemma_grows_on(was, mid, is);
    assert forall|q: Asked, w: World, s: Scope|
        #![trigger fits(is, Ctx::Grouped, q, w, s), meant(q, of, 0, None)]
        fits(is, Ctx::Grouped, q, w, s) && ready(was, Ctx::Grouped, q, of, 0) implies worth(
        w,
        term,
        s,
        meant(q, of, 0, None),
    ) by {
        lemma_same_ready(was, start, Ctx::Grouped, q, of, 0);
        lemma_fits_fewer(mid, is, Ctx::Grouped, q, w, s);
    }
}

/// What a term is worth is told of a lowering before one that has grown.
pub(super) proof fn lemma_value_told(
    was: Lowering,
    start: Lowering,
    is: Lowering,
    term: Term,
    of: Part,
    ctx: Ctx,
)
    requires
        proved_in(was),
        grows(was, start),
        gives_value(start, is, term, of, ctx, 0),
    ensures
        grows(start, is),
        gives_value(was, is, term, of, ctx, 0),
{
    lemma_grows_on(was, start, is);
    assert forall|q: Asked, w: World, s: Scope|
        #![trigger fits(is, ctx, q, w, s), meant(q, of, 0, None)]
        fits(is, ctx, q, w, s) && ready(was, ctx, q, of, 0) implies worth(
        w,
        term,
        s,
        meant(q, of, 0, None),
    ) by {
        lemma_same_ready(was, start, ctx, q, of, 0);
    }
}

/// The same of an aggregate.
pub(super) proof fn lemma_total_told(
    was: Lowering,
    start: Lowering,
    is: Lowering,
    made: Aggregate,
    name: Text,
    column: Text,
    of: Part,
    whole: bool,
)
    requires
        proved_in(was),
        grows(was, start),
        is_total_but(start, is, made, name, column, of, 1, whole),
    ensures
        grows(start, is),
        is_total_but(was, is, made, name, column, of, 1, whole),
{
    let (agg, t) = choose|agg: Agg, t: Term| #[trigger]
        is_said_of(made, name, column, is.search, agg, t) && gives_value(
            start,
            is,
            t,
            of,
            Ctx::Above,
            1,
        ) && (whole ==> get(made.formal(), "where"@) is None);
    lemma_grows_on(was, start, is);
    assert forall|q: Asked, w: World, s: Scope|
        #![trigger fits(is, Ctx::Above, q, w, s), meant(q, of, 1, None)]
        fits(is, Ctx::Above, q, w, s) && ready(was, Ctx::Above, q, of, 1) implies worth(
        w,
        t,
        s,
        meant(q, of, 1, None),
    ) by {
        lemma_same_ready(was, start, Ctx::Above, q, of, 1);
    }
    assert(gives_value(was, is, t, of, Ctx::Above, 1));
    assert(is_said_of(made, name, column, is.search, agg, t));
}

/// The names that lines assign.
pub(super) open spec fn assigns(lines: Seq<Line>, name: Text) -> bool {
    exists|k: int|
        0 <= k < lines.len() && (assignment(#[trigger] lines[k]) matches Some((x, _)) && x == name)
}

/// A line changes the value of its own variable alone, so each variable has at the end what its
/// last line gave it.
pub(super) proof fn lemma_assigned_last(q: Asked, lines: Seq<Line>, k: int, name: Text)
    requires
        0 <= k <= lines.len(),
        !assigns(lines.skip(k), name),
    ensures
        assign_all(q, lines).dom().contains(name) == assign_all(q, lines.take(k)).dom().contains(
            name,
        ),
        assign_all(q, lines)[name] == assign_all(q, lines.take(k))[name],
    decreases lines.len() - k,
{
    if k == lines.len() {
        assert(lines.take(k) =~= lines);
    } else {
        let less = lines.drop_last();
        assert(less.take(k) =~= lines.take(k));
        assert(lines.skip(k)[lines.len() - 1 - k] == lines.last());
        assert forall|i: int| 0 <= i < less.skip(k).len() implies less.skip(k)[i] == lines.skip(
            k,
        )[i] by {}
        assert(!assigns(less.skip(k), name)) by {
            if assigns(less.skip(k), name) {
                let i = choose|i: int|
                    0 <= i < less.skip(k).len() && (assignment(
                        #[trigger] less.skip(k)[i],
                    ) matches Some((x, _)) && x == name);
                assert(assignment(lines.skip(k)[i]) is Some);
            }
        }
        lemma_assigned_last(q, less, k, name);
    }
}

} // verus!
