//! What a run gives the one input of a rule with one event variable.
//!
//! `returned::source_feeds` asks that the source gives the rows of each input what the pages read
//! of its events. Here that is proved of a rule of one variable ([`rule_of_one`]) over a run whose
//! table of events is the one that the query is asked of ([`run_read`]), where each event has what
//! the schema gives it ([`events_read`]): [`lemma_lone_fed`]. Nothing of the lowering is asked but
//! that it reads the text of the query by YARA-L's profile.
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::env::{Scope, Tuple};
use opentide_semantics::json as formal;
use opentide_semantics::kept_columns::lemma_with;
use opentide_semantics::meaning::World;
use opentide_semantics::value::{Record, Text, Value, column, holds, one, value_at, with};
use opentide_yaral::reading::{Part, Path, Query, Window as Matched};
use vstd::prelude::*;

use super::above::own_columns;
use super::aboved::{none_too_large, read_below, widest};
use super::chosen::{all_picks, lemma_picks_named};
use super::event_rows::{event_shaped, has_no_element};
use super::fed::{Fed, input_right, names_right, source_stored, source_told, stored_rows};
use super::fields::Source as From;
use super::fits::{answers_boxes, input_of};
use super::fits::{comes_from, input_grows, widens};
use super::handing::{has_values, lemma_all_assigned, own_value};
use super::joins::{in_blocks, input_over, reads_as_told, same_columns, same_tests};
use super::laid::layout_of;
use super::laid_fits::{
    event_plain, events_plain, is_single, is_told, lemma_bound_set, lemma_held_over,
    lemma_held_reads, lemma_layout_told, lemma_own_kept, lemma_rows_fit, run_fits,
};
use super::laid_lines::{lemma_laid_ready, lines_valued};
use super::laid_right::lemma_input_right;
use super::lines::Steps;
use super::lone_above::lemma_col_line;
use super::meaning::asked::Root;
use super::meaning::fields::{start, steps_of};
use super::meaning::stages::conditions::may_lack;
use super::meaning::stages::copies::groups_read;
use super::meaning::stages::data::{Source, data_of};
use super::meaning::stages::events::{Bound, Ctx as Pages, Picks, rows_of, source_of};
use super::meaning::stages::events::{Member, asked_of, present};
use super::meaning::stages::groups::{Span, keeps, nanos, spans_of, step_name, window_of};
use super::meaning::stages::reads::from_of;
use super::meaning::stages::reads::{
    Use, all_uses, crossed, match_by, parts_of, reading_parts, uses, variables,
};
use super::members::{member_of, options_of};
use super::own::zeros_single;

use super::ordinary::lemma_col_named;
use super::ordinary::{
    Made as Lines, assigned_once, cols_of, fed_of, finds_inputs, is_choice, lemma_picked_choice,
    lemma_same_sizes, lines_ready, literal_lines, made_right, only, ordinary_lines, rows_fit,
    var_of,
};
use super::paired::vars_of;
use super::plans::zeros_put;
use super::query::Window;
use super::read_rows::{Reads, bare_row, reads_over, row_is};
use super::read_vars::{lemma_all_vars, lemma_names_variables, lists_plain};
use super::relaid::events_alone;
use super::relaid::{all_laid, is_laid, is_own, part_plain, path_plain, reading, reads_plainly};
use super::row_keys::is_of;
use super::ruled::{Given, lines_fed};
use super::sifted::{is_all, pairs_with, sets_turned, sieves, sifted, sifts, unread};
use super::single::{feeds_lone, lone_given, windows_on};
use super::spans::{Lie, lies};
use super::started::{are_found, inputs_differ, joins_some, names_input};
use super::stood::{
    all_given, assigns, defined, defines, given_by, is_line, line_at, plain_lines, plain_query,
};
use super::tied::{are_chained, are_named, fed_with, feds_made};
use super::tied::{are_tied, lemma_tied_grown};
use super::unnested::{Reading, shaped_in};
use super::whole::{Joining, Made, Whole, linked_as, lone_as};
use super::windowed::{any_row, clocked};
use super::windows::{block_start, timed};
use super::zeroed::{lemma_row_choice, values_plain, values_typed};
use super::{Ctx, Lowering};
use crate::form::{Predicate, Term, Value as _};
use crate::told::rows::within;
use opentide_semantics::formed::admits;
use opentide_semantics::nodes::event_row;
use opentide_semantics::text::fits;

verus! {

// ---- Columns and tests that are written alike
/// What sets some columns sets any that are written as they are.
proof fn lemma_sets_alike(
    j: formal::Json,
    from: formal::Json,
    a: Seq<(String, Term)>,
    b: Seq<(String, Term)>,
)
    requires
        sets_turned(j, from, a),
        same_columns(a, b),
    ensures
        sets_turned(j, from, b),
    decreases a.len(),
{
    if a.len() > 0 {
        let (n, m) = choose|n: int, m: formal::Json|
            0 <= n < a.len() && #[trigger] super::own_rows::sets_over(j, m, a.skip(n)) && unread(
                a,
                n,
            ) && sets_turned(m, from, a.take(n));
        assert forall|k: int| 0 <= k < a.len() implies (#[trigger] a[k]).0@ == b[k].0@
            && a[k].1.formal() == b[k].1.formal() by {}
        assert(crate::made::each_pair(a.skip(n)) == crate::made::each_pair(b.skip(n))) by {
            assert(a.skip(n).map_values(|one: (String, Term)| crate::made::pair(one)) =~= b.skip(
                n,
            ).map_values(|one: (String, Term)| crate::made::pair(one))) by {
                assert forall|k: int| 0 <= k < a.skip(n).len() implies crate::made::pair(
                    #[trigger] a.skip(n)[k],
                ) == crate::made::pair(b.skip(n)[k]) by {
                    assert(a[n + k].0@ == b[n + k].0@);
                }
            }
        }
        assert(super::own_rows::sets_over(j, m, b.skip(n)));
        assert(unread(b, n)) by {
            assert forall|c: int, i: int|
                n <= c < i < b.len() implies !#[trigger] super::sifted::reads_name(
                b[i].1.formal(),
                b[c].0@,
            ) by {
                assert(a[i].1.formal() == b[i].1.formal() && a[c].0@ == b[c].0@);
                assert(!super::sifted::reads_name(a[i].1.formal(), a[c].0@));
            }
        }
        assert(same_columns(a.take(n), b.take(n))) by {
            assert forall|k: int| 0 <= k < n implies (#[trigger] a.take(n)[k]).0@ == b.take(n)[k].0@
                && a.take(n)[k].1.formal() == b.take(n)[k].1.formal() by {
                assert(a[k].0@ == b[k].0@);
            }
        }
        lemma_sets_alike(m, from, a.take(n), b.take(n));
    }
}

/// What filters by some tests filters by any that are written as they are.
proof fn lemma_sifts_alike(
    j: formal::Json,
    from: formal::Json,
    a: Seq<Predicate>,
    b: Seq<Predicate>,
)
    requires
        sifts(j, from, a),
        same_tests(a, b),
    ensures
        sifts(j, from, b),
    decreases a.len(),
{
    if a.len() > 0 {
        let m = choose|m: formal::Json| #[trigger]
            sieves(j, m, a.last().formal()) && sifts(m, from, a.drop_last());
        assert(a[a.len() - 1].formal() == b[b.len() - 1].formal());
        assert(sieves(j, m, b.last().formal()));
        assert(same_tests(a.drop_last(), b.drop_last())) by {
            assert forall|k: int| 0 <= k < a.len() - 1 implies (
            #[trigger] a.drop_last()[k]).formal() == b.drop_last()[k].formal() by {
                assert(a[k].formal() == b[k].formal());
            }
        }
        lemma_sifts_alike(m, from, a.drop_last(), b.drop_last());
    }
}

/// So a plan reads over another with any that are written alike.
proof fn lemma_reads_alike(
    input: super::fields::Input,
    j: formal::Json,
    from: formal::Json,
    c: Seq<(String, Term)>,
    t: Seq<Predicate>,
    bound: Seq<(String, Term)>,
    tests: Seq<Predicate>,
)
    requires
        reads_over(input, j, from, c, t),
        same_columns(c, bound),
        same_tests(t, tests),
    ensures
        reads_over(input, j, from, bound, tests),
{
    let (m, k) = choose|m: formal::Json, k: formal::Json|
        #![trigger sifted(j, m, t), sets_turned(m, k, c)]
        sifted(j, m, t) && sets_turned(m, k, c) && if input.source is Stage {
            k == from
        } else {
            super::node_rows::chained(
                input.depths@,
                k,
                from,
                input.depths@.len() as int,
                super::node_rows::last_of(input.depths@, input.depths@.len() as int),
            )
        };
    lemma_sets_alike(m, k, c, bound);
    assert(sifted(j, m, tests)) by {
        if sifts(j, m, t) {
            lemma_sifts_alike(j, m, t, tests);
        } else {
            let all = choose|all: Predicate| #[trigger]
                sieves(j, m, all.formal()) && is_all(all, t);
            assert(is_all(all, tests)) by {
                assert forall|p: opentide_semantics::module::Predicate| #[trigger]
                    crate::made::says(all.formal(), p) implies (
                p matches opentide_semantics::module::Predicate::All(ps) && crate::made::each_says(
                    tests,
                    ps,
                )) by {
                    if let opentide_semantics::module::Predicate::All(ps) = p {
                        assert(crate::made::each_says(t, ps));
                        assert forall|i: int| 0 <= i < tests.len() implies crate::made::says(
                            (#[trigger] tests[i]).formal(),
                            ps[i],
                        ) by {
                            assert(t[i].formal() == tests[i].formal());
                        }
                    }
                }
            }
        }
    }
}

// ---- What is asked of the rule and of the run
/// Whether the lines of a query compare plain fields of one event variable with literals or give a
/// placeholder one of them, each placeholder at most one of each variable, and its `match` lists
/// placeholders alone.
pub(super) open spec fn rule_of_events(query: Query) -> bool {
    &&& reads_plainly(query)
    &&& literal_lines(query)
    &&& assigned_once(query)
    &&& super::match_held::lists_names(query)
    &&& forall|i: int, x: Text| #[trigger] defines(query, i, x) ==> is_single(x)
}

/// Whether it is such a rule of one event variable.
pub(super) open spec fn rule_of_one(query: Query, v: Text) -> bool {
    &&& forall|u: Text| #[trigger] variables(query).contains(u) <==> u == v
    &&& rule_of_events(query)
}

/// Whether what the pages ask with is what a run has: its environment, its time, its answers, and
/// its events as the rows that the query reads.
pub(super) open spec fn run_read(ctx: Pages, w: World) -> bool {
    &&& ctx.base.env == w.env
    &&& ctx.base.own == w.module.tokenizers
    &&& ctx.base.now == w.run.now
    &&& !ctx.base.search
    &&& ctx.data == data_of(w.env, w.run)
    &&& admits(w.module, w.env)
    &&& answers_boxes(ctx.base, w)
    &&& zeros_single(ctx.base)
}

/// Whether an event has what the schema gives it at each plain field and on the way to it, and no
/// column with a name that is the module's or the lowering's own.
pub(super) open spec fn event_read(e: Record) -> bool {
    &&& event_plain(e)
    &&& has_no_element(e)
    &&& forall|path: Path, k: int| #[trigger]
        path_plain(path) && 0 < k <= steps_of(path).len() ==> shaped_at(
            e,
            #[trigger] steps_of(path).take(k),
        )
}

/// Whether what an event has at some steps, read as one value or as a list, is of the shape that
/// the schema gives it.
pub(super) open spec fn shaped_at(e: Record, under: Seq<super::meaning::asked::Step>) -> bool {
    forall|r: Reading|
        r.under == under ==> #[trigger] shaped_in(
            super::laid::message_at(From::Events),
            Value::Map(e),
            r,
        )
}

/// Whether an event and copy of a variable has a value of each field of it that gives a placeholder
/// one.
pub(super) open spec fn own_given(ctx: Pages, v: Text, b: Bound) -> bool {
    forall|i: int, x: Text| #[trigger]
        defines(ctx.query, i, x) && defined(line_at(ctx.query, i))->Some_0.1.of@ == v ==> !(one(
            given_by(ctx, only(v, b), i),
        ) is Missing)
}

/// Whether each event is such a one, and each choice of one and of its copies for a variable has a
/// value of each field of it that gives a placeholder one, and one value of each that a line reads.
pub(super) open spec fn events_read(ctx: Pages, v: Text) -> bool {
    &&& forall|k: int|
        0 <= k < ctx.data.events.len() ==> event_read((#[trigger] ctx.data.events[k]).record)
    &&& forall|b: Bound| #[trigger]
        is_choice(ctx, only(v, b)) ==> own_given(ctx, v, b) && lines_valued(ctx, v, b)
}

/// Whether the block of the time of each event starts at a time that a time can say.
pub(super) open spec fn starts_fit(ctx: Pages, l: Lie) -> bool {
    forall|k: int|
        0 <= k < ctx.data.events.len() ==> ((#[trigger] ctx.data.events[k]).time matches Some(t)
            ==> fits(block_start(t, l.size, l.origin)))
}

// ---- The one input
/// The code has one input for such a rule, and nothing joins it.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_one_input(query: Query, lines: Lines, join: Joining, v: Text)
    requires
        rule_of_one(query, v),
        lists_plain(query),
        query.matched@.len() <= 1,
        joins_some(query),
        are_named(lines, join, query),
        are_chained(lines, join),
    ensures
        lines.was.inputs@.len() == 1,
        lines.was.inputs@[0].var@ == v,
        join.l.inputs@.len() == 1,
        join.l.inputs@[0].var@ == v,
        join.links.len() == 1,
        join.chain.len() == 1,
        join.chain[0].0 == 0,
        vars_of(join.links) =~= seq![v],
{
    hide(reads_plainly);
    hide(lists_plain);
    hide(variables);
    hide(names_input);
    let inputs = lines.was.inputs@;
    let some = choose|u: Text| #[trigger] names_input(query, u);
    assert forall|i: int| 0 <= i < inputs.len() implies (#[trigger] inputs[i]).var@ == v by {
        assert(names_input(query, some) ==> names_input(query, inputs[i].var@));
        lemma_names_variables(query, inputs[i].var@);
        assert(variables(query).contains(inputs[i].var@));
    }
    if inputs.len() > 1 {
        assert(inputs[0].var@ != inputs[1].var@);
    }
    assert(join.chain[0].0 < 1);
    assert(vars_of(join.links)[0] == var_of(lines, 0));
}

/// The rows that the run has in the table of the events are the events of the query, each with its
/// time.
#[verifier::spinoff_prover]
proof fn lemma_run_rows(ctx: Pages, w: World)
    requires
        run_read(ctx, w),
    ensures
        ({
            let rows = stored_rows(w, "events"@);
            &&& ctx.data.events.len() == rows.len()
            &&& forall|k: int|
                0 <= k < rows.len() ==> (#[trigger] ctx.data.events[k]).record == rows[k].row && (
                ctx.data.events[k].time matches Some(t) && timed(rows[k].row, "$time"@, t))
        }),
{
    let rows = stored_rows(w, "events"@);
    assert(ctx.data.events =~= rows.map_values(
        |t: Tuple| super::meaning::stages::data::sourced(t),
    ));
    assert forall|k: int| 0 <= k < rows.len() implies (#[trigger] ctx.data.events[k]).record
        == rows[k].row && (ctx.data.events[k].time matches Some(t) && timed(
        rows[k].row,
        "$time"@,
        t,
    )) by {
        assert(ctx.data.events[k] == super::meaning::stages::data::sourced(rows[k]));
        lemma_row_time(w, k);
        super::linked::lemma_column_at(rows[k].row, "$time"@);
    }
}

/// Each row of the run's events has a time.
#[verifier::spinoff_prover]
proof fn lemma_row_time(w: World, k: int)
    requires
        0 <= k < stored_rows(w, "events"@).len(),
    ensures
        value_at(stored_rows(w, "events"@)[k].row, "$time"@) is Time,
{
    let rows = stored_rows(w, "events"@);
    let e = choose|e: opentide_semantics::env::Event| rows[k].row == #[trigger] event_row(e);
    let timed = with(opentide_semantics::nodes::stored(e.fields), "$time"@, Value::Time(e.time));
    let came = with(timed, "$arrived"@, Value::Time(e.arrived));
    let named = with(came, "$id"@, Value::Str(e.id));
    reveal_strlit("$time");
    reveal_strlit("$arrived");
    reveal_strlit("$id");
    reveal_strlit("$source");
    assert("$time"@[1] != "$arrived"@[1]);
    assert("$time"@[1] != "$id"@[1]);
    assert("$time"@[1] != "$source"@[1]);
    lemma_with(
        opentide_semantics::nodes::stored(e.fields),
        "$time"@,
        Value::Time(e.time),
        "$time"@,
    );
    lemma_with(timed, "$arrived"@, Value::Time(e.arrived), "$time"@);
    lemma_with(came, "$id"@, Value::Str(e.id), "$time"@);
    lemma_with(named, "$source"@, Value::Str(e.source), "$time"@);
}

/// What the meaning says of the rows of the variable is so of the rows of the run.
#[verifier::spinoff_prover]
proof fn lemma_run_told(ctx: Pages, w: World, v: Text, r: Reads)
    requires
        run_read(ctx, w),
        events_read(ctx, v),
        reads_plainly(ctx.query),
        ctx.query.setup@.len() == 0,
        source_of(ctx, v) is Events,
        r.came == source_of(ctx, v),
        r.events == stored_rows(w, "events"@),
        r.input.source is Events,
        is_laid(r.input, reading(ctx.query)),
    ensures
        source_told(ctx, any_row(), v, r),
{
    hide(is_laid);
    hide(reading);
    hide(event_plain);
    hide(has_no_element);
    hide(path_plain);
    hide(layout_of);
    hide(stored_rows);
    lemma_run_rows(ctx, w);
    lemma_layout_told(r.input, reading(ctx.query));
    let lay = layout_of(r.input);
    assert forall|i: int| 0 <= i < r.events.len() implies event_shaped(
        lay,
        (#[trigger] r.events[i]).row,
    ) && has_no_element(r.events[i].row) by {
        let e = ctx.data.events[i].record;
        assert(event_read(e));
        assert forall|d: int, j: int|
            0 <= d < lay.reads.len() && 0 <= j < lay.reads[d].len() implies shaped_in(
            lay.of,
            Value::Map(e),
            #[trigger] lay.reads[d][j],
        ) by {
            let one = lay.reads[d][j];
            assert(is_told(one));
            let (path, k) = choose|path: Path, k: int| #[trigger]
                path_plain(path) && !is_own(path) && 0 < k <= steps_of(path).len() && one.under
                    == #[trigger] steps_of(path).take(k) && (!one.list ==> k == steps_of(
                    path,
                ).len());
            assert(shaped_at(e, steps_of(path).take(k)));
        }
    }
}

// ---- The lowerings that read it
/// What is asked of the lowering that joins the events: it reads the query's own text by YARA-L's
/// profile, and no number of it was too large.
pub(super) open spec fn reads_text(l: Lowering, ctx: Pages) -> bool {
    &&& ctx.base.query == l.session.source()
    &&& l.profile.says().language == "yaral"@
    &&& none_too_large(l)
}

/// A variable that has an input is one of the query's.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_input_variable(query: Query, lines: Lines, join: Joining, i: int)
    requires
        lists_plain(query),
        query.matched@.len() <= 1,
        joins_some(query),
        are_named(lines, join, query),
        0 <= i < lines.was.inputs@.len(),
    ensures
        variables(query).contains(var_of(lines, i)),
{
    hide(lists_plain);
    hide(variables);
    hide(names_input);
    let inputs = lines.was.inputs@;
    let some = choose|u: Text| #[trigger] names_input(query, u);
    assert(names_input(query, some) ==> names_input(query, inputs[i].var@));
    lemma_names_variables(query, inputs[i].var@);
}

/// The input of a variable is the first that has it.
proof fn lemma_input_found(inputs: Seq<super::fields::Input>, v: Text, from: int, i: int)
    requires
        0 <= from <= i < inputs.len(),
        inputs[i].var@ == v,
        forall|k: int| 0 <= k < i ==> (#[trigger] inputs[k]).var@ != v,
    ensures
        super::fits::input_from(inputs, v, from) == Some(i),
    decreases i - from,
{
    if from < i {
        assert(inputs[from].var@ != v);
        lemma_input_found(inputs, v, from + 1, i);
    }
}

/// The lowerings that read the lines and `match` have less than the one of all columns, and that one
/// is laid by the query, each of its inputs.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_all_lowerings(
    of: Whole,
    made: Made,
    steps: Steps,
    parts: Seq<Part>,
    lines: Lines,
    join: Joining,
    ctx: Pages,
    w: World,
)
    requires
        are_tied(of, made, ctx.query, steps, parts, lines, join),
        plain_query(ctx),
        rule_of_events(ctx.query),
        run_read(ctx, w),
        reads_text(join.l, ctx),
        forall|i: int|
            0 <= i < lines.was.inputs@.len() ==> variables(ctx.query).contains(
                (#[trigger] lines.was.inputs@[i]).var@,
            ),
        forall|v: Text| #[trigger] variables(ctx.query).contains(v) ==> source_of(ctx, v) is Events,
    ensures
        ({
            let wide = read_below(made, join);
            &&& widens(lines.l, wide)
            &&& widens(Lowering { rows: false, ..made.first }, wide)
            &&& wide.inputs == join.l.inputs
            &&& wide.placeholders == join.l.placeholders
            &&& !wide.rows
            &&& run_fits(wide, ctx, w)
            &&& join.l.inputs@.len() == lines.was.inputs@.len()
            &&& lines.l.inputs@.len() == lines.was.inputs@.len()
            &&& lines.was.inputs@.len() <= usize::MAX
            &&& !lines.l.search
        }),
        forall|i: int|
            #![trigger join.l.inputs@[i]]
            0 <= i < join.l.inputs@.len() ==> {
                let (wide, v) = (read_below(made, join), var_of(lines, i));
                &&& join.l.inputs@[i].var@ == v
                &&& join.l.inputs@[i].shown@ == super::started::shown_as(v)
                &&& join.l.inputs@[i].source is Events
                &&& variables(ctx.query).contains(v)
                &&& own_columns(wide, i)
                &&& is_laid(join.l.inputs@[i], reading(ctx.query))
                &&& input_of(lines.l, v) == Some(i)
                &&& lines.l.inputs@[i].source is Events
            },
        forall|name: Text| #[trigger]
            join.l.placeholders.at(name) is Some ==> assigns(ctx.query, name),
{
    hide(made_right);
    hide(super::conditions::are_conditions);
    hide(zeros_put);
    hide(linked_as);
    hide(super::lines::steps_through);
    hide(is_laid);
    hide(reading);
    hide(reads_plainly);
    hide(literal_lines);
    let (wide, first) = (read_below(made, join), Lowering { rows: false, ..made.first });
    let n = ctx.query.outcome@.len() as int;
    lemma_tied_grown(of, made, ctx.query, steps, parts, lines, join);
    let (last, end) = (Lowering { defined: made.first.defined, ..made.last }, join.l);
    assert(widens(made.first, last) && widens(made.last, end) && widens(lines.l, first));
    super::ruled::lemma_tied_joins(of, made, ctx.query, steps, parts, lines, join);
    let inputs = lines.was.inputs@;
    assert(are_found(inputs, ctx.query) && join.l.inputs@.len() == inputs.len() && inputs.len()
        <= usize::MAX) by {
        reveal(are_named);
    }
    assert(inputs_differ(inputs));
    assert forall|i: int| 0 <= i < inputs.len() implies {
        let v = var_of(lines, i);
        &&& (#[trigger] end.inputs@[i]).var@ == v
        &&& end.inputs@[i].shown@ == super::started::shown_as(v)
        &&& variables(ctx.query).contains(v)
        &&& end.inputs@[i].source is Events
        &&& input_grows(lines.l.inputs@[i], first.inputs@[i])
        &&& input_grows(made.first.inputs@[i], last.inputs@[i])
        &&& input_grows(made.last.inputs@[i], end.inputs@[i])
    } by {
        let v = var_of(lines, i);
        assert(end.inputs@[i].var == inputs[i].var && end.inputs@[i].shown == inputs[i].shown
            && end.inputs@[i].source == inputs[i].source) by {
            reveal(are_named);
        }
        assert(inputs[i].shown@ == super::started::shown_as(inputs[i].var@));
        assert(variables(ctx.query).contains(inputs[i].var@));
        assert(source_of(ctx, v) == from_of(ctx.query, Set::empty(), v));
        assert(comes_from(end.inputs@[i].source, from_of(ctx.query, Set::empty(), v)));
    }
    assert(widens(first, wide)) by {
        assert forall|i: int| 0 <= i < first.inputs@.len() implies input_grows(
            first.inputs@[i],
            #[trigger] wide.inputs@[i],
        ) by {}
    }
    assert(widens(lines.l, wide)) by {
        assert forall|i: int| 0 <= i < lines.l.inputs@.len() implies input_grows(
            lines.l.inputs@[i],
            #[trigger] wide.inputs@[i],
        ) by {}
        assert forall|name: Text| #[trigger]
            super::fits::has_counted(lines.l, name) implies super::fits::has_counted(
            wide,
            name,
        ) by {
            assert(super::fits::has_counted(first, name));
        }
    }
    assert(events_alone(end.inputs@)) by {
        assert forall|i: int| 0 <= i < end.inputs@.len() implies (
        #[trigger] end.inputs@[i]).source is Events by {
            assert(end.inputs@[i].var@ == var_of(lines, i));
        }
    }
    assert(!end.search);
    assert(all_laid(end, ctx.query));
    assert forall|name: Text| #[trigger] join.l.placeholders.at(name) is Some implies is_single(
        name,
    ) && assigns(ctx.query, name) by {
        reveal(made_right);
        lemma_all_assigned(
            lines.was,
            lines.mid,
            lines.is,
            ctx.query,
            lines.lines,
            lines.at,
            lines.used,
            lines.none,
            lines.had,
            lines.sides,
            lines.steps,
            lines.by,
            name,
        );
        let i = choose|i: int| #[trigger] defines(ctx.query, i, name);
        assert(defines(ctx.query, i, name));
    }
    assert forall|i: int|
        #![trigger join.l.inputs@[i]]
        0 <= i < join.l.inputs@.len() implies input_of(lines.l, var_of(lines, i)) == Some(i) by {
        let v = var_of(lines, i);
        assert forall|k: int| 0 <= k < lines.l.inputs@.len() implies (
        #[trigger] lines.l.inputs@[k]).var@ == var_of(lines, k) by {
            assert(input_grows(lines.l.inputs@[k], first.inputs@[k]));
            assert(input_grows(made.first.inputs@[k], last.inputs@[k]));
            assert(input_grows(made.last.inputs@[k], end.inputs@[k]));
        }
        assert forall|k: int| 0 <= k < i implies (#[trigger] lines.l.inputs@[k]).var@ != v by {
            assert(inputs[k].var@ != inputs[i].var@);
        }
        lemma_input_found(lines.l.inputs@, v, 0, i);
    }
}

/// The same of a rule of one event variable, of its one input.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_lowerings(
    of: Whole,
    made: Made,
    steps: Steps,
    parts: Seq<Part>,
    lines: Lines,
    join: Joining,
    ctx: Pages,
    w: World,
    v: Text,
)
    requires
        are_tied(of, made, ctx.query, steps, parts, lines, join),
        plain_query(ctx),
        rule_of_one(ctx.query, v),
        run_read(ctx, w),
        reads_text(join.l, ctx),
        source_of(ctx, v) is Events,
        lines.was.inputs@.len() == 1,
        join.l.inputs@.len() == 1,
        join.l.inputs@[0].var@ == v,
    ensures
        ({
            let wide = read_below(made, join);
            &&& widens(lines.l, wide)
            &&& widens(Lowering { rows: false, ..made.first }, wide)
            &&& wide.inputs == join.l.inputs
            &&& wide.placeholders == join.l.placeholders
            &&& !wide.rows
            &&& own_columns(wide, 0)
            &&& wide.inputs@[0].source is Events
            &&& is_laid(wide.inputs@[0], reading(ctx.query))
            &&& run_fits(wide, ctx, w)
            &&& input_of(lines.l, v) == Some(0int)
            &&& lines.l.inputs@.len() == 1
            &&& lines.l.inputs@[0].source is Events
            &&& !lines.l.search
        }),
        forall|name: Text| #[trigger]
            join.l.placeholders.at(name) is Some ==> assigns(ctx.query, name),
{
    assert(rule_of_events(ctx.query));
    super::ruled::lemma_tied_joins(of, made, ctx.query, steps, parts, lines, join);
    assert(lines.was.inputs@[0].var@ == v) by {
        reveal(are_named);
    }
    assert(variables(ctx.query).contains(v));
    lemma_all_lowerings(of, made, steps, parts, lines, join, ctx, w);
    assert(join.l.inputs@[0].var@ == v);
}

// ---- What the run gives
/// The rows of an input of events under the windows of `match` are read as the lines say, whichever
/// columns and tests are written as those of the lines are.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_windowed_reads(
    join: Joining,
    window: Window,
    lie: Lie,
    i: int,
    mid: formal::Json,
    base: formal::Json,
    f: Fed,
) -> (below: formal::Json)
    requires
        0 <= i < join.l.inputs@.len(),
        join.l.inputs@[i].source is Events,
        join.l.profile.says().language == "yaral"@,
        in_blocks(window),
        lie.hop == (window.kind is Hop),
        input_over(join.l, join.last, Some(window), i, mid, base),
        f.reads.input == join.l.inputs@[i],
        same_columns(super::joins::columns_of(join.last.bound@[i]@), f.reads.bound),
        same_tests(join.last.filters@[i]@, f.tests),
    ensures
        super::joins::is_source_of(join.l, i, base),
        reads_over(f.reads.input, below, base, f.reads.bound, f.tests),
        windows_on(lie, window.seconds as int, mid, below),
{
    let (l, last) = (join.l, join.last);
    let input = l.inputs@[i];
    let below = choose|below: formal::Json| #[trigger]
        reads_as_told(l, last, i, below, base) && super::joins::in_windows(
            l,
            i,
            window,
            mid,
            below,
        );
    let (c, t) = choose|c: Seq<(String, Term)>, t: Seq<Predicate>| #[trigger]
        reads_over(input, below, base, c, t) && same_columns(
            c,
            super::joins::columns_of(last.bound@[i]@),
        ) && same_tests(t, last.filters@[i]@);
    assert(same_columns(c, f.reads.bound)) by {
        assert forall|k: int| 0 <= k < c.len() implies (#[trigger] c[k]).0@ == f.reads.bound[k].0@
            && c[k].1.formal() == f.reads.bound[k].1.formal() by {
            assert(super::joins::columns_of(last.bound@[i]@)[k].0@ == f.reads.bound[k].0@);
        }
    }
    assert(same_tests(t, f.tests)) by {
        assert forall|k: int| 0 <= k < t.len() implies (#[trigger] t[k]).formal()
            == f.tests[k].formal() by {
            assert(last.filters@[i]@[k].formal() == f.tests[k].formal());
        }
    }
    lemma_reads_alike(input, below, base, c, t, f.reads.bound, f.tests);
    reveal_strlit("yaral");
    reveal_strlit("hop_step");
    reveal_strlit("hop_origin");
    reveal_strlit("tumbling_origin");
    reveal_strlit("yaral:hop_step:");
    reveal_strlit("yaral:hop_origin");
    reveal_strlit("yaral:tumbling_origin");
    assert(super::joins::open_step(l, window.seconds as int) =~= step_name(window.seconds as int));
    assert(super::joins::open_name(l, "hop_origin"@) =~= "yaral:hop_origin"@);
    assert(super::joins::open_name(l, "tumbling_origin"@) =~= "yaral:tumbling_origin"@);
    assert(windows_on(lie, window.seconds as int, mid, below));
    below
}

/// The plan of the one input is that of its rows with the windows of `match` on them, whichever
/// columns and tests are written as those of the lines are.
#[verifier::spinoff_prover]
proof fn lemma_lone_plan(join: Joining, window: Window, lie: Lie, f: Fed) -> (base: formal::Json)
    requires
        linked_as(join.l, join.last, Some(window), join.chain, join.links),
        join.l.inputs@.len() == 1,
        join.chain.len() == 1,
        join.chain[0].0 == 0,
        join.l.inputs@[0].source is Events,
        join.l.profile.says().language == "yaral"@,
        in_blocks(window),
        lie.hop == (window.kind is Hop),
        f.reads.input == join.l.inputs@[0],
        same_columns(super::joins::columns_of(join.last.bound@[0]@), f.reads.bound),
        same_tests(join.last.filters@[0]@, f.tests),
    ensures
        super::joins::is_source_of(join.l, 0, base),
        feeds_lone(Fed { base, ..f }, lie, window.seconds as int, join.links[0].plan),
{
    let (l, last, plan) = (join.l, join.last, join.links[0].plan);
    let base = choose|base: formal::Json| #[trigger]
        input_over(l, last, Some(window), 0, plan, base);
    let made = Fed { base, ..f };
    let below = lemma_windowed_reads(join, window, lie, 0, plan, base, made);
    assert(reads_over(made.reads.input, below, made.base, made.reads.bound, made.tests));
    base
}

/// Each choice of an event and a copy that an input has a row of has one value of each field that
/// gives a placeholder one.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_values_there(ctx: Pages, lines: Lines, v: Text, i: int, f: Fed)
    requires
        made_right(lines, ctx.query),
        plain_lines(ctx.query),
        0 <= i < lines.was.inputs@.len(),
        var_of(lines, i) == v,
        fed_of(lines, ctx, i, f),
        events_read(ctx, v),
        values_typed(ctx),
        source_of(ctx, v) is Events,
        source_told(ctx, any_row(), v, f.reads),
        input_right(ctx, v, f.reads),
    ensures
        has_values(f),
        events_plain(lines, ctx, i, f.reads),
        forall|t: Tuple, b: Bound| #[trigger]
            bare_row(f.reads, t, b) ==> is_choice(ctx, only(v, b)),
{
    hide(made_right);
    hide(plain_lines);
    hide(values_typed);
    hide(source_told);
    hide(input_right);
    hide(is_choice);
    hide(lines_valued);
    hide(event_read);
    hide(defined);
    hide(bare_row);
    let (r, cols) = (f.reads, cols_of(lines, i));
    assert forall|t: Tuple, b: Bound| #[trigger] bare_row(r, t, b) implies is_choice(
        ctx,
        only(v, b),
    ) by {
        let low = Tuple {
            row: opentide_semantics::value::over(t.row, pairs_with(r.bound, (r.values)(b))),
            ..t
        };
        assert(row_is(r, low, b));
        lemma_row_choice(ctx, any_row(), v, r, low, b);
    }
    assert forall|b: Bound, k: int| 0 <= k < cols.len() && is_choice(ctx, only(v, b)) implies !(one(
        #[trigger] own_value(ctx, v, b, cols[k]),
    ) is Missing) && one(own_value(ctx, v, b, cols[k])) == own_value(ctx, v, b, cols[k]) by {
        lemma_col_named(lines, ctx, i, f, k);
        lemma_col_line(lines, ctx, i, k);
        let (x, path) = defined(line_at(ctx.query, cols[k]))->Some_0;
        assert(defines(ctx.query, cols[k], x));
        assert(own_value(ctx, v, b, cols[k]) == given_by(ctx, only(v, b), cols[k]));
        assert(own_given(ctx, v, b));
        assert(!(one(given_by(ctx, only(v, b), cols[k])) is Missing));
        assert(only(v, b).contains_key(path.of@));
        assert(!(given_by(ctx, only(v, b), cols[k]) is List)) by {
            reveal(values_typed);
        }
    }
    assert forall|low: Tuple, b: Bound, k: int|
        #![trigger row_is(r, low, b), (r.values)(b)[k]]
        row_is(r, low, b) && 0 <= k < r.bound.len() implies !(one((r.values)(b)[k]) is Missing) by {
        let bare = choose|bare: Tuple| #[trigger] bare_row(r, bare, b);
        assert(is_choice(ctx, only(v, b)));
        assert(r.bound.len() == cols.len()) by {
            if cols.len() > 0 {
                lemma_col_named(lines, ctx, i, f, 0);
            } else {
                reveal(made_right);
                lemma_same_sizes(lines);
            }
        }
        assert((r.values)(b)[k] == own_value(ctx, v, b, cols[k]));
    }
    assert forall|k: int| 0 <= k < r.events.len() implies event_plain(
        (#[trigger] r.events[k]).row,
    ) by {
        reveal(source_told);
        assert(source_of(ctx, v) == r.came);
        assert(rows_of(ctx, v)[k].record == r.events[k].row);
        reveal(event_read);
        assert(event_read(ctx.data.events[k].record));
    }
    assert(v == var_of(lines, i));
}

/// What is asked of the query, of the run and of the lowering for the one input.
pub(super) open spec fn lone_asked(
    ctx: Pages,
    asked: Matched,
    w: World,
    v: Text,
    lie: Lie,
    l: Lowering,
    window: Window,
) -> bool {
    &&& plain_query(ctx)
    &&& ordinary_lines(ctx.query)
    &&& joins_some(ctx.query)
    &&& lists_plain(ctx.query)
    &&& super::started::names_plain(ctx.query)
    &&& super::started::starts_plainly(ctx.query)
    &&& values_plain(ctx)
    &&& values_typed(ctx)
    &&& may_lack(ctx.query) == Set::<Text>::empty()
    &&& groups_read(ctx.query).len() == 0
    &&& window_of(ctx.query) == Some(asked)
    &&& rule_of_one(ctx.query, v)
    &&& source_of(ctx, v) is Events
    &&& run_read(ctx, w)
    &&& events_read(ctx, v)
    &&& starts_fit(ctx, lie)
    &&& lies(ctx.base.env, asked, lie)
    &&& reads_text(l, ctx)
    &&& in_blocks(window)
    &&& asked.seconds == Some(window.seconds)
    &&& lie.hop == (window.kind is Hop)
    &&& nanos(window.seconds as int) <= i64::MAX
}

/// A field that a line of `events` reads is of a variable of the query.
#[verifier::spinoff_prover]
proof fn lemma_line_variable(query: Query, i: int, k: int)
    requires
        is_line(query, i),
        0 <= k < uses(line_at(query, i), false).len(),
    ensures
        variables(query).contains(uses(line_at(query, i), false)[k].var),
{
    let (part, read) = (line_at(query, i), uses(line_at(query, i), false));
    let u = read[k];
    let events = parts_of(query.events@);
    super::allowed::lemma_line_listed(query.events@, i);
    let n = choose|n: int| 0 <= n < events.len() && events[n] == part;
    let parts = reading_parts(query) + parts_of(query.condition@);
    assert(parts[n] == part);
    let each = parts.map_values(|p: Part| uses(p, false));
    assert(each[n] == read);
    assert(each[n].contains(u));
    super::ordinary::lemma_in_flat(each, u);
    let every = all_uses(parts);
    let j = choose|j: int| 0 <= j < every.len() && every[j] == u;
    let all = every.map_values(|u: Use| u.var) + crossed(query.events@);
    assert(all[j] == u.var);
    super::spans::lemma_once_has(all, u.var);
}

/// A line that assigns a placeholder reads the field that it is assigned from.
proof fn lemma_assigning_reads(part: Part)
    requires
        defined(part) is Some,
    ensures
        0 < uses(part, false).len(),
        uses(part, false)[0].var == defined(part)->Some_0.1.of@,
{
    reveal_with_fuel(uses, 2);
}

/// Events that give every variable of the query one of them, each with what the lines about it
/// read, are given what the lines read.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_all_read(ctx: Pages, q: Picks)
    requires
        is_choice(ctx, q),
        forall|v: Text| #[trigger]
            variables(ctx.query).contains(v) ==> q.contains_key(v) && events_read(ctx, v),
    ensures
        all_given(ctx, q),
{
    assert forall|i: int| #[trigger] is_line(ctx.query, i) implies present(
        q,
        uses(line_at(ctx.query, i), false),
    ) by {
        let read = uses(line_at(ctx.query, i), false);
        assert forall|k: int| 0 <= k < read.len() implies q.contains_key(
            (#[trigger] read[k]).var,
        ) by {
            lemma_line_variable(ctx.query, i, k);
        }
    }
    assert forall|i: int, x: Text| #[trigger] defines(ctx.query, i, x) implies !(one(
        given_by(ctx, q, i),
    ) is Missing) by {
        let v = defined(line_at(ctx.query, i))->Some_0.1.of@;
        lemma_assigning_reads(line_at(ctx.query, i));
        lemma_line_variable(ctx.query, i, 0);
        assert(q.contains_key(v) && events_read(ctx, v));
        let b = q[v];
        assert(is_choice(ctx, only(v, b))) by {
            assert forall|u: Text| #[trigger] only(v, b).dom().contains(u) implies options_of(
                ctx,
                any_row(),
            )(u).contains(only(v, b)[u]) by {
                assert(u == v);
                assert(q.dom().contains(v));
            }
        }
        assert(own_given(ctx, v, b));
        super::handing::lemma_given_own(ctx, q, v, i);
    }
}

/// The events of a window that gives each variable one of them are given what the lines read.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_windows_given(ctx: Pages, asked: Matched, vars: Seq<Text>)
    requires
        forall|v: Text| #[trigger]
            variables(ctx.query).contains(v) ==> vars.contains(v) && events_read(ctx, v),
    ensures
        forall|sp: Span, q: Picks|
            #![trigger spans_of(ctx, asked).contains(sp), all_given(ctx, q)]
            spans_of(ctx, asked).contains(sp) && all_picks(
                vars,
                options_of(ctx, keeps(ctx, Some(sp))),
            ).contains(q) ==> all_given(ctx, q),
{
    hide(all_given);
    hide(is_choice);
    hide(events_read);
    assert forall|sp: Span, q: Picks|
        #![trigger spans_of(ctx, asked).contains(sp), all_given(ctx, q)]
        spans_of(ctx, asked).contains(sp) && all_picks(
            vars,
            options_of(ctx, keeps(ctx, Some(sp))),
        ).contains(q) implies all_given(ctx, q) by {
        let keep = keeps(ctx, Some(sp));
        let every = all_picks(vars, options_of(ctx, keep));
        let k = choose|k: int| 0 <= k < every.len() && every[k] == q;
        lemma_picks_named(vars, options_of(ctx, keep), k);
        lemma_picked_choice(ctx, vars, keep, k);
        assert forall|v: Text| #[trigger] variables(ctx.query).contains(v) implies q.contains_key(v)
            && events_read(ctx, v) by {
            assert(vars.to_set().contains(v));
            assert(q.dom().contains(v));
        }
        lemma_all_read(ctx, q);
    }
}

/// What the lowering and the run give for an input.
pub(super) open spec fn lone_reads(
    join: Joining,
    ctx: Pages,
    w: World,
    at: Scope,
    i: int,
    base: formal::Json,
) -> Fed {
    Fed {
        reads: Reads {
            q: ctx.base,
            input: join.l.inputs@[i],
            came: super::meaning::asked::From::Events,
            world: w,
            at,
            events: stored_rows(w, "events"@),
            bound: Seq::empty(),
            values: |b: Bound| Seq::empty(),
        },
        tests: Seq::empty(),
        hold: |g: int, b: Bound| true,
        mark: None,
        names: Seq::empty(),
        base,
    }
}

/// The columns and the filters that the lowering wrote for the one input are those of its plan.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_written(lines: Lines, join: Joining, ctx: Pages, i: int, like: Fed)
    requires
        made_right(lines, ctx.query),
        lines.last == join.last,
        0 <= i < lines.was.inputs@.len(),
    ensures
        ({
            let f = fed_with(lines, join.l, ctx, i, like);
            &&& same_columns(super::joins::columns_of(join.last.bound@[i]@), f.reads.bound)
            &&& same_tests(join.last.filters@[i]@, f.tests)
        }),
{
    assert(lines.last.bound == lines.now.bound);
}

/// The names that a join would take of the input are its placeholders' columns.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_names_right(ctx: Pages, lines: Lines, v: Text, i: int, f: Fed)
    requires
        made_right(lines, ctx.query),
        plain_lines(ctx.query),
        0 <= i < lines.was.inputs@.len(),
        var_of(lines, i) == v,
        fed_of(lines, ctx, i, f),
        super::started::names_plain(ctx.query),
        variables(ctx.query).contains(v),
        lists_plain(ctx.query),
        ctx.query.matched@.len() <= 1,
        f.reads.input.shown@ == super::started::shown_as(v),
        f.mark is None,
        f.names.len() == f.reads.bound.len(),
        forall|k: int| 0 <= k < f.names.len() ==> (#[trigger] f.names[k])@ == f.reads.bound[k].0@,
    ensures
        names_right(f),
{
    hide(made_right);
    hide(plain_lines);
    hide(defined);
    lemma_names_variables(ctx.query, v);
    assert(names_input(ctx.query, v));
    assert(f.reads.bound.len() == cols_of(lines, i).len()) by {
        reveal(made_right);
        lemma_same_sizes(lines);
    }
    assert forall|n: int| 0 <= n < f.names.len() implies "$ph."@.is_prefix_of(
        (#[trigger] f.names[n])@,
    ) by {
        lemma_col_named(lines, ctx, i, f, n);
        assert(f.names[n]@.subrange(0, "$ph."@.len() as int) =~= "$ph."@);
    }
}

/// Each row of the input has the time of its event, in a block whose start is a time.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_clocked(
    ctx: Pages,
    lines: Lines,
    w: World,
    v: Text,
    i: int,
    f: Fed,
    lie: Lie,
)
    requires
        made_right(lines, ctx.query),
        plain_lines(ctx.query),
        0 <= i < lines.was.inputs@.len(),
        fed_of(lines, ctx, i, f),
        run_read(ctx, w),
        source_of(ctx, v) is Events,
        reads_plainly(ctx.query),
        is_laid(f.reads.input, reading(ctx.query)),
        f.reads.input.source is Events,
        f.reads.events == stored_rows(w, "events"@),
        starts_fit(ctx, lie),
    ensures
        clocked(ctx, v, f, Some(lie)),
{
    hide(made_right);
    hide(plain_lines);
    hide(is_laid);
    hide(reading);
    hide(stored_rows);
    hide(layout_of);
    hide(super::node_rows::row_of_copy);
    hide(super::read_rows::made_for);
    lemma_run_rows(ctx, w);
    let r = f.reads;
    lemma_layout_told(r.input, reading(ctx.query));
    assert forall|low: Tuple, b: Bound| #[trigger]
        row_is(r, low, b) && b.row < rows_of(ctx, v).len() implies (rows_of(
        ctx,
        v,
    )[b.row as int].time matches Some(t) && timed(low.row, "$time"@, t) && fits(
        block_start(t, lie.size, lie.origin),
    )) by {
        let bare = choose|bare: Tuple| #[trigger]
            bare_row(r, bare, b) && low == (Tuple {
                row: opentide_semantics::value::over(bare.row, pairs_with(r.bound, (r.values)(b))),
                ..bare
            });
        let set = pairs_with(r.bound, (r.values)(b));
        lemma_own_kept(
            r.q,
            layout_of(r.input),
            super::fits::own_root(r.input.source),
            r.came,
            r.events[b.row as int],
            b.copy,
            bare,
            "$time"@,
        );
        lemma_bound_set(lines, ctx, i, f, b);
        lemma_held_over(bare.row, set);
        lemma_held_reads(low.row, bare.row, "$time"@);
        assert(ctx.data.events[b.row as int].time is Some);
    }
}

/// Rows that fit a lowering with more read into it fit the one it came from.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_rows_narrow(lines: Lines, wide: Lowering, ctx: Pages, i: int, r: Reads)
    requires
        widens(lines.l, wide),
        rows_fit(Lines { l: wide, ..lines }, ctx, i, r),
    ensures
        rows_fit(lines, ctx, i, r),
{
    hide(super::fits::fits);
    hide(super::ordinary::own_ask);
    hide(widens);
    hide(bare_row);
    hide(super::ordinary::row_at);
    let of = Lines { l: wide, ..lines };
    let v = var_of(lines, i);
    assert(var_of(of, i) == v);
    assert(cols_of(of, i) == cols_of(lines, i));
    assert forall|t: Tuple, b: Bound, n: int| #[trigger]
        bare_row(r, t, b) && 0 <= n <= r.bound.len() implies super::fits::fits(
        lines.l,
        Ctx::Below(i as usize),
        super::ordinary::own_ask(ctx, v, b, cols_of(lines, i), n),
        r.world,
        #[trigger] super::ordinary::row_at(r, t, b, n),
    ) by {
        super::fits::lemma_fits_fewer(
            lines.l,
            wide,
            Ctx::Below(i as usize),
            super::ordinary::own_ask(ctx, v, b, cols_of(lines, i), n),
            r.world,
            super::ordinary::row_at(r, t, b, n),
        );
    }
}

/// What the lowering and the run say of an input of a rule of events: what is read of it
/// (`f`), from what the lines made (`lines`), with what the input holds once all is read (`l`), and
/// with that in the lowering of the lines (`wide`).
pub(super) open spec fn one_asked(
    lines: Lines,
    l: Lowering,
    wide: Lowering,
    ctx: Pages,
    w: World,
    v: Text,
    lie: Lie,
    i: int,
    f: Fed,
) -> bool {
    &&& made_right(lines, ctx.query)
    &&& finds_inputs(lines.was, ctx.query)
    &&& 0 <= i < lines.was.inputs@.len()
    &&& i <= usize::MAX
    &&& var_of(lines, i) == v
    &&& plain_lines(ctx.query)
    &&& ordinary_lines(ctx.query)
    &&& lists_plain(ctx.query)
    &&& super::started::names_plain(ctx.query)
    &&& ctx.query.matched@.len() <= 1
    &&& ctx.query.setup@.len() == 0
    &&& values_typed(ctx)
    &&& rule_of_events(ctx.query)
    &&& variables(ctx.query).contains(v)
    &&& source_of(ctx, v) is Events
    &&& run_read(ctx, w)
    &&& events_read(ctx, v)
    &&& starts_fit(ctx, lie)
    &&& widens(lines.l, wide)
    &&& l.inputs@.len() == lines.was.inputs@.len()
    &&& l.inputs@[i].var@ == v
    &&& l.inputs@[i].shown@ == super::started::shown_as(v)
    &&& wide.inputs == l.inputs
    &&& l.inputs@[i].source is Events
    &&& is_laid(l.inputs@[i], reading(ctx.query))
    &&& run_fits(wide, ctx, w)
    &&& input_of(lines.l, v) == Some(i)
    &&& lines.l.inputs@.len() == lines.was.inputs@.len()
    &&& lines.l.inputs@[i].source is Events
    &&& !lines.l.search
    &&& fed_of(lines, ctx, i, f)
    &&& f.reads.input == l.inputs@[i]
    &&& f.reads.q == ctx.base
    &&& f.reads.came is Events
    &&& f.reads.world == w
    &&& f.reads.events == stored_rows(w, "events"@)
    &&& super::joins::is_source_of(l, i, f.base)
    &&& f.mark is None
    &&& f.names.len() == f.reads.bound.len()
    &&& forall|k: int| 0 <= k < f.names.len() ==> (#[trigger] f.names[k])@ == f.reads.bound[k].0@
}

/// What the run gives the one input is what the meaning reads of the variable's events.
#[verifier::spinoff_prover]
proof fn lemma_fed_told(
    lines: Lines,
    l: Lowering,
    wide: Lowering,
    ctx: Pages,
    w: World,
    v: Text,
    lie: Lie,
    i: int,
    f: Fed,
)
    requires
        one_asked(lines, l, wide, ctx, w, v, lie, i, f),
    ensures
        source_told(ctx, any_row(), v, f.reads),
        input_right(ctx, v, f.reads),
        has_values(f),
        events_plain(lines, ctx, i, f.reads),
        forall|t: Tuple, b: Bound| #[trigger]
            bare_row(f.reads, t, b) ==> is_choice(ctx, only(v, b)),
{
    let r = f.reads;
    assert(reads_plainly(ctx.query) && literal_lines(ctx.query) && assigned_once(ctx.query));
    assert(zeros_single(r.q)) by {
        reveal(run_read);
    }
    assert(r.q.env == r.world.env) by {
        reveal(run_read);
    }
    lemma_run_told(ctx, w, v, r);
    lemma_input_right(l, ctx, i, r);
    lemma_values_there(ctx, lines, v, i, f);
}

/// The same, with what it takes said of the one input alone.
#[verifier::spinoff_prover]
proof fn lemma_wide_fits(lines: Lines, wide: Lowering, ctx: Pages, v: Text, i: int, f: Fed)
    requires
        made_right(lines, ctx.query),
        0 <= i < lines.was.inputs@.len(),
        i < wide.inputs@.len(),
        i <= usize::MAX,
        var_of(lines, i) == v,
        plain_lines(ctx.query),
        reads_plainly(ctx.query),
        wide.inputs@[i].var@ == v,
        wide.inputs@[i].source is Events,
        is_laid(wide.inputs@[i], reading(ctx.query)),
        run_fits(wide, ctx, f.reads.world),
        fed_of(lines, ctx, i, f),
        f.reads.input == wide.inputs@[i],
        f.reads.q == ctx.base,
        source_told(ctx, any_row(), v, f.reads),
        events_plain(lines, ctx, i, f.reads),
    ensures
        rows_fit(Lines { l: wide, ..lines }, ctx, i, f.reads),
{
    assert forall|k: int| 0 <= k < reading(ctx.query).len() implies part_plain(
        #[trigger] reading(ctx.query)[k],
    ) by {
        reveal(reads_plainly);
    }
    lemma_rows_fit(wide, lines, ctx, i, f, reading(ctx.query));
}

/// Each row of the one input fits what is asked of its event.
#[verifier::spinoff_prover]
proof fn lemma_fed_fits(
    lines: Lines,
    l: Lowering,
    wide: Lowering,
    ctx: Pages,
    w: World,
    v: Text,
    lie: Lie,
    i: int,
    f: Fed,
)
    requires
        one_asked(lines, l, wide, ctx, w, v, lie, i, f),
        source_told(ctx, any_row(), v, f.reads),
        events_plain(lines, ctx, i, f.reads),
    ensures
        rows_fit(lines, ctx, i, f.reads),
        rows_fit(Lines { l: wide, ..lines }, ctx, i, f.reads),
{
    let r = f.reads;
    assert(reads_plainly(ctx.query) && literal_lines(ctx.query) && assigned_once(ctx.query));
    lemma_wide_fits(lines, wide, ctx, v, i, f);
    lemma_rows_narrow(lines, wide, ctx, i, r);
}

/// The same, with what it takes said of the one input alone.
#[verifier::spinoff_prover]
proof fn lemma_one_ready(lines: Lines, ctx: Pages, v: Text, i: int, r: Reads)
    requires
        made_right(lines, ctx.query),
        plain_lines(ctx.query),
        ordinary_lines(ctx.query),
        finds_inputs(lines.was, ctx.query),
        rule_of_events(ctx.query),
        0 <= i < lines.was.inputs@.len(),
        i < lines.l.inputs@.len(),
        i <= usize::MAX,
        !lines.l.search,
        lines.l.inputs@[i].source is Events,
        var_of(lines, i) == v,
        input_of(lines.l, v) == Some(i),
        source_of(ctx, v) is Events,
        events_read(ctx, v),
        forall|t: Tuple, b: Bound| #[trigger] bare_row(r, t, b) ==> is_choice(ctx, only(v, b)),
    ensures
        lines_ready(lines, ctx, i, r),
{
    assert(assigned_once(ctx.query) && literal_lines(ctx.query) && reads_plainly(ctx.query));
    lemma_laid_ready(lines, ctx, i, r);
}

/// Each line can be read on the rows of the one input.
#[verifier::spinoff_prover]
proof fn lemma_fed_ready(
    lines: Lines,
    l: Lowering,
    wide: Lowering,
    ctx: Pages,
    w: World,
    v: Text,
    lie: Lie,
    i: int,
    f: Fed,
)
    requires
        one_asked(lines, l, wide, ctx, w, v, lie, i, f),
        forall|t: Tuple, b: Bound| #[trigger]
            bare_row(f.reads, t, b) ==> is_choice(ctx, only(v, b)),
    ensures
        lines_ready(lines, ctx, i, f.reads),
{
    let r = f.reads;
    assert(reads_plainly(ctx.query) && literal_lines(ctx.query) && assigned_once(ctx.query));
    lemma_one_ready(lines, ctx, v, i, r);
}

/// Its names are its placeholders' columns, and each row has the time of its event.
#[verifier::spinoff_prover]
proof fn lemma_fed_named(
    lines: Lines,
    l: Lowering,
    wide: Lowering,
    ctx: Pages,
    w: World,
    v: Text,
    lie: Lie,
    i: int,
    f: Fed,
)
    requires
        one_asked(lines, l, wide, ctx, w, v, lie, i, f),
    ensures
        names_right(f),
        clocked(ctx, v, f, Some(lie)),
{
    assert(names_right(f)) by {
        lemma_names_right(ctx, lines, v, i, f);
    }
    assert(clocked(ctx, v, f, Some(lie))) by {
        assert(reads_plainly(ctx.query));
        lemma_clocked(ctx, lines, w, v, i, f, lie);
    }
}

/// Its source is that of the world's own table.
#[verifier::spinoff_prover]
proof fn lemma_fed_stored(
    lines: Lines,
    l: Lowering,
    wide: Lowering,
    ctx: Pages,
    w: World,
    v: Text,
    lie: Lie,
    i: int,
    f: Fed,
)
    requires
        one_asked(lines, l, wide, ctx, w, v, lie, i, f),
    ensures
        source_told(ctx, any_row(), v, f.reads) ==> source_stored(l, i, ctx, any_row(), v, f),
{
}

/// An input has what the joins ask of each input, of its own rows.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_fed_one(
    lines: Lines,
    l: Lowering,
    wide: Lowering,
    ctx: Pages,
    w: World,
    v: Text,
    lie: Lie,
    i: int,
    f: Fed,
)
    requires
        one_asked(lines, l, wide, ctx, w, v, lie, i, f),
    ensures
        source_stored(l, i, ctx, any_row(), v, f),
        input_right(ctx, v, f.reads),
        names_right(f),
        rows_fit(lines, ctx, i, f.reads),
        rows_fit(Lines { l: wide, ..lines }, ctx, i, f.reads),
        lines_ready(lines, ctx, i, f.reads),
        has_values(f),
        events_plain(lines, ctx, i, f.reads),
        clocked(ctx, v, f, Some(lie)),
{
    lemma_fed_told(lines, l, wide, ctx, w, v, lie, i, f);
    lemma_fed_stored(lines, l, wide, ctx, w, v, lie, i, f);
    lemma_fed_fits(lines, l, wide, ctx, w, v, lie, i, f);
    lemma_fed_ready(lines, l, wide, ctx, w, v, lie, i, f);
    lemma_fed_named(lines, l, wide, ctx, w, v, lie, i, f);
}

/// The one input of the lowering, with what its lines wrote for it and with its plan.
spec fn lone_with(
    lines: Lines,
    join: Joining,
    ctx: Pages,
    w: World,
    at: Scope,
    base: formal::Json,
) -> Fed {
    fed_with(lines, join.l, ctx, 0, lone_reads(join, ctx, w, at, 0, base))
}

/// What the lowering is made of says what it has of the one input.
#[verifier::spinoff_prover]
proof fn lemma_lone_base(
    of: Whole,
    made: Made,
    steps: Steps,
    parts: Seq<Part>,
    lines: Lines,
    join: Joining,
    ctx: Pages,
    asked: Matched,
    w: World,
    at: Scope,
    v: Text,
    lie: Lie,
) -> (base: formal::Json)
    requires
        are_tied(of, made, ctx.query, steps, parts, lines, join),
        made.window is Some,
        lone_asked(ctx, asked, w, v, lie, join.l, made.window->0),
    ensures
        join.links.len() == 1,
        join.chain.len() == 1,
        join.chain[0].0 == 0,
        vars_of(join.links) =~= seq![v],
        lines.was.inputs@.len() == 1,
        lines.was.inputs@[0].var@ == v,
        join.l.inputs@.len() == 1,
        join.l.inputs@[0].var@ == v,
        made_right(lines, ctx.query),
        finds_inputs(lines.was, ctx.query),
        are_named(lines, join, ctx.query),
        ctx.query.matched@.len() <= 1,
        ctx.query.setup@.len() == 0,
        plain_lines(ctx.query),
        super::joins::is_source_of(join.l, 0, base),
        feeds_lone(
            lone_with(lines, join, ctx, w, at, base),
            lie,
            made.window->0.seconds as int,
            join.links[0].plan,
        ),
        join.l.inputs@[0].source is Events,
{
    let window = made.window->0;
    super::ruled::lemma_tied_joins(of, made, ctx.query, steps, parts, lines, join);
    lemma_one_input(ctx.query, lines, join, v);
    lemma_lowerings(of, made, steps, parts, lines, join, ctx, w, v);
    let like = lone_reads(join, ctx, w, at, 0, arbitrary());
    let bare = fed_with(lines, join.l, ctx, 0, like);
    lemma_written(lines, join, ctx, 0, like);
    let base = lemma_lone_plan(join, window, lie, bare);
    assert(lone_with(lines, join, ctx, w, at, base) =~= (Fed { base, ..bare }));
    base
}

/// So the one input has what is asked of it.
#[verifier::spinoff_prover]
proof fn lemma_lone_one(
    of: Whole,
    made: Made,
    steps: Steps,
    parts: Seq<Part>,
    lines: Lines,
    join: Joining,
    ctx: Pages,
    asked: Matched,
    w: World,
    at: Scope,
    v: Text,
    lie: Lie,
    base: formal::Json,
)
    requires
        are_tied(of, made, ctx.query, steps, parts, lines, join),
        made.window is Some,
        lone_asked(ctx, asked, w, v, lie, join.l, made.window->0),
        lines.was.inputs@.len() == 1,
        lines.was.inputs@[0].var@ == v,
        join.l.inputs@.len() == 1,
        join.l.inputs@[0].var@ == v,
        made_right(lines, ctx.query),
        finds_inputs(lines.was, ctx.query),
        are_named(lines, join, ctx.query),
        ctx.query.matched@.len() <= 1,
        ctx.query.setup@.len() == 0,
        plain_lines(ctx.query),
        super::joins::is_source_of(join.l, 0, base),
    ensures
        one_asked(
            lines,
            join.l,
            read_below(made, join),
            ctx,
            w,
            v,
            lie,
            0,
            lone_with(lines, join, ctx, w, at, base),
        ),
{
    lemma_lowerings(of, made, steps, parts, lines, join, ctx, w, v);
    super::tied::lemma_fed_with(lines, join.l, ctx, 0, lone_reads(join, ctx, w, at, 0, base));
    assert(join.l.inputs@[0].shown@ == super::started::shown_as(v)) by {
        reveal(are_named);
    }
    assert(var_of(lines, 0) == v);
    assert(variables(ctx.query).contains(v));
}

/// The one input of a rule of one event is given by the run what the pages read of its events.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_lone_fed(
    of: Whole,
    made: Made,
    steps: Steps,
    parts: Seq<Part>,
    lines: Lines,
    join: Joining,
    ctx: Pages,
    asked: Matched,
    w: World,
    at: Scope,
    v: Text,
    lie: Lie,
) -> (f: Given)
    requires
        are_tied(of, made, ctx.query, steps, parts, lines, join),
        made.window is Some,
        lone_asked(ctx, asked, w, v, lie, join.l, made.window->0),
    ensures
        join.links.len() == 1,
        super::ruled::is_fed_lone(f, ctx, w, asked, made.window->0, lines, join),
        f.s == at,
        f.lie == lie,
        rows_fit(
            Lines { l: read_below(made, join), ..lines },
            ctx,
            0,
            feds_made(lines, ctx, join, f.given)[0].reads,
        ),
        events_plain(lines, ctx, 0, feds_made(lines, ctx, join, f.given)[0].reads),
{
    let base = lemma_lone_base(of, made, steps, parts, lines, join, ctx, asked, w, at, v, lie);
    lemma_lone_one(of, made, steps, parts, lines, join, ctx, asked, w, at, v, lie, base);
    let one = lone_reads(join, ctx, w, at, 0, base);
    let f = Given { s: at, x: arbitrary(), lie, given: seq![one], panes: seq![Some(lie)], k: 0 };
    let feds = feds_made(lines, ctx, join, f.given);
    let (fed, vars) = (lone_with(lines, join, ctx, w, at, base), vars_of(join.links));
    assert(feds.len() == 1 && feds[0] == fed);
    lemma_fed_one(lines, join.l, read_below(made, join), ctx, w, v, lie, 0, fed);
    assert forall|u: Text| #[trigger] variables(ctx.query).contains(u) implies vars.contains(u)
        && events_read(ctx, u) by {
        assert(u == v);
        assert(vars[0] == u);
    }
    lemma_windows_given(ctx, asked, vars);
    assert(super::ruled::inputs_stored(lines, join.l, ctx, any_row(), join.chain, vars, feds));
    f
}

/// Each row above the window of the one input reads what `match` lists, and fits what is asked of
/// its event.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_lone_fits(
    f: Given,
    of: Whole,
    made: Made,
    steps: Steps,
    parts: Seq<Part>,
    lines: Lines,
    join: Joining,
    ctx: Pages,
    asked: Matched,
    w: World,
    at: Scope,
    v: Text,
)
    requires
        are_tied(of, made, ctx.query, steps, parts, lines, join),
        made.window is Some,
        lone_asked(ctx, asked, w, v, f.lie, join.l, made.window->0),
        join.links.len() == 1,
        super::ruled::is_fed_lone(f, ctx, w, asked, made.window->0, lines, join),
        rows_fit(
            Lines { l: read_below(made, join), ..lines },
            ctx,
            0,
            feds_made(lines, ctx, join, f.given)[0].reads,
        ),
        events_plain(lines, ctx, 0, feds_made(lines, ctx, join, f.given)[0].reads),
    ensures
        super::ruled::one_fits(f, ctx, w, at, made, lines, join),
        forall|row: Record, span: Option<Span>, mem: Member|
            #![trigger is_of(ctx, super::ruled::own_of(f, ctx, lines, join), row, span, mem)]
            is_of(ctx, super::ruled::own_of(f, ctx, lines, join), row, span, mem) ==> span is Some
                && all_given(ctx, mem.picks) && mem == member_of(ctx, mem.picks),
{
    let feds = feds_made(lines, ctx, join, f.given);
    let (vars, own) = (vars_of(join.links), super::ruled::own_of(f, ctx, lines, join));
    let (wide, first) = (read_below(made, join), Lowering { rows: false, ..made.first });
    super::ruled::lemma_tied_joins(of, made, ctx.query, steps, parts, lines, join);
    lemma_one_input(ctx.query, lines, join, v);
    lemma_lowerings(of, made, steps, parts, lines, join, ctx, w, v);
    super::ruled::lemma_all_placed(ctx, lines, join, f.given);
    super::tied::lemma_feds_made(ctx, lines, join, f.given);
    assert(vars.to_set() =~= variables(ctx.query).to_set()) by {
        lemma_vars_one(ctx.query, vars, v);
    }
    assert forall|here: Scope, span: Option<Span>, mem: Member| #[trigger]
        is_of(ctx, own, here.row, span, mem) implies super::fits::fits(
        wide,
        Ctx::Above,
        asked_of(ctx, mem),
        w,
        here,
    ) && span is Some && all_given(ctx, mem.picks) && mem == member_of(ctx, mem.picks) by {
        super::lone_above::lemma_lone_above(
            lines,
            ctx,
            asked,
            join.l,
            join.chain,
            vars,
            feds,
            f.lie,
            w,
            wide,
            here,
            span,
            mem,
        );
    }
    assert forall|row: Record, span: Option<Span>, mem: Member| #[trigger]
        is_of(ctx, own, row, span, mem) implies span is Some && all_given(ctx, mem.picks) && mem
        == member_of(ctx, mem.picks) by {
        let here = Scope { row, ..at };
        assert(is_of(ctx, own, here.row, span, mem));
    }
    assert forall|here: Scope, span: Option<Span>, mem: Member|
        within(here, at) && #[trigger] is_of(
            ctx,
            own,
            here.row,
            span,
            mem,
        ) implies super::row_keys::reads_match(first, ctx, w, here, span, mem) by {
        super::fits::lemma_fits_fewer(first, wide, Ctx::Above, asked_of(ctx, mem), w, here);
        lemma_lists_ready(of, made, steps, parts, lines, join, ctx, mem);
    }
}

/// The variables of a rule of one event are that one.
pub(super) proof fn lemma_vars_one(query: Query, vars: Seq<Text>, v: Text)
    requires
        rule_of_one(query, v),
        vars =~= seq![v],
        variables(query).len() > 0,
    ensures
        vars.to_set() =~= variables(query).to_set(),
{
    assert(vars[0] == v);
    assert forall|u: Text| #[trigger]
        vars.to_set().contains(u) == variables(query).to_set().contains(u) by {
        if vars.contains(u) {
            assert(variables(query).contains(variables(query)[0]));
        }
    }
}

/// What `match` lists is read above the window.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_lists_ready(
    of: Whole,
    made: Made,
    steps: Steps,
    parts: Seq<Part>,
    lines: Lines,
    join: Joining,
    ctx: Pages,
    mem: Member,
)
    requires
        are_tied(of, made, ctx.query, steps, parts, lines, join),
        super::match_held::lists_names(ctx.query),
        super::started::starts_plainly(ctx.query),
    ensures
        forall|k: int|
            0 <= k < match_by(ctx.query).len() ==> super::expr::ready(
                Lowering { rows: false, ..made.first },
                Ctx::Above,
                asked_of(ctx, mem),
                #[trigger] match_by(ctx.query)[k],
                0,
            ),
{
    let first = Lowering { rows: false, ..made.first };
    let (by, q) = (match_by(ctx.query), asked_of(ctx, mem));
    lemma_tied_grown(of, made, ctx.query, steps, parts, lines, join);
    assert(lines.l.placeholders == lines.mid.placeholders);
    assert forall|k: int| 0 <= k < by.len() implies super::expr::ready(
        first,
        Ctx::Above,
        q,
        #[trigger] by[k],
        0,
    ) by {
        let name = match by[k].is {
            opentide_yaral::reading::Kind::Variable(x) => x,
            _ => arbitrary(),
        };
        assert(super::started::is_named_by(by[k], name@));
        super::started::lemma_variable_there(lines.l, lines, ctx.query, k, name@);
        assert(first.placeholders.at(name@) is Some);
        assert(super::boxes::readable_one(first, Ctx::Above, q, by[k]));
    }
}

} // verus!
