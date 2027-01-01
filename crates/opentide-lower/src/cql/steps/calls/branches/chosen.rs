//! `case { }` and `match { }` whose branches are filters and then assignments, whatever the
//! assignments read: the form that `branch.rs` writes as `one_reading`, proved.
//!
//! One filter keeps the events that some branch takes, a `map` writes the number of each
//! row's branch into `$case`, and one `map` for each assignment of each branch sets its
//! field on the rows of that branch and leaves it on every other. A value is lowered over
//! the columns that the assignments before it leave, so it reads what they set.
//!
//! A branch with no filter of its own, as one of `match` that has only a guard, reads its
//! first value of exactly the event of the statement: that value is a literal or a field,
//! which is the same of any two rows of one event. Another value there, a function say, may
//! tell such rows apart, as a box of one is given every column. Where a branch is not of the
//! form, or a value is not read as a value, the flow is left as it was.
// A glob: as in the module above.
#[cfg(verus_keep_ghost)]
use super::super::super::super::stages::read::branches::{guard_test, match_guards};
#[cfg(verus_keep_ghost)]
use super::super::super::super::stages::read::columns::name_in;
#[allow(clippy::wildcard_imports)]
use super::*;
use crate::form::{Constant, Op, Term};

#[cfg(verus_keep_ghost)]
use super::super::super::super::Kept;
#[cfg(verus_keep_ghost)]
use super::super::super::super::flow::changes;
#[cfg(verus_keep_ghost)]
use crate::made::{constant_says, lemma_dressed_term};
#[cfg(verus_keep_ghost)]
use crate::told::{lemma_constant_worth, lemma_plain_gives, lemma_tests_tell};

#[cfg(verus_keep_ghost)]
use opentide_cql::reading::Expr;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Env;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::one;

#[cfg(verus_keep_ghost)]
use super::super::super::super::flow::is_row;
#[cfg(verus_keep_ghost)]
use super::super::super::super::flow::sets::or_else;
#[cfg(verus_keep_ghost)]
use super::super::super::super::flow::turns::{
    Turns, lemma_turns_map, lemma_turns_start, turns_from,
};
#[cfg(verus_keep_ghost)]
use super::super::super::super::stages::read::branches::guarding;
#[cfg(verus_keep_ghost)]
use super::copies::{lemma_source, source};
#[cfg(verus_keep_ghost)]
use super::moves::*;
#[cfg(verus_keep_ghost)]
use super::{lemma_literal, literal};

verus! {

/// What an assignment of a value says.
spec fn value_says(expr: Expr, depth: nat) -> flow::Says {
    |q: Asked| meaning::value(q, expr, depth)
}

/// The field that a stage assigns, and what it says.
spec fn assigned(step: Step, depth: nat) -> (Text, flow::Says) {
    match step.is {
        Written::Assign(a) => (name_in(*a.field)->0, value_says(*a.value, depth)),
        _ => arbitrary(),
    }
}

/// What the assignments behind the first `from` stages are.
spec fn sets_of(steps: Seq<Step>, from: int, depth: nat) -> Sets {
    Seq::new((steps.len() - from) as nat, |i: int| assigned(steps[from + i], depth))
}

/// Whether the value of an assignment is of the fields of the event alone: a literal, or a
/// field.
spec fn of_fields(step: Step) -> bool {
    step.is matches Written::Assign(a) && (literal(*a.value) || source(*a.value) is Some)
}

/// Such a value is the same of any two rows whose events are alike.
proof fn lemma_fields_only(expr: Expr, depth: nat)
    requires
        literal(expr) || source(expr) is Some,
        depth < DEPTH,
    ensures
        fields_only(value_says(expr, depth)),
{
    let says = value_says(expr, depth);
    assert forall|g: Ground, a: Asked, b: Asked, x: Event, y: Event|
        #![trigger is_row(g, a, x), is_row(g, b, y)]
        is_row(g, a, x) && is_row(g, b, y) && alike(x, y) implies says(a) == says(b) by {
        if literal(expr) {
            lemma_literal(expr, depth);
            let stead = |q: Asked| meaning::value(q, expr, depth);
            assert(stead(a) == stead(b));
        } else {
            let name = source(expr)->0;
            lemma_source(expr, depth);
            let copied = |q: Asked| meaning::value(q, expr, depth);
            assert(copied(a) == field(a, name));
            assert(copied(b) == field(b, name));
            assert(x(name) == field(a, name));
            assert(y(name) == field(b, name));
        }
    }
}

/// What is known of a branch once its guard and its filters are read: `test` picks the rows
/// that it takes.
spec fn read_ok(
    names: Names,
    query: Text,
    cols: Layout,
    depth: nat,
    pipeline: Pipeline,
    from: int,
    test: Predicate,
    one: Moves,
) -> bool {
    &&& 0 <= from <= pipeline.steps@.len()
    &&& 0 < pipeline.steps@.len()
    &&& from == 0 ==> of_fields(pipeline.steps@[0])
    &&& forall|i: int|
        from <= i < pipeline.steps@.len() ==> (#[trigger] pipeline.steps@[i]).is is Assign
    &&& forall|i: int| 0 <= i < from ==> per_event(#[trigger] pipeline.steps@[i])
    &&& one.tests.len() == from
    &&& one.to == sets_of(pipeline.steps@, from, depth)
    &&& true_there(names, query, cols, test, entered(one))
    &&& reads_chain(step_means(query, depth), cols, pipeline.steps@.take(from), one.tests, cols)
    &&& gives_for(query, cols, one.tests, one.test, unchanged(), |g: Ground| true)
}

/// A branch with no stage of a filter reads its first value of the event itself.
proof fn lemma_opens(
    names: Names,
    query: Text,
    cols: Layout,
    depth: nat,
    pipeline: Pipeline,
    from: int,
    test: Predicate,
    one: Moves,
)
    requires
        read_ok(names, query, cols, depth, pipeline, from, test, one),
        depth < DEPTH,
    ensures
        opens(one),
{
    if one.tests.len() == 0 && one.to.len() > 0 {
        let step = pipeline.steps@[0];
        let a = match step.is {
            Written::Assign(a) => a,
            _ => arbitrary(),
        };
        lemma_fields_only(*a.value, depth);
        assert(one.to[0] == assigned(step, depth));
    }
}

/// Whether the assignment at a stage was read as its name and value.
spec fn assign_read(step: Step, depth: nat) -> bool {
    &&& per_event(step)
    &&& step.is matches Written::Assign(a) && assign_stage(a, depth) == Some(
        each_by(assigns(assigned(step, depth).0, assigned(step, depth).1)),
    )
}

/// The stages of a branch are what its stages of filters and its assignments say.
proof fn lemma_branch_reads(
    query: Text,
    cols: Layout,
    depth: nat,
    steps: Seq<Step>,
    from: int,
    tests: Seq<Stage>,
    n: int,
)
    requires
        0 <= from <= steps.len(),
        tests.len() == from,
        forall|i: int| from <= i < steps.len() ==> assign_read(#[trigger] steps[i], depth),
        reads_chain(step_means(query, depth), cols, steps.take(from), tests, cols),
        0 <= n <= steps.len() - from,
    ensures
        reads_chain(
            step_means(query, depth),
            cols,
            steps.take(from + n),
            tests + set_stages(sets_of(steps, from, depth).take(n)),
            cols,
        ),
    decreases n,
{
    let to = sets_of(steps, from, depth);
    let means = step_means(query, depth);
    if n == 0 {
        assert(tests + set_stages(to.take(0)) =~= tests);
    } else {
        let i = from + n - 1;
        lemma_branch_reads(query, cols, depth, steps, from, tests, n - 1);
        let had = tests + set_stages(to.take(n - 1));
        assert(assign_read(steps[i], depth));
        let a = match steps[i].is {
            Written::Assign(a) => a,
            _ => arbitrary(),
        };
        let (name, value) = assigned(steps[i], depth);
        assert(to[n - 1] == assigned(steps[i], depth));
        let stage = each_by(assigns(name, value));
        assert(assign_says(0, query, cols, a, depth, stage, cols));
        lemma_assign_means(0, query, cols, a, depth, stage, cols);
        assert(means_at(means, cols, steps[i], stage, cols));
        lemma_chain_more(means, cols, steps, i, had, stage);
        assert(had.push(stage) =~= tests + set_stages(to.take(n)));
    }
}

/// Whether some branch assigns this column.
spec fn assigned_column(of: Seq<Moves>, c: Text) -> bool {
    exists|k: int, i: int|
        0 <= k < of.len() && 0 <= i < of[k].to.len() && c == column_of((#[trigger] of[k].to[i]).0)
}

/// What [`moving`] says of a row, and that it holds what it held in every other column.
spec fn going(query: Text, cols: Layout, of: Seq<Moves>, lay: Layout, done: Seq<Sets>) -> Turns {
    |g: Ground, a: Record, b: Record|
        {
            &&& moving(query, cols, of, lay, done)(g, a, b)
            &&& forall|c: Text|
                c != "$case"@ && !assigned_column(of, c) ==> #[trigger] value_at(b, c) == value_at(
                    a,
                    c,
                )
        }
}

/// A `map` of one column.
proof fn lemma_one_set(row: Record, new: Record, of: Seq<(String, Term)>, values: Seq<Value>)
    requires
        of.len() == 1,
        values.len() == 1,
        flow::maps::is_behind(row, new, of, values, None, Seq::empty()),
    ensures
        forall|c: Text| #[trigger]
            value_at(new, c) == if c == of[0].0@ {
                values[0]
            } else {
                value_at(row, c)
            },
{
    let set = of.map_values(|one: (String, Term)| one.0@);
    assert forall|c: Text| #[trigger]
        value_at(new, c) == if c == of[0].0@ {
            values[0]
        } else {
            value_at(row, c)
        } by {
        assert(set =~= seq![of[0].0@]);
        lemma_last(set, c);
        if c == of[0].0@ {
            assert(set[0] == c);
        }
        assert(value_at(new, c) == flow::maps::then_holds(row, set, values, None, Seq::empty(), c));
    }
}

/// Two numbers are equal as the values that they are.
proof fn lemma_same_number(
    e: Env,
    own: Map<Text, Text>,
    op: means::Op,
    case: opentide_semantics::words::Case,
    a: int,
    b: int,
)
    requires
        op is Eq,
    ensures
        crate::told::one_meets(e, own, op, case, Value::Int(a), seq![Value::Int(b)]) == (a == b),
{
    reveal_with_fuel(one, 2);
    let of = opentide_semantics::value::listed(one(Value::Int(a)));
    let given = seq![Value::Int(b)];
    assert(of =~= seq![Value::Int(a)]);
    let said = crate::told::plain(op, case);
    let p: int = opentide_semantics::value::two_to(1074) as int;
    opentide_semantics::algebra::values::lemma_two_to(1074, 1074);
    assert((a * p == b * p) == (a == b)) by (nonlinear_arith)
        requires
            p >= 1,
    ;
    assert(opentide_semantics::value::key(Value::Int(a)) == opentide_semantics::value::Key::Number(
        a * p,
    ));
    assert(opentide_semantics::value::key(Value::Int(b)) == opentide_semantics::value::Key::Number(
        b * p,
    ));
    assert(opentide_semantics::test::conversion(said.op, None) is None);
    assert(opentide_semantics::env::taken_if(e, said.convert) is None);
    assert(opentide_semantics::test::folded(case, Value::Int(a)) == Value::Int(a));
    assert(opentide_semantics::test::folded(case, Value::Int(b)) == Value::Int(b));
    let t = opentide_semantics::test::compare(e, own, said, of[0], given[0]);
    assert(t is True == (a == b));
    if a == b {
        assert(crate::told::one_meets(e, own, op, case, Value::Int(a), given));
    }
}

/// Whether some branch takes the row.
spec fn taken_by(of: Seq<Moves>) -> Test {
    |q: Asked| exists|k: int| 0 <= k < of.len() && entered(#[trigger] of[k])(q)
}

/// No branch has done an assignment yet.
spec fn none_done(of: Seq<Moves>) -> Seq<Sets> {
    Seq::new(of.len(), |k: int| Sets::empty())
}

/// The plan behind the filter and the `map` of `$case`: what `start`, the plan of the filter,
/// gives, and what its rows have become.
spec fn numbered(
    start: formal::Json,
    s: Shape,
    j: formal::Json,
    names: Names,
    query: Text,
    cols: Layout,
    of: Seq<Moves>,
    was: May,
    kept: Kept,
) -> bool {
    &&& flows(start, names, s, behind(was, passing(query, cols, taken_by(of))))
    &&& turns_from(j, start, names, going(query, cols, of, cols, none_done(of)))
    &&& s.query == query
    &&& s.cols == cols
    &&& s.by == flow::ways::by_keys(kept.1, false)
    &&& forall|g: Ground, row: Record| #[trigger] (s.also)(g, row) ==> all_there(kept.0, row)
}

/// The end of the proof: the rows behind all the `map`s, in a flow whose columns are those
/// that the assignments leave, are the statement.
proof fn lemma_chosen_flows(
    j: formal::Json,
    start: formal::Json,
    names: Names,
    s: Shape,
    t: Shape,
    was: May,
    of: Seq<Moves>,
    ways: Seq<flow::ways::Way>,
    present: Set<Text>,
    left: Set<Text>,
)
    requires
        flows(start, names, s, behind(was, passing(s.query, s.cols, taken_by(of)))),
        turns_from(
            j,
            start,
            names,
            going(s.query, s.cols, of, t.cols, of.map_values(|one: Moves| one.to)),
        ),
        closed(was),
        forall|k: int|
            0 <= k < of.len() ==> gives_for(
                s.query,
                s.cols,
                (#[trigger] of[k]).tests,
                of[k].test,
                unchanged(),
                |g: Ground| true,
            ),
        forall|k: int| 0 <= k < of.len() ==> opens(#[trigger] of[k]),
        t.query == s.query,
        s.by == flow::ways::by_keys(ways, false),
        t.by == s.by,
        flow::ways::all_own(ways),
        !flow::ways::columns(ways).contains("$case"@),
        forall|g: Ground, row: Record| #[trigger] (s.also)(g, row) ==> all_there(present, row),
        forall|g: Ground, row: Record| #[trigger] (t.also)(g, row) == all_there(left, row),
        forall|n: Text| #[trigger]
            left.contains(n) ==> present.contains(n) && (forall|k: int, i: int|
                0 <= k < of.len() && 0 <= i < of[k].to.len() ==> (#[trigger] of[k].to[i]).0 != n),
    ensures
        flows(j, names, t, behind(was, statement_of(s.query, s.cols, of))),
{
    let query = s.query;
    let cols = s.cols;
    let lay = t.cols;
    let some = taken_by(of);
    let turns = going(query, cols, of, lay, of.map_values(|one: Moves| one.to));
    assert forall|q: Asked| #[trigger] some(q) == (first_move(of, q, 0) < of.len()) by {
        lemma_first_move(of, q, 0);
        if some(q) {
            let i = choose|i: int| 0 <= i < of.len() && entered(#[trigger] of[i])(q);
        }
    }
    assert forall|g: Ground, a: Record, b: Record|
        #![trigger turns(g, a, b)]
        fit(g, s, a) && turns(g, a, b) implies fit(g, t, b) && changes(
        g,
        moved_to(query, cols, of),
        event_of(g, query, cols, a),
        event_of(g, t.query, t.cols, b),
    ) by {
        lemma_moving_done(g, query, cols, of, lay, a, b);
        assert((s.also)(g, a));
        lemma_case_column();
        assert(all_there(left, b)) by {
            assert forall|n: Text| #[trigger] left.contains(n) implies !(value_at(
                b,
                column_of(n),
            ) is Missing) by {
                lemma_columns_apart(n, n);
                let c = column_of(n);
                assert(c != "$case"@);
                assert(!assigned_column(of, c)) by {
                    if assigned_column(of, c) {
                        let (k, i) = choose|k: int, i: int|
                            0 <= k < of.len() && 0 <= i < of[k].to.len() && c == column_of(
                                (#[trigger] of[k].to[i]).0,
                            );
                        lemma_columns_apart(n, of[k].to[i].0);
                    }
                }
                assert(value_at(b, c) == value_at(a, c));
            }
        }
        assert((t.also)(g, b));
    }
    lemma_by_keys(ways, false);
    let by = s.by;
    assert forall|g: Ground, a: Record, b: Record, x: Record, y: Record|
        #![trigger turns(g, a, x), turns(g, b, y)]
        fit(g, s, a) && fit(g, s, b) && turns(g, a, x) && turns(g, b, y) implies (t.by)(g, x, y)
        == (s.by)(g, a, b) by {
        lemma_case_column();
        assert forall|c: Text| #[trigger] flow::ways::columns(ways).contains(c) implies value_at(
            x,
            c,
        ) == value_at(a, c) && value_at(y, c) == value_at(b, c) by {
            let i = choose|i: int|
                0 <= i < flow::ways::columns(ways).len() && flow::ways::columns(ways)[i] == c;
            assert(flow::ways::plain_column(ways[i].0));
            assert(!assigned_column(of, c)) by {
                if assigned_column(of, c) {
                    let (k, m) = choose|k: int, m: int|
                        0 <= k < of.len() && 0 <= m < of[k].to.len() && c == column_of(
                            (#[trigger] of[k].to[m]).0,
                        );
                    lemma_columns_apart(of[k].to[m].0, of[k].to[m].0);
                }
            }
        }
        assert(by(g, x, y) == by(g, a, b));
    }
    lemma_moved_flows(j, start, names, s, t, was, of, some, turns);
}

} // verus!

/// What the filters of a branch are read as, and where its assignments begin.
#[verus_verify]
struct Read {
    test: Predicate,
    from: usize,
    /// The place of the branch.
    at: ByteSpan,
    #[cfg(verus_keep_ghost_body)]
    tests: Ghost<Seq<Stage>>,
    #[cfg(verus_keep_ghost_body)]
    says: Ghost<Test>,
}

#[verus_verify]
impl Lowerer<'_> {
    /// The filters that a branch begins with. `None` where it has none, where another
    /// stage than an assignment follows them, and for a filter that is not read.
    #[verus_spec(r =>
        requires
            crate::cql::steps::pending_holds(),
            old(self).depth < DEPTH,
        ensures
            final(self).plans() == old(self).plans(),
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            r matches Some(one) ==> {
                &&& 0 <= one.from <= pipeline.steps@.len()
                &&& 0 < pipeline.steps@.len()
                &&& one.from == 0 ==> of_fields(pipeline.steps@[0])
                &&& forall|i: int| one.from <= i < pipeline.steps@.len() ==> (#[trigger] pipeline.steps@[i]).is is Assign
                &&& forall|i: int| 0 <= i < one.from ==> per_event(#[trigger] pipeline.steps@[i])
                &&& one.tests@.len() == one.from
                &&& true_there(old(self).plans(), old(self).query@, cols.layout(), one.test, one.says@)
                &&& reads_chain(step_means(old(self).query@, old(self).depth as nat), cols.layout(), pipeline.steps@.take(one.from as int), one.tests@, cols.layout())
                &&& gives_for(old(self).query@, cols.layout(), one.tests@, one.says@, unchanged(), |g: Ground| true)
            },
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    #[expect(clippy::too_many_lines, reason = "much of it is the proof")]
    #[expect(clippy::manual_let_else, reason = "Verus has no `let else`")]
    fn filters_read(&mut self, pipeline: &Pipeline, cols: &Columns) -> Option<Read> {
        proof_decl! {
            let ghost (plans, query, depth) = (self.plans(), self.query@, self.depth as nat);
            let ghost layout = cols.layout();
            let ghost means = step_means(query, depth);
            let ghost good = |g: Ground| true;
            let ghost mut says: Seq<Test> = Seq::empty();
            let ghost mut stages: Seq<Stage> = Seq::empty();
        }
        let steps = pipeline.steps.as_slice();
        let mut tests: Vec<Predicate> = Vec::new();
        let mut from = 0;
        proof! {
            assert(steps@.take(0) =~= Seq::empty());
            assert(gives_for(query, layout, stages, all_of(says), unchanged(), good)) by {
                assert forall|g: Ground, e: Event| #[trigger] genuine(g, query, layout, e) && good(g) implies {
                    let q = of_event(g, query, layout, e);
                    let may = one_after_another(starts(g, seq![e]), stages);
                    &&& all_of(says)(q) ==> may(g, seq![unchanged()(q, e)])
                    &&& !all_of(says)(q) ==> may(g, Seq::<Event>::empty())
                } by {
                    assert(all_of(says)(of_event(g, query, layout, e)));
                }
            }
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                crate::cql::steps::pending_holds(),
                from <= steps@.len(),
                steps@ == pipeline.steps@,
                self.plans() == plans,
                plans == old(self).plans(),
                self.query == old(self).query,
                self.query@ == query,
                self.depth == old(self).depth,
                self.depth as nat == depth,
                depth < DEPTH,
                cols.layout() == layout,
                means == step_means(query, depth),
                good == (|g: Ground| true),
                stages.len() == from,
                tests@.len() == from,
                says.len() == from,
                reads_chain(means, layout, steps@.take(from as int), stages, layout),
                forall|k: int| 0 <= k < from ==> per_event(#[trigger] steps@[k]),
                forall|k: int| 0 <= k < from ==> true_there(plans, query, layout, #[trigger] tests@[k], says[k]),
                gives_for(query, layout, stages, all_of(says), unchanged(), good),
            decreases steps@.len() - from,
        ))]
        while from < steps.len() && !matches!(&steps[from].is, Written::Assign(_)) {
            let test = self.usual_filter(&steps[from], cols)?;
            proof_decl! {
                let ghost (had, before) = (stages, says);
                let ghost one: Test = choose|one: Test| filter_read(plans, query, layout, depth, steps@[from as int], test, one);
            }
            proof! {
                let stage = passing(query, layout, one);
                lemma_and_filter(query, layout, had, all_of(before), one, good);
                lemma_all_of_push(before, one);
                lemma_chain_more(means, layout, steps@, from as int, had, stage);
                says = before.push(one);
                stages = had.push(stage);
            }
            tests.push(test);
            from += 1;
        }
        // With no filter, the first value is read of the event of the statement itself.
        if from == 0 {
            if steps.is_empty() {
                return None;
            }
            let first = match &steps[0].is {
                Written::Assign(assignment) => assignment,
                _ => return None,
            };
            if !is_literal(&first.value) && source_of(&first.value).is_none() {
                return None;
            }
        }
        let mut k = from;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                from <= k <= steps@.len(),
                self.plans() == plans,
                plans == old(self).plans(),
                self.query == old(self).query,
                self.depth == old(self).depth,
                forall|i: int| from <= i < k ==> (#[trigger] steps@[i]).is is Assign,
            decreases steps@.len() - k,
        ))]
        while k < steps.len() {
            if !matches!(&steps[k].is, Written::Assign(_)) {
                return None;
            }
            k += 1;
        }
        proof_decl! { let ghost each = tests@; }
        let test = if tests.is_empty() {
            placed::literal(&self.s, true, pipeline.at)
        } else if tests.len() == 1 {
            tests.remove(0)
        } else {
            placed::all(&self.s, tests, pipeline.at)
        };
        proof! {
            assert forall|w: World, here: Scope|
                has_plans(w, plans) && #[trigger] sound(ground(w), query, layout, here.row)
                implies #[trigger] true_when(w, test, here, all_of(says)(asked(ground(w), query, layout, here.row))) by {
                let q = asked(ground(w), query, layout, here.row);
                let hold = Seq::new(says.len(), |k: int| (says[k])(q));
                assert(each_when(w, each, here, hold)) by {
                    assert forall|k: int| 0 <= k < each.len() implies true_when(w, #[trigger] each[k], here, hold[k]) by {
                        assert(true_there(plans, query, layout, each[k], says[k]));
                    }
                }
                assert(all_of(says)(q) == forall|k: int| 0 <= k < hold.len() ==> hold[k]) by {
                    if all_of(says)(q) {
                        assert forall|k: int| 0 <= k < hold.len() implies hold[k] by {
                            assert((says[k])(q));
                        }
                    }
                    if forall|k: int| 0 <= k < hold.len() ==> hold[k] {
                        assert forall|k: int| 0 <= k < says.len() implies (#[trigger] says[k])(q) by {
                            assert(hold[k]);
                        }
                    }
                }
                if each.len() == 1 {
                    assert(true_when(w, each[0], here, hold[0]));
                    assert(all_of(says)(q) == hold[0]);
                }
            }
            assert(true_there(plans, query, layout, test, all_of(says)));
        }
        proof_with! { tests: Ghost(stages), says: Ghost(all_of(says)) }
        let read = Read {
            test,
            from,
            at: pipeline.at,
        };
        Some(read)
    }

    /// The filter that keeps the rows that some branch takes, and the `map` that writes the
    /// number of each row's branch.
    #[verus_spec(
        with Ghost(of): Ghost<Seq<Moves>>
        requires
            old(flow).told(self.query@, self.plans()),
            0 < reads@.len() <= BRANCHES,
            of.len() == reads@.len(),
            forall|k: int| 0 <= k < reads@.len() ==> true_there(self.plans(), self.query@, old(flow).cols.layout(), (#[trigger] reads@[k]).test, entered(of[k])),
        ensures
            final(flow).cols.layout() == old(flow).cols.layout(),
            final(flow).cols.kept() == old(flow).cols.kept(),
            final(flow).aggregated == old(flow).aggregated,
            flow::ways::all_own(final(flow).cols.kept().1),
            exists|start: formal::Json, s: Shape| #[trigger] numbered(start, s, final(flow).plan.formal(),
                self.plans(), self.query@, old(flow).cols.layout(), of, old(flow).may(), old(flow).cols.kept()),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    #[expect(clippy::too_many_lines, reason = "much of it is the proof")]
    #[expect(
        clippy::cast_possible_wrap,
        reason = "the number of a branch, below 64"
    )]
    fn number_rows(&self, flow: &mut Flow, reads: &[Read], at: ByteSpan) {
        proof_decl! {
            let ghost was = *flow;
            let ghost (plans, query, cols) = (self.plans(), self.query@, flow.cols.layout());
            let ghost kept = flow.cols.kept();
            let ghost some = taken_by(of);
        }
        let mut tests: Vec<Predicate> = Vec::new();
        let mut cases: Vec<(Predicate, Term)> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= reads@.len(),
                reads@.len() <= BRANCHES,
                of.len() == reads@.len(),
                tests@.len() == i,
                cases@.len() == i,
                forall|k: int| 0 <= k < reads@.len() ==> true_there(plans, query, cols, (#[trigger] reads@[k]).test, entered(of[k])), forall|k: int| 0 <= k < i ==> true_there(plans, query, cols, #[trigger] tests@[k], entered(of[k])),
                forall|k: int| 0 <= k < i ==> true_there(plans, query, cols, (#[trigger] cases@[k]).0, entered(of[k])),
                forall|k: int| 0 <= k < i ==> forall|x: means::Term| #[trigger] says_term((#[trigger] cases@[k]).1.formal(), x)
                    ==> (x matches means::Term::Const(v) && constant_says(Constant::Int(k as i64).says(), v)),
            decreases reads@.len() - i,
        ))]
        while i < reads.len() {
            proof! { assert(true_there(plans, query, cols, reads@[i as int].test, entered(of[i as int]))); }
            let test = reads[i].test.again();
            proof! { lemma_same_test(plans, query, cols, test, reads@[i as int].test, entered(of[i as int])); }
            tests.push(test);
            let test = reads[i].test.again();
            proof! { lemma_same_test(plans, query, cols, test, reads@[i as int].test, entered(of[i as int])); }
            let number = placed::term(
                &self.s,
                Term::constant(Constant::Int(i as i64)),
                reads[i].at,
            );
            cases.push((test, number));
            i += 1;
        }
        proof_decl! { let ghost each = tests@; }
        let test = if tests.len() == 1 {
            tests.remove(0)
        } else {
            placed::any(&self.s, tests, at)
        };
        proof! {
            assert forall|w: World, here: Scope|
                has_plans(w, plans) && #[trigger] sound(ground(w), query, cols, here.row)
                implies #[trigger] true_when(w, test, here, some(asked(ground(w), query, cols, here.row))) by {
                let q = asked(ground(w), query, cols, here.row);
                let hold = Seq::new(of.len(), |k: int| entered(of[k])(q));
                assert(each_when(w, each, here, hold)) by {
                    assert forall|k: int| 0 <= k < each.len() implies true_when(w, #[trigger] each[k], here, hold[k]) by {
                        assert(true_there(plans, query, cols, each[k], entered(of[k])));
                    }
                }
                assert(some(q) == exists|k: int| 0 <= k < hold.len() && hold[k]) by {
                    if some(q) {
                        let k = choose|k: int| 0 <= k < of.len() && entered(#[trigger] of[k])(q);
                        assert(hold[k]);
                    }
                    if exists|k: int| 0 <= k < hold.len() && hold[k] {
                        let k = choose|k: int| 0 <= k < hold.len() && hold[k];
                        assert(entered(of[k])(q));
                    }
                }
                if each.len() == 1 {
                    assert(true_when(w, each[0], here, hold[0]));
                    assert(some(q) == hold[0]);
                }
            }
            assert(true_there(plans, query, cols, test, some));
        }
        proof_decl! { let ghost all = cases@; }
        let chosen = Term::choose(cases, None);
        proof_decl! { let ghost made = chosen; }
        let chosen = placed::term(&self.s, chosen, at);
        let input = std::mem::replace(&mut flow.plan, Plan::named(""));
        proof_decl! { let ghost (tested, before) = (test, input.formal()); }
        let filter = input.filter(test);
        proof_decl! { let ghost filtering = filter.formal(); }
        let filtered = self.plan_placed(filter, at);
        proof_decl! { let ghost under = filtered.formal(); }
        let set = vec![("$case".to_owned(), chosen)];
        proof_decl! { let ghost sets = set@; }
        let node = filtered.map(set);
        proof_decl! { let ghost numbering = node.formal(); }
        flow.plan = self.plan_placed(node, at);
        proof! {
            let s = was.shape(query);
            let had = behind(was.said@, passing(query, cols, some));
            lemma_by_keys(kept.1, false);
            lemma_filtered(filtering, before, plans, s, was.said@, tested, some);
            lemma_filtered_also(filtering, before, plans, s, was.said@, had, tested, some);
            let also = |g: Ground, row: Record| (s.also)(g, row) && some(asked(g, s.query, s.cols, row));
            let both = Shape { also, ..s };
            lemma_as_flows(under, filtering, plans, both, had);
            let start = |g: Ground, a: Record, b: Record| a == b && fit(g, both, a);
            lemma_turns_start(under, plans, both, had);
            let good = |g: Ground, row: Record| sound(g, query, cols, row) && some(asked(g, query, cols, row));
            let values = |g: Ground, row: Record| seq![Value::Int(first_move(of, asked(g, query, cols, row), 0))];
            let more = going(query, cols, of, cols, none_done(of));
            let j = flow.plan.formal();
            assert forall|p: means::Plan| #[trigger] says_plan(j, p) implies flow::maps::says_map(p, under, sets, None, Seq::empty()) by {
                assert(says_plan(numbering, p));
                flow::maps::lemma_sets(numbering, under, sets, p);
            }
            assert forall|w: World, here: Scope, k: int|
                has_plans(w, plans) && good(ground(w), here.row) && 0 <= k < sets.len()
                implies #[trigger] worth(w, sets[k].1, here, values(ground(w), here.row)[k]) by {
                let q = asked(ground(w), query, cols, here.row);
                let first = first_move(of, q, 0);
                lemma_first_move(of, q, 0);
                assert(first < of.len()) by {
                    let i = choose|i: int| 0 <= i < of.len() && entered(#[trigger] of[i])(q);
                }
                assert forall|x: means::Term| #[trigger] says_term(sets[k].1.formal(), x) implies gives(w, x, here, Value::Int(first)) by {
                    assert(says_term(made.formal(), x));
                    let ps = x->Choose_0;
                    let holds = Seq::new(of.len(), |i: int| entered(of[i])(q));
                    assert forall|i: int| 0 <= i < ps.len() implies tells(w, #[trigger] ps[i].0, here, holds[i]) by {
                        assert(true_there(plans, query, cols, all[i].0, entered(of[i])));
                        assert(true_when(w, all[i].0, here, entered(of[i])(q)));
                        assert(says(all[i].0.formal(), ps[i].0));
                    }
                    assert forall|i: int| 0 <= i < first implies !holds[i] by {
                        assert(!entered(of[i])(q));
                    }
                    let number = all[first].1;
                    assert(says_term(number.formal(), ps[first].1));
                    lemma_constant_worth(w, Constant::Int(first as i64), number, here);
                    assert(worth(w, number, here, Value::Int(first)));
                    lemma_choose_gives(w, ps, None, here, first, holds, Value::Int(first));
                }
            }
            assert forall|w: World, a: Record, b: Record, new: Record|
                #![trigger start(ground(w), a, b), flow::maps::is_behind(b, new, sets, values(ground(w), b), None, Seq::empty())]
                has_plans(w, plans) && start(ground(w), a, b)
                    && flow::maps::is_behind(b, new, sets, values(ground(w), b), None, Seq::empty())
                implies more(ground(w), a, new) by {
                let g = ground(w);
                let q = asked(g, query, cols, a);
                lemma_one_set(b, new, sets, values(g, b));
                lemma_first_move(of, q, 0);
                assert(first_move(of, q, 0) < of.len()) by {
                    assert(some(q));
                    let i = choose|i: int| 0 <= i < of.len() && entered(#[trigger] of[i])(q);
                }
                lemma_moving_start(g, query, cols, of, a, new);
                assert(moving(query, cols, of, cols, none_done(of))(g, a, new));
                assert forall|c: Text| c != "$case"@ && !assigned_column(of, c) implies #[trigger] value_at(new, c) == value_at(a, c) by {}
            }
            assert forall|g: Ground, a: Record, b: Record| #[trigger] start(g, a, b) implies good(g, b) by {}
            lemma_turns_map(j, under, under, plans, sets, start, good, values, more);
            assert(numbered(under, both, j, plans, query, cols, of, was.said@, kept));
            // The same of what the contract names, which the solver is told of here.
            assert(was.may() == was.said@);
            assert(numbered(under, both, flow.plan.formal(), self.plans(), self.query@, was.cols.layout(), of, was.may(), was.cols.kept()));
        }
    }

    /// The `map` of one assignment of branch `j`. `false` where its value is not read as a
    /// value.
    #[verus_spec(r =>
        with Ghost(start): Ghost<formal::Json>, Ghost(from): Ghost<Layout>, Ghost(of): Ghost<Seq<Moves>>, Ghost(done): Ghost<Seq<Sets>>
        requires
            crate::cql::steps::pending_holds(),
            old(self).depth < DEPTH,
            turns_from(old(made).plan.formal(), start, old(self).plans(), going(old(self).query@, from, of, old(made).cols.layout(), done)),
            done.len() == of.len(),
            0 <= j < of.len(),
            j <= BRANCHES,
            done[j as int].len() < of[j as int].to.len(),
            of[j as int].to[done[j as int].len() as int] == assigned(*step, old(self).depth as nat),
        ensures
            final(self).plans() == old(self).plans(),
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            r ==> {
                let one = assigned(*step, old(self).depth as nat);
                &&& assign_read(*step, old(self).depth as nat)
                &&& turns_from(final(made).plan.formal(), start, old(self).plans(), going(old(self).query@, from, of,
                    final(made).cols.layout(), done.update(j as int, done[j as int].push(one))))
                &&& final(made).cols.layout().elements == old(made).cols.layout().elements
                &&& final(made).cols.kept().0 == old(made).cols.kept().0.remove(one.0)
                &&& final(made).cols.kept().1 == old(made).cols.kept().1
                &&& final(made).aggregated == old(made).aggregated
            },
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    #[expect(clippy::too_many_lines, reason = "much of it is the proof")]
    #[expect(
        clippy::cast_possible_wrap,
        reason = "the number of a branch, below 64"
    )]
    #[expect(clippy::manual_let_else, reason = "Verus has no `let else`")]
    fn assign_branch(
        &mut self,
        made: &mut Flow,
        step: &opentide_cql::reading::Step,
        j: usize,
        at: ByteSpan,
    ) -> bool {
        let assignment = match &step.is {
            Written::Assign(assignment) => assignment,
            _ => return false,
        };
        proof_decl! {
            let ghost (plans, query, depth) = (self.plans(), self.query@, self.depth as nat);
            let ghost lay = made.cols.layout();
        }
        let (name, value, number) = match self.usual_value(assignment, &made.cols) {
            Some(read) => read,
            None => return false,
        };
        proof_decl! { let ghost valued: flow::Says = |q: Asked| meaning::value(q, *assignment.value, depth); }
        proof! {
            assert(assigned(*step, depth).0 == name@);
            assert(assigned(*step, depth).1 =~= valued);
        }
        let case_field = placed::term(&self.s, Term::field("$case", None), at);
        let number_j = placed::term(&self.s, Term::constant(Constant::Int(j as i64)), at);
        proof_decl! { let ghost (read_case, branch_number, given) = (case_field, number_j, value); }
        let here_test = self.holds(case_field, Op::Eq(None), number_j, at);
        proof_decl! { let ghost tested = here_test; }
        let chosen = Term::choose(vec![(here_test, value)], None);
        proof_decl! { let ghost picking = chosen; }
        let chosen = placed::term(&self.s, chosen, at);
        proof_decl! { let ghost picked = chosen; }
        let (old, was) = self.field(name.as_str(), &made.cols, at);
        proof_decl! { let ghost before = old; }
        let numeric = number && was;
        let either = Term::call("coalesce", vec![chosen, old]);
        proof_decl! { let ghost call = either; }
        let written = either.written(":=");
        proof! {
            assert forall|x: means::Term| #[trigger] says_term(written.formal(), x) implies says_term(call.formal(), x) by {
                lemma_dressed_term(written.formal(), call.formal(), x);
            }
        }
        proof_decl! { let ghost dressed = written; }
        let one = placed::term(&self.s, written, at);
        let set = vec![(stored(name.as_str()), one)];
        proof_decl! { let ghost sets = set@; }
        let input = std::mem::replace(&mut made.plan, Plan::named(""));
        proof_decl! { let ghost under = input.formal(); }
        let node = input.map(set);
        proof_decl! { let ghost setting = node.formal(); }
        made.plan = self.plan_placed(node, at);
        made.cols.set(name.as_str(), numeric);
        proof! {
            let now = made.cols.layout();
            assert(now == sets_in(lay, seq![(name@, numeric)])) by {
                reveal_with_fuel(sets_in, 2);
            }
            let turns = going(query, from, of, lay, done);
            let more = going(query, from, of, now, done.update(j as int, done[j as int].push((name@, valued))));
            let good = |g: Ground, row: Record| sound(g, query, lay, row) && value_at(row, "$case"@) is Int;
            let held = |g: Ground, row: Record| {
                let q = asked(g, query, lay, row);
                if value_at(row, "$case"@) == Value::Int(j as int) {
                    or_else(valued(q), field(q, name@))
                } else {
                    field(q, name@)
                }
            };
            let values = |g: Ground, row: Record| seq![held(g, row)];
            let end = made.plan.formal();
            assert(number ==> holds_field(plans, query, lay, valued, number));
            lemma_field_holds(plans, query, lay, name@, was);
            assert forall|p: means::Plan| #[trigger] says_plan(end, p) implies flow::maps::says_map(p, under, sets, None, Seq::empty()) by {
                assert(says_plan(setting, p));
                flow::maps::lemma_sets(setting, under, sets, p);
            }
            assert forall|w: World, here: Scope, k: int|
                has_plans(w, plans) && good(ground(w), here.row) && 0 <= k < sets.len()
                implies #[trigger] worth(w, sets[k].1, here, values(ground(w), here.row)[k]) by {
                let g = ground(w);
                let q = asked(g, query, lay, here.row);
                let seen = value_at(here.row, "$case"@);
                let b = seen->Int_0;
                let taken = b == j as int;
                assert(worth(w, read_case, here, seen)) by {
                    assert forall|x: means::Term| #[trigger] says_term(read_case.formal(), x) implies gives(w, x, here, seen) by {
                        reveal(opentide_semantics::value::column);
                        lemma_plain_gives(w, x, here, seen);
                    }
                }
                let wanted = Value::Int(j as int);
                lemma_constant_worth(w, Constant::Int(j as i64), branch_number, here);
                assert(true_when(w, tested, here, taken)) by {
                    assert forall|p: means::Predicate| #[trigger] says(tested.formal(), p) implies tells(w, p, here, taken) by {
                        lemma_tests_tell(w, p, read_case, Op::Eq(None), seq![branch_number], here, seen, seq![wanted]);
                        let t = p->Test_0;
                        lemma_same_number(w.env, w.module.tokenizers, t.op, opentide_semantics::env::taken(w.env, t.case), b, j as int);
                    }
                }
                let first: Value = if taken { valued(q) } else { Value::Missing };
                assert(worth(w, given, here, valued(q)));
                assert(worth(w, picking, here, first)) by {
                    assert forall|x: means::Term| #[trigger] says_term(picking.formal(), x) implies gives(w, x, here, first) by {
                        let ps = x->Choose_0;
                        let holds = seq![taken];
                        assert(tells(w, ps[0].0, here, taken)) by {
                            assert(says(tested.formal(), ps[0].0));
                        }
                        assert(says_term(given.formal(), ps[0].1));
                        lemma_choose_gives(w, ps, None, here, if taken { 0int } else { 1int }, holds, first);
                    }
                }
                assert(worth(w, picked, here, first)) by {
                    assert forall|x: means::Term| #[trigger] says_term(picked.formal(), x) implies gives(w, x, here, first) by {
                        assert(says_term(picking.formal(), x));
                    }
                }
                assert(worth(w, before, here, field(q, name@)));
                crate::told::either::lemma_first_there(w, call, picked, before, here, first, field(q, name@));
                assert(worth(w, sets[k].1, here, held(g, here.row))) by {
                    assert forall|x: means::Term| #[trigger] says_term(sets[k].1.formal(), x) implies gives(w, x, here, held(g, here.row)) by {
                        assert(says_term(dressed.formal(), x));
                        assert(says_term(call.formal(), x));
                    }
                }
            }
            assert forall|w: World, a: Record, b: Record, new: Record|
                #![trigger turns(ground(w), a, b), flow::maps::is_behind(b, new, sets, values(ground(w), b), None, Seq::empty())]
                has_plans(w, plans) && turns(ground(w), a, b)
                    && flow::maps::is_behind(b, new, sets, values(ground(w), b), None, Seq::empty())
                implies more(ground(w), a, new) by {
                let g = ground(w);
                let q = asked(g, query, lay, b);
                let is = held(g, b);
                lemma_one_set(b, new, sets, values(g, b));
                assert(sets[0].0@ == column_of(name@));
                lemma_genuine(g, query, lay, b);
                let x = event_of(g, query, lay, b);
                assert(of_event(g, query, lay, x) == q);
                assert(x(name@) == field(q, name@));
                lemma_field_settled(g, query, lay, b, name@);
                assert(settled(valued(q)) && one_string(valued(q)) && (number ==> numeral(valued(q)) || valued(q) is Missing)) by {
                    assert(has_plans(w, plans) && sound(ground(w), query, lay, b));
                }
                assert(settled(field(q, name@)) && one_string(field(q, name@)) && (was ==> numeral(field(q, name@)) || field(q, name@) is Missing)) by {
                    assert(has_plans(w, plans) && sound(ground(w), query, lay, b));
                }
                lemma_moving_step(g, query, from, of, lay, done, j as int, name@, numeric, valued, a, b, new, is);
                lemma_case_column();
                lemma_columns_apart(name@, name@);
                assert forall|c: Text| c != "$case"@ && !assigned_column(of, c) implies #[trigger] value_at(new, c) == value_at(a, c) by {
                    let n = done[j as int].len() as int;
                    assert(of[j as int].to[n].0 == name@);
                    assert(c != column_of(name@));
                    assert(value_at(b, c) == value_at(a, c));
                }
            }
            assert forall|g: Ground, a: Record, b: Record| #[trigger] turns(g, a, b) implies good(g, b) by {}
            lemma_turns_map(end, under, start, plans, sets, turns, good, values, more);
            assert(done.update(j as int, done[j as int].push((name@, valued))) == done.update(j as int, done[j as int].push(assigned(*step, depth))));
        }
        true
    }

    /// `case` of branches of filters and then assignments, whatever the assignments read.
    /// Whether the statement is one of it; where it is not, the flow is as it was.
    #[verus_spec(r =>
        requires
            crate::cql::steps::pending_holds(),
            old(flow).told(old(self).query@, old(self).plans()),
            staged(*old(flow)),
        ensures
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            final(self).plans() == old(self).plans(),
            !r ==> *final(flow) == *old(flow),
            r ==> final(flow).told(final(self).query@, final(self).plans())
                && staged(*final(flow))
                && exists|s: Stage|
                    case_means(old(self).query@, old(flow).cols.layout(), branches@, old(self).depth as nat, s, final(flow).cols.layout())
                        && final(flow).may() == #[trigger] behind(old(flow).may(), s),
    )]
    pub(super) fn case_chain(
        &mut self,
        branches: &[Pipeline],
        flow: &mut Flow,
        at: ByteSpan,
    ) -> bool {
        if branches.is_empty()
            || branches.len() > BRANCHES
            || self.depth >= DEPTH / 4
            || !is_usual(branches)
            || flow.cols.sorts_by("$case")
        {
            return false;
        }
        self.depth += 1;
        let done = self.chain_of(branches, flow, at);
        self.depth -= 1;
        done
    }

    /// The work of [`Lowerer::case_chain`], at the depth of the branches.
    #[verus_spec(r =>
        requires
            crate::cql::steps::pending_holds(),
            old(flow).told(old(self).query@, old(self).plans()),
            staged(*old(flow)),
            0 < branches@.len() <= BRANCHES,
            0 < old(self).depth <= DEPTH / 4,
            !flow::ways::columns(old(flow).cols.kept().1).contains("$case"@),
        ensures
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            final(self).plans() == old(self).plans(),
            !r ==> *final(flow) == *old(flow),
            r ==> final(flow).told(final(self).query@, final(self).plans())
                && staged(*final(flow))
                && exists|s: Stage|
                    case_means(old(self).query@, old(flow).cols.layout(), branches@, (old(self).depth - 1) as nat, s, final(flow).cols.layout())
                        && final(flow).may() == #[trigger] behind(old(flow).may(), s),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    fn chain_of(&mut self, branches: &[Pipeline], flow: &mut Flow, at: ByteSpan) -> bool {
        proof_decl! {
            let ghost (plans, query, depth) = (self.plans(), self.query@, self.depth as nat);
            let ghost cols = flow.cols.layout();
            let ghost mut of: Seq<Moves> = Seq::empty();
        }
        let mut reads: Vec<Read> = Vec::with_capacity(branches.len());
        let mut bodies: Vec<&Pipeline> = Vec::with_capacity(branches.len());
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                crate::cql::steps::pending_holds(),
                i <= branches@.len(),
                reads@.len() == i,
                bodies@.len() == i,
                of.len() == i,
                self.plans() == plans,
                plans == old(self).plans(),
                self.query == old(self).query,
                self.query@ == query,
                self.depth == old(self).depth,
                self.depth as nat == depth,
                depth < DEPTH,
                flow.cols.layout() == cols,
                *flow == *old(flow),
                forall|k: int| 0 <= k < i ==> {
                    &&& read_ok(plans, query, cols, depth, branches@[k], (#[trigger] reads@[k]).from as int, reads@[k].test, of[k])
                    &&& *bodies@[k] == branches@[k]
                    &&& of[k].guard == (|q: Asked| true)
                },
            decreases branches@.len() - i,
        ))]
        while i < branches.len() {
            match self.filters_read(&branches[i], &flow.cols) {
                Some(one) => {
                    proof_decl! {
                        let ghost moves = Moves {
                            tests: one.tests@,
                            guard: |q: Asked| true,
                            test: one.says@,
                            to: sets_of(branches@[i as int].steps@, one.from as int, depth),
                        };
                    }
                    proof! {
                        assert(entered(moves) =~= one.says@);
                        of = of.push(moves);
                    }
                    reads.push(one);
                    bodies.push(&branches[i]);
                }
                None => return false,
            }
            i += 1;
        }
        proof! {
            assert forall|k: int| 0 <= k < reads@.len() implies read_ok(plans, query, cols, depth, *bodies@[k], (#[trigger] reads@[k]).from as int, reads@[k].test, of[k]) by {
                let from = reads@[k].from;
                assert(*bodies@[k] == branches@[k]);
            }
        }
        proof_with! { Ghost(of) }
        let done = self.chosen_of(bodies.as_slice(), reads.as_slice(), flow, at);
        if !done {
            return false;
        }
        proof_decl! {
            let ghost read = of.map_values(|one: Moves| read_as(one));
            let ghost statement = statement_of(query, cols, of);
        }
        proof! {
            assert forall|b: int| 0 <= b < branches@.len() implies all_per_event(#[trigger] branches@[b]) by {
                let from = reads@[b].from;
                assert(*bodies@[b] == branches@[b]);
            }
            assert(read.len() == branches@.len());
            assert forall|b: int| 0 <= b < branches@.len() implies pipeline_reads(query, (depth - 1) as nat, cols, branches@[b], #[trigger] read[b]) by {
                let from = reads@[b].from;
                assert(*bodies@[b] == branches@[b]);
                let stages = of[b].tests + set_stages(of[b].to);
                assert(chain_tried(stages, cols));
                assert(read[b] == piped(stages));
            }
            assert(of.map_values(|one: Moves| guarding(query, cols, one.guard)) =~= Seq::new(read.len(), |b: int| always())) by {
                assert forall|b: int| 0 <= b < of.len() implies guarding(query, cols, (#[trigger] of[b]).guard) == always() by {
                    assert(read_ok(plans, query, cols, depth, *bodies@[b], reads@[b].from as int, reads@[b].test, of[b]));
                    assert(guarding(query, cols, of[b].guard) =~= always());
                }
            }
            assert(statement == branched(query, cols, Seq::new(read.len(), |b: int| always()), read, true));
            assert(depth - 1 < DEPTH);
            assert(case_means(query, cols, branches@, (depth - 1) as nat, statement, flow.cols.layout()));
        }
        true
    }

    /// The nodes of a statement whose branches are read: the filter, the `map` of `$case` and
    /// one `map` for each assignment. `false`, with the flow as it was, where a value is not
    /// read as a value.
    #[verus_spec(r =>
        with Ghost(of): Ghost<Seq<Moves>>
        requires
            crate::cql::steps::pending_holds(),
            old(flow).told(old(self).query@, old(self).plans()),
            staged(*old(flow)),
            0 < bodies@.len() <= BRANCHES,
            reads@.len() == bodies@.len(),
            of.len() == bodies@.len(),
            0 < old(self).depth <= DEPTH / 4,
            !flow::ways::columns(old(flow).cols.kept().1).contains("$case"@),
            forall|k: int| 0 <= k < bodies@.len() ==> read_ok(old(self).plans(), old(self).query@, old(flow).cols.layout(), old(self).depth as nat,
                *bodies@[k], (#[trigger] reads@[k]).from as int, reads@[k].test, of[k]),
        ensures
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            final(self).plans() == old(self).plans(),
            !r ==> *final(flow) == *old(flow),
            r ==> {
                &&& final(flow).told(final(self).query@, final(self).plans())
                &&& staged(*final(flow))
                &&& final(flow).may() == behind(old(flow).may(), statement_of(old(self).query@, old(flow).cols.layout(), of))
                &&& forall|k: int| 0 <= k < bodies@.len() ==> {
                    &&& all_per_event(*#[trigger] bodies@[k])
                    &&& reads_chain(step_means(old(self).query@, old(self).depth as nat), old(flow).cols.layout(), bodies@[k].steps@,
                        of[k].tests + set_stages(of[k].to), old(flow).cols.layout())
                    &&& (of[k].tests + set_stages(of[k].to)).len() > 0
                }
            },
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    #[expect(clippy::too_many_lines, reason = "much of it is the proof")]
    fn chosen_of(
        &mut self,
        bodies: &[&Pipeline],
        reads: &[Read],
        flow: &mut Flow,
        at: ByteSpan,
    ) -> bool {
        proof_decl! {
            let ghost (plans, query, depth) = (self.plans(), self.query@, self.depth as nat);
            let ghost cols = flow.cols.layout();
            let ghost kept = flow.cols.kept();
            let ghost was = flow.said@;
        }
        let mut made = {
            proof_with! { Ghost(was) }
            Flow::new(flow.plan.again())
        };
        made.cols = flow.cols.clone();
        made.aggregated = flow.aggregated;
        proof! {
            assert forall|k: int| 0 <= k < reads@.len() implies true_there(plans, query, cols, (#[trigger] reads@[k]).test, entered(of[k])) by {}
            assert(made.shape(query) == flow.shape(query));
        }
        proof_with! { Ghost(of) }
        self.number_rows(&mut made, reads, at);
        proof_decl! {
            let ghost (start, s) = choose|start: formal::Json, s: Shape| #[trigger] numbered(start, s, made.plan.formal(), plans, query, cols, of, was, kept);
            let ghost mut done: Seq<Sets> = none_done(of);
        }
        let mut k = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                crate::cql::steps::pending_holds(),
                k <= bodies@.len(),
                bodies@.len() <= BRANCHES,
                reads@.len() == bodies@.len(),
                of.len() == bodies@.len(),
                done.len() == of.len(),
                self.plans() == plans,
                plans == old(self).plans(),
                self.query == old(self).query,
                self.query@ == query,
                self.depth == old(self).depth,
                self.depth as nat == depth,
                depth < DEPTH,
                *flow == *old(flow),
                turns_from(made.plan.formal(), start, plans, going(query, cols, of, made.cols.layout(), done)),
                made.cols.layout().elements == cols.elements,
                made.cols.kept().1 == kept.1,
                forall|n: Text| #[trigger] made.cols.kept().0.contains(n) ==> kept.0.contains(n)
                    && (forall|b: int, a: int| 0 <= b < k && 0 <= a < of[b].to.len() ==> (#[trigger] of[b].to[a]).0 != n),
                forall|b: int| 0 <= b < reads@.len() ==> read_ok(plans, query, cols, depth, *bodies@[b], (#[trigger] reads@[b]).from as int, reads@[b].test, of[b]),
                forall|b: int| 0 <= b < k ==> #[trigger] done[b] == of[b].to,
                forall|b: int| k <= b < of.len() ==> #[trigger] done[b] == Sets::empty(),
                forall|b: int, n: int| 0 <= b < k && reads@[b].from <= n < bodies@[b].steps@.len() ==> assign_read(#[trigger] bodies@[b].steps@[n], depth),
            decreases bodies@.len() - k,
        ))]
        while k < bodies.len() {
            let steps = bodies[k].steps.as_slice();
            let from = reads[k].from;
            proof! {
                assert(read_ok(plans, query, cols, depth, *bodies@[k as int], reads@[k as int].from as int, reads@[k as int].test, of[k as int]));
                assert(done[k as int] == Sets::empty());
                assert(of[k as int].to.take(0) =~= Sets::empty());
            }
            let mut n = from;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    crate::cql::steps::pending_holds(),
                    k < bodies@.len(),
                    bodies@.len() <= BRANCHES,
                    from <= n <= steps@.len(),
                    steps@ == bodies@[k as int].steps@,
                    from == reads@[k as int].from,
                    reads@.len() == bodies@.len(),
                    of.len() == bodies@.len(),
                    done.len() == of.len(),
                    of[k as int].to == sets_of(steps@, from as int, depth),
                    done[k as int] == of[k as int].to.take(n - from),
                    self.plans() == plans,
                    plans == old(self).plans(),
                    self.query == old(self).query,
                    self.query@ == query,
                    self.depth == old(self).depth,
                    self.depth as nat == depth,
                    depth < DEPTH,
                    *flow == *old(flow),
                    turns_from(made.plan.formal(), start, plans, going(query, cols, of, made.cols.layout(), done)),
                    made.cols.layout().elements == cols.elements,
                    made.cols.kept().1 == kept.1,
                    forall|m: Text| #[trigger] made.cols.kept().0.contains(m) ==> kept.0.contains(m)
                        && (forall|b: int, a: int| 0 <= b < k && 0 <= a < of[b].to.len() ==> (#[trigger] of[b].to[a]).0 != m)
                        && (forall|a: int| 0 <= a < n - from ==> (#[trigger] of[k as int].to[a]).0 != m),
                    forall|b: int| 0 <= b < k ==> #[trigger] done[b] == of[b].to,
                    forall|b: int| k < b < of.len() ==> #[trigger] done[b] == Sets::empty(),
                    forall|b: int, m: int| 0 <= b < k && reads@[b].from <= m < bodies@[b].steps@.len() ==> assign_read(#[trigger] bodies@[b].steps@[m], depth),
                    forall|m: int| from <= m < n ==> assign_read(#[trigger] steps@[m], depth),
                decreases steps@.len() - n,
            ))]
            while n < steps.len() {
                proof! {
                    assert(of[k as int].to[n - from] == assigned(steps@[n as int], depth));
                }
                proof_with! { Ghost(start), Ghost(cols), Ghost(of), Ghost(done) }
                let read = self.assign_branch(&mut made, &steps[n], k, steps[n].at);
                if !read {
                    return false;
                }
                proof! {
                    assert(of[k as int].to.take(n - from + 1) =~= of[k as int].to.take(n - from).push(of[k as int].to[n - from]));
                    done = done.update(k as int, done[k as int].push(assigned(steps@[n as int], depth)));
                }
                n += 1;
            }
            proof! { assert(of[k as int].to.take(n - from) =~= of[k as int].to); }
            k += 1;
        }
        proof! {
            let t = made.shape(query);
            assert(done =~= of.map_values(|one: Moves| one.to));
            assert forall|b: int| 0 <= b < of.len() implies gives_for(query, cols, (#[trigger] of[b]).tests, of[b].test, unchanged(), |g: Ground| true) by {
                assert(read_ok(plans, query, cols, depth, *bodies@[b], reads@[b].from as int, reads@[b].test, of[b]));
            }
            assert forall|b: int| 0 <= b < of.len() implies opens(#[trigger] of[b]) by {
                assert(read_ok(plans, query, cols, depth, *bodies@[b], reads@[b].from as int, reads@[b].test, of[b]));
                lemma_opens(plans, query, cols, depth, *bodies@[b], reads@[b].from as int, reads@[b].test, of[b]);
            }
            lemma_by_keys(kept.1, false);
            lemma_chosen_flows(made.plan.formal(), start, plans, s, t, was, of, kept.1, kept.0, made.cols.kept().0);
        }
        *flow = made;
        proof! {
            let statement = statement_of(query, cols, of);
            flow.said@ = behind(was, statement);
            lemma_behind_closed(was, statement);
            assert forall|b: int| 0 <= b < bodies@.len() implies {
                &&& all_per_event(*#[trigger] bodies@[b])
                &&& reads_chain(step_means(query, depth), cols, bodies@[b].steps@, of[b].tests + set_stages(of[b].to), cols)
                &&& (of[b].tests + set_stages(of[b].to)).len() > 0
            } by {
                assert(read_ok(plans, query, cols, depth, *bodies@[b], reads@[b].from as int, reads@[b].test, of[b]));
                let steps = bodies@[b].steps@;
                let from = reads@[b].from as int;
                lemma_branch_reads(query, cols, depth, steps, from, of[b].tests, steps.len() - from);
                assert(steps.take(from + (steps.len() - from)) =~= steps);
                assert(of[b].to.take(steps.len() - from) =~= of[b].to);
                assert forall|m: int| 0 <= m < steps.len() implies per_event(#[trigger] steps[m]) by {
                    if m >= from {
                        assert(assign_read(bodies@[b].steps@[m], depth));
                    }
                }
            }
            assert(flow.may() == behind(old(flow).may(), statement));
            assert(staged(*flow));
            assert(flow.told(query, plans));
        }
        true
    }

    /// `match { }` of branches with a guard or none, filters and then assignments: a branch is
    /// taken where its guard is met and its filters keep the event. Whether the statement is
    /// one of it; where it is not, the flow is as it was.
    #[verus_spec(r =>
        requires
            crate::cql::steps::pending_holds(),
            old(flow).told(old(self).query@, old(self).plans()),
            staged(*old(flow)),
        ensures
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            final(self).plans() == old(self).plans(),
            !r ==> *final(flow) == *old(flow),
            r ==> final(flow).told(final(self).query@, final(self).plans())
                && staged(*final(flow))
                && exists|s: Stage|
                    match_means(old(self).query@, old(flow).cols.layout(), *field, branches@, old(self).depth as nat, s, final(flow).cols.layout())
                        && final(flow).may() == #[trigger] behind(old(flow).may(), s),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    #[expect(clippy::too_many_lines, reason = "much of it is the proof")]
    pub(super) fn match_chain(
        &mut self,
        field: &Arg,
        branches: &[Matched],
        flow: &mut Flow,
        at: ByteSpan,
    ) -> bool {
        if branches.is_empty()
            || branches.len() > BRANCHES
            || self.depth >= DEPTH / 4
            || flow.cols.sorts_by("$case")
        {
            return false;
        }
        // No page says what a name in backticks inside a text is.
        let Some(name) = text_written(field) else {
            return false;
        };
        if is_ticked(name.as_str()) {
            return false;
        }
        proof_decl! {
            let ghost (plans, query, depth) = (self.plans(), self.query@, self.depth as nat);
            let ghost cols = flow.cols.layout();
            let ghost mut of: Seq<Moves> = Seq::empty();
        }
        proof! { assert(name_in(*field) == Some(name@)); }
        let mut reads: Vec<Read> = Vec::with_capacity(branches.len());
        let mut bodies: Vec<&Pipeline> = Vec::with_capacity(branches.len());
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                crate::cql::steps::pending_holds(),
                i <= branches@.len(),
                reads@.len() == i,
                bodies@.len() == i,
                of.len() == i,
                name_in(*field) == Some(name@),
                self.plans() == plans,
                plans == old(self).plans(),
                self.query == old(self).query,
                self.query@ == query,
                self.depth == old(self).depth,
                self.depth as nat == depth,
                depth < DEPTH / 4,
                flow.cols.layout() == cols,
                *flow == *old(flow),
                forall|k: int| 0 <= k < i ==> {
                    &&& read_ok(plans, query, cols, depth + 1, branches@[k].body, (#[trigger] reads@[k]).from as int, reads@[k].test, of[k])
                    &&& *bodies@[k] == branches@[k].body
                    &&& guard_test(query, name@, *field, branches@[k].guard, branches@[k].at, depth) == Some(of[k].guard)
                },
            decreases branches@.len() - i,
        ))]
        while i < branches.len() {
            let branch = &branches[i];
            if !is_usual_branch(&branch.body) {
                return false;
            }
            let Some(guard) =
                self.usual_guard(&branch.guard, name.as_str(), field, &flow.cols, branch.at)
            else {
                return false;
            };
            self.depth += 1;
            let read = self.filters_read(&branch.body, &flow.cols);
            self.depth -= 1;
            let Some(Read {
                test,
                from,
                at: place,
                #[cfg(verus_keep_ghost_body)]
                tests,
                #[cfg(verus_keep_ghost_body)]
                says,
            }) = read
            else {
                return false;
            };
            proof_decl! {
                let ghost said = guard_test(query, name@, *field, branches@[i as int].guard, branches@[i as int].at, depth)->0;
                let ghost kept = Arm { guard: everything(), test: says@, to: Seq::empty(), stages: tests@ };
                let ghost moves = Moves {
                    tests: tests@,
                    guard: said,
                    test: says@,
                    to: sets_of(branches@[i as int].body.steps@, from as int, depth + 1),
                };
            }
            proof! { assert(whole(kept) =~= says@); }
            proof_with! { Ghost(cols), Ghost(said), Ghost(kept) }
            let test = self.branch_test(guard, test, branch.at);
            proof! {
                assert(entered(moves) =~= whole(Arm { guard: said, ..kept }));
                of = of.push(moves);
            }
            proof_with! { tests: Ghost(tests@), says: Ghost(says@) }
            let one = Read {
                test,
                from,
                at: place,
            };
            reads.push(one);
            bodies.push(&branch.body);
            i += 1;
        }
        proof! {
            assert forall|k: int| 0 <= k < reads@.len() implies read_ok(plans, query, cols, depth + 1, *bodies@[k], (#[trigger] reads@[k]).from as int, reads@[k].test, of[k]) by {
                let from = reads@[k].from;
                assert(*bodies@[k] == branches@[k].body);
            }
        }
        self.depth += 1;
        proof_with! { Ghost(of) }
        let done = self.chosen_of(bodies.as_slice(), reads.as_slice(), flow, at);
        self.depth -= 1;
        if !done {
            return false;
        }
        proof_decl! {
            let ghost read = of.map_values(|one: Moves| read_as(one));
            let ghost statement = statement_of(query, cols, of);
        }
        proof! {
            let guards = match_guards(query, cols, *field, branches@, depth);
            assert(read.len() == branches@.len());
            assert forall|k: int| 0 <= k < branches@.len() implies {
                &&& all_per_event((#[trigger] branches@[k]).body)
                &&& guard_test(query, name@, *field, branches@[k].guard, branches@[k].at, depth) is Some
            } by {
                let from = reads@[k].from;
                assert(*bodies@[k] == branches@[k].body);
            }
            assert forall|k: int| 0 <= k < branches@.len() implies pipeline_reads(query, depth, cols, branches@[k].body, #[trigger] read[k]) by {
                let from = reads@[k].from;
                assert(*bodies@[k] == branches@[k].body);
                let stages = of[k].tests + set_stages(of[k].to);
                assert(chain_tried(stages, cols));
                assert(read[k] == piped(stages));
            }
            assert(of.map_values(|one: Moves| guarding(query, cols, one.guard)) =~= guards) by {
                assert forall|k: int| 0 <= k < of.len() implies guarding(query, cols, (#[trigger] of[k]).guard) == guards[k] by {
                    let from = reads@[k].from;
                    assert(*bodies@[k] == branches@[k].body);
                }
            }
            assert(statement == branched(query, cols, guards, read, true));
            assert(match_means(query, cols, *field, branches@, depth, statement, flow.cols.layout()));
        }
        true
    }
}
