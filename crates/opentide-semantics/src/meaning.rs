//! What a term, a predicate and a plan mean (specs/mir.md, "Meaning"): the
//! recursion that gives each node of `nodes.rs` and `sequence.rs`, and each
//! function and test, the values it works on.

use vstd::prelude::*;

use crate::aggregate::AggregateOf;
use crate::env::*;
#[cfg(verus_keep_ghost)]
use crate::function::call;
use crate::keys::*;
use crate::module::*;
use crate::nodes;
#[cfg(verus_keep_ghost)]
use crate::sequence::sequence;
use crate::sequence::{SequenceOf, StepOf};
#[cfg(verus_keep_ghost)]
use crate::test::test;
use crate::truth::Truth;
#[cfg(verus_keep_ghost)]
use crate::truth::{all, any, not, settle};
use crate::value::*;
use crate::words::*;

verus! {

/// What stays the same during a run.
pub ghost struct World {
    /// The module.
    pub module: Module,
    /// The environment.
    pub env: Env,
    /// The run.
    pub run: Run,
    /// How many `ref`s may still be followed. No plan of a well-formed module
    /// refers to itself, so as many as there are plans are enough.
    pub left: nat,
}

impl World {
    /// Behind one `ref` more.
    pub open spec fn deeper(self) -> World {
        World { left: (self.left - 1) as nat, ..self }
    }
}

/// A time that may not be there.
pub open spec fn time_or_missing(at: Option<int>) -> Value {
    match at {
        Some(at) => Value::Time(at),
        None => Value::Missing,
    }
}

/// "`{\"row\": true}` is the whole row", without the module's own columns and
/// those that are `missing`.
pub open spec fn visible(row: Record) -> Record {
    row.filter(|c: (Text, Value)| !own(c.0) && !(c.1 is Missing))
}

/// The values of some columns, each as it is.
pub open spec fn each_value(of: Record) -> Seq<Value> {
    Seq::new(of.len(), |i: int| of[i].1)
}

/// What a box answers, failing only as its signature says.
#[verifier::opaque_outside_module]
pub open spec fn reply(e: Env, ask: Ask) -> Reply {
    match ((e.boxes)(ask), ask.call.on_failure) {
        (Reply::Fails(_), Some(how)) => Reply::Fails(how),
        (reply, _) => reply,
    }
}

/// The value of a term.
#[verifier::opaque_outside_module]
pub open spec fn term(w: World, x: Term, at: Scope) -> Fate<Value>
    decreases w.left, x,
{
    match x {
        // "The row's value."
        Term::Field(name, of) => {
            let row = match of {
                None => at.row,
                Some(side) => if at.of.contains_key(side) {
                    at.of[side]
                } else {
                    Seq::empty()
                },
            };
            Ok(one(column(Value::Map(row), name)))
        },
        // "The value of the same column as the row has it."
        Term::Held(name, of) => {
            let row = match of {
                None => at.row,
                Some(side) => if at.of.contains_key(side) {
                    at.of[side]
                } else {
                    Seq::empty()
                },
            };
            Ok(column(Value::Map(row), name))
        },
        Term::Const(v) => Ok(v),
        Term::Call(f, args, each_element) => {
            let values = each(
                args.len(),
                |i: int|
                    if 0 <= i < args.len() {
                        term(w, args[i], at.part(i as nat))
                    } else {
                        Ok(Value::Missing)
                    },
            );
            let own = at.part(args.len());
            let inner = |i: int, v: Value|
                match f {
                    Function::ListMap { name, make } => term(
                        w,
                        *make,
                        own.element(i as nat, name, v),
                    ),
                    Function::ListFilter { name, condition } => match pred(
                        w,
                        *condition,
                        own.element(i as nat, name, v),
                    ) {
                        Ok(t) => Ok(Value::Bool(t is True)),
                        Err(stop) => Err(stop),
                    },
                    Function::Bin { origin: Some(origin), .. } => term(w, *origin, own),
                    _ => Ok(Value::Missing),
                };
            match values {
                Ok(values) => call(w.env, f, values, each_element, inner),
                // The point a `bin` counts from stands beside its value.
                Err(Stop::Row) => match f {
                    Function::Bin { origin: Some(origin), .. } => match term(w, *origin, own) {
                        Err(stop) => Err(stop),
                        Ok(_) => Err(Stop::Row),
                    },
                    _ => Err(Stop::Row),
                },
                Err(stop) => Err(stop),
            }
        },
        // "The first t whose p is true; without `else`, `missing`."
        Term::Choose(cases, otherwise) => match first_case(w, cases, at, 0) {
            Err(stop) => Err(stop),
            Ok(Some(v)) => Ok(v),
            Ok(None) => match otherwise {
                Some(x) => term(w, *x, at.part(cases.len())),
                None => Ok(Value::Missing),
            },
        },
        // "`true`, `false`, or `missing` when p is unknown."
        Term::Bool(p) => match pred(w, *p, at) {
            Err(stop) => Err(stop),
            Ok(Truth::True) => Ok(Value::Bool(true)),
            Ok(Truth::False) => Ok(Value::Bool(false)),
            Ok(Truth::Unknown) => Ok(Value::Missing),
        },
        // "c of the plan's row; `missing` when it has none; the engine's pick
        // when it has several."
        Term::Scalar(plan, name, params) => match set(Seq::empty(), sets(w, params), at.part(0)) {
            Err(stop) => Err(stop),
            Ok(given) => match table(
                w,
                *plan,
                Scope { row: Seq::empty(), ..at.part(1).given(given) },
            ) {
                Err(stop) => Err(stop),
                Ok(rows) => Ok(
                    if rows.len() == 0 {
                        Value::Missing
                    } else {
                        one(
                            column(
                                Value::Map(
                                    shuffled(w.env, at.site.at(Crumb::Part(2)), rows)[0].row,
                                ),
                                name,
                            ),
                        )
                    },
                ),
            },
        },
        Term::Now => Ok(Value::Time(w.run.now)),
        Term::Start => Ok(time_or_missing(w.run.start)),
        Term::End => Ok(time_or_missing(w.run.end)),
        Term::Param(name) => Ok(
            if at.params.contains_key(name) {
                at.params[name]
            } else {
                Value::Missing
            },
        ),
        Term::Element(name) => Ok(
            if at.elements.contains_key(name) {
                at.elements[name]
            } else {
                Value::Missing
            },
        ),
        // "A list of every value in the row's columns, those inside maps and
        // lists included, and those of `$` columns not."
        Term::Row => Ok(
            Value::List(leaves(Value::Map(at.row.filter(|c: (Text, Value)| !own(c.0))))),
        ),
        // "A list with the value of each of the row's columns as the row has
        // it. A column that is `missing` has no element, nor has one of `$`."
        Term::Columns => Ok(Value::List(each_value(visible(at.row)))),
        Term::Opaque(ask) => match arguments(w, ask.args, at) {
            Err(stop) => Err(stop),
            Ok(args) => match reply(
                w.env,
                Ask { call: ask, args, inputs: Seq::empty(), site: at.site },
            ) {
                Reply::Gives(v) => Ok(v),
                Reply::Fails(OnFailure::Missing) => Ok(Value::Missing),
                Reply::Fails(OnFailure::Drop) => Err(Stop::Row),
                Reply::Fails(OnFailure::Fail) => Err(Stop::Run),
            },
        },
        Term::Open(open) => match open.candidates {
            None => Ok((w.env.opened)(open.id).value),
            Some(of) => {
                let nth = candidate(w.env, open);
                if 0 <= nth < of.len() {
                    term(w, of[nth], at)
                } else {
                    Ok(Value::Missing)
                }
            },
        },
    }
}

/// The value of the first case, from the one at `i`, whose predicate is true.
#[verifier::opaque_outside_module]
pub open spec fn first_case(w: World, cases: Seq<(Predicate, Term)>, at: Scope, i: nat) -> Fate<
    Option<Value>,
>
    decreases w.left, cases, cases.len() - i,
{
    if i >= cases.len() {
        Ok(None)
    } else {
        match pred(w, cases[i as int].0, at.part(i)) {
            Err(stop) => Err(stop),
            Ok(Truth::True) => match term(w, cases[i as int].1, at.part(i)) {
                Err(stop) => Err(stop),
                Ok(v) => Ok(Some(v)),
            },
            Ok(_) => first_case(w, cases, at, i + 1),
        }
    }
}

/// The values of a box's arguments.
#[verifier::opaque_outside_module]
pub open spec fn arguments(w: World, args: Seq<Argument>, at: Scope) -> Fate<Seq<Value>>
    decreases w.left, args,
{
    each(
        args.len(),
        |i: int|
            if 0 <= i < args.len() {
                match args[i] {
                    Argument::Row => Ok(Value::Map(visible(at.row))),
                    Argument::Term(_, x) => term(w, x, at.part(i as nat)),
                }
            } else {
                Ok(Value::Missing)
            },
    )
}

/// The value of a predicate.
#[verifier::opaque_outside_module]
pub open spec fn pred(w: World, p: Predicate, at: Scope) -> Fate<Truth>
    decreases w.left, p,
{
    match p {
        Predicate::All(of) => match preds(w, of, at) {
            Ok(said) => Ok(all(said)),
            Err(stop) => Err(stop),
        },
        Predicate::Any(of) => match preds(w, of, at) {
            Ok(said) => Ok(any(said)),
            Err(stop) => Err(stop),
        },
        Predicate::Not(p) => match pred(w, *p, at) {
            Ok(t) => Ok(not(t)),
            Err(stop) => Err(stop),
        },
        Predicate::Settle(p) => match pred(w, *p, at) {
            Ok(t) => Ok(settle(t)),
            Err(stop) => Err(stop),
        },
        Predicate::Lit(t) => Ok(t),
        // "False when t is `missing`, else true; never unknown. `\"\"` is
        // present. `[]` is not, unless `\"empty_list\": true`."
        Predicate::Present(x, empty_list) => match term(w, x, at) {
            Err(stop) => Err(stop),
            Ok(v) => Ok(
                if v is Missing || (v == Value::List(Seq::empty()) && !taken(w.env, empty_list)) {
                    Truth::False
                } else {
                    Truth::True
                },
            ),
        },
        // "A boolean term's value; `missing` is unknown."
        Predicate::Truth(x) => match term(w, x, at) {
            Err(stop) => Err(stop),
            Ok(v) => Ok(
                match one(v) {
                    Value::Bool(true) => Truth::True,
                    Value::Bool(false) => Truth::False,
                    _ => Truth::Unknown,
                },
            ),
        },
        Predicate::Some(x, name, p) => match over_elements(
            term(w, x, at.part(0)),
            name,
            |at: Scope| pred(w, *p, at),
            at,
        ) {
            Err(stop) => Err(stop),
            Ok(None) => Ok(Truth::Unknown),
            Ok(Some(said)) => Ok(any(said)),
        },
        Predicate::Every(x, name, p) => match over_elements(
            term(w, x, at.part(0)),
            name,
            |at: Scope| pred(w, *p, at),
            at,
        ) {
            Err(stop) => Err(stop),
            Ok(None) => Ok(Truth::Unknown),
            Ok(Some(said)) => Ok(all(said)),
        },
        Predicate::Test(p) => match both(
            term(w, p.test, at.part(0)),
            terms(w, p.values, at.part(1)),
        ) {
            Err(stop) => Err(stop),
            Ok((v, values)) => Ok(test(w.env, w.module.tokenizers, p, v, values)),
        },
        Predicate::Open(open) => match open.candidates {
            None => Ok(
                match (w.env.opened)(open.id).value {
                    Value::Bool(true) => Truth::True,
                    Value::Bool(false) => Truth::False,
                    _ => Truth::Unknown,
                },
            ),
            Some(of) => {
                let nth = candidate(w.env, open);
                if 0 <= nth < of.len() {
                    pred(w, of[nth], at)
                } else {
                    Ok(Truth::Unknown)
                }
            },
        },
    }
}

/// What a predicate says of each element of a list; `None` when there is no
/// list: "`missing` is unknown".
#[verifier::opaque_outside_module]
pub open spec fn over_elements(v: Fate<Value>, name: Text, p: Says, at: Scope) -> Fate<
    Option<Seq<Truth>>,
> {
    match v {
        Err(stop) => Err(stop),
        Ok(Value::Missing) => Ok(None),
        Ok(v) => match each(
            listed(v).len(),
            |i: int| p(at.part(1).element(i as nat, name, listed(v)[i])),
        ) {
            Err(stop) => Err(stop),
            Ok(said) => Ok(Some(said)),
        },
    }
}

/// The values of some predicates.
#[verifier::opaque_outside_module]
pub open spec fn preds(w: World, of: Seq<Predicate>, at: Scope) -> Fate<Seq<Truth>>
    decreases w.left, of,
{
    each(
        of.len(),
        |i: int|
            if 0 <= i < of.len() {
                pred(w, of[i], at.part(i as nat))
            } else {
                Ok(Truth::Unknown)
            },
    )
}

/// The values of some terms.
#[verifier::opaque_outside_module]
pub open spec fn terms(w: World, of: Seq<Term>, at: Scope) -> Fate<Seq<Value>>
    decreases w.left, of,
{
    each(
        of.len(),
        |i: int|
            if 0 <= i < of.len() {
                term(w, of[i], at.part(i as nat))
            } else {
                Ok(Value::Missing)
            },
    )
}

/// Terms by what they read.
#[verifier::opaque_outside_module]
pub open spec fn reads(w: World, of: Seq<Term>) -> Seq<Reads>
    decreases w.left, of,
{
    Seq::new(
        of.len(),
        |i: int|
            |at: Scope|
                if 0 <= i < of.len() {
                    term(w, of[i], at)
                } else {
                    Ok(Value::Missing)
                },
    )
}

/// Columns and their terms, by what these read.
#[verifier::opaque_outside_module]
pub open spec fn sets(w: World, of: Seq<(Text, Term)>) -> Sets
    decreases w.left, of,
{
    Seq::new(
        of.len(),
        |i: int|
            (
                of[i].0,
                |at: Scope|
                    if 0 <= i < of.len() {
                        term(w, of[i].1, at)
                    } else {
                        Ok(Value::Missing)
                    },
            ),
    )
}

/// A predicate that may be left out, by what it reads.
#[verifier::opaque_outside_module]
pub open spec fn says(w: World, p: Option<Predicate>) -> Option<Says>
    decreases w.left, p,
{
    match p {
        Some(p) => Some(|at: Scope| pred(w, p, at)),
        None => None,
    }
}

/// An order's parts, by what they read.
#[verifier::opaque_outside_module]
pub open spec fn by(w: World, order: Seq<OrderKey>) -> Seq<By>
    decreases w.left, order,
{
    Seq::new(
        order.len(),
        |i: int|
            By {
                term: |at: Scope|
                    if 0 <= i < order.len() {
                        term(w, order[i].by, at)
                    } else {
                        Ok(Value::Missing)
                    },
                dir: taken(w.env, order[i].dir),
                missing: taken(w.env, order[i].missing),
            },
    )
}

/// The order written, or the candidate picked.
#[verifier::opaque_outside_module]
pub open spec fn ordering(w: World, order: Choice<Seq<OrderKey>>) -> Seq<By>
    decreases w.left, order,
{
    match order {
        Choice::Set(order) => by(w, order),
        Choice::Open(open) => match open.candidates {
            Some(of) => {
                let nth = candidate(w.env, open);
                if 0 <= nth < of.len() {
                    by(w, of[nth])
                } else {
                    Seq::empty()
                }
            },
            None => seq![
                By {
                    term: |at: Scope| Ok((w.env.orders)(open.id, at.row)),
                    dir: Dir::Asc,
                    missing: Place::First,
                },
            ],
        },
    }
}

/// `missing_key`, which is written wherever there is a key.
#[verifier::opaque_outside_module]
pub open spec fn missing_key(w: World, c: Option<Choice<MissingKey>>) -> MissingKey {
    match c {
        Some(c) => taken(w.env, c),
        None => MissingKey::Same,
    }
}

/// Keys, by what they read.
#[verifier::opaque_outside_module]
pub open spec fn keyed(w: World, k: Keyed) -> KeyedBy
    decreases w.left, k,
{
    KeyedBy {
        terms: reads(w, k.terms),
        missing: missing_key(w, k.missing),
        list: taken(w.env, k.list),
    }
}

/// Aggregates, by what they read.
#[verifier::opaque_outside_module]
pub open spec fn aggs(w: World, of: Seq<Aggregate>) -> Seq<AggregateOf>
    decreases w.left, of,
{
    Seq::new(
        of.len(),
        |i: int|
            if 0 <= i < of.len() {
                agg(w, of[i])
            } else {
                arbitrary()
            },
    )
}

/// An aggregate, by what it reads.
#[verifier::opaque_outside_module]
pub open spec fn agg(w: World, a: Aggregate) -> AggregateOf
    decreases w.left, a,
{
    AggregateOf {
        agg: a,
        of: match a.of {
            Some(x) => Some(|at: Scope| term(w, x, at)),
            None => None,
        },
        condition: says(w, a.condition),
        order: match a.order {
            Some(order) => Some(ordering(w, order)),
            None => None,
        },
    }
}

/// A frame, by what it reads.
#[verifier::opaque_outside_module]
pub open spec fn frame(w: World, f: Frame) -> nodes::FrameOf
    decreases w.left, f,
{
    match f {
        Frame::All => nodes::FrameOf { rows: (None, None), span: None },
        Frame::Rows(from, to) => nodes::FrameOf { rows: (from, to), span: None },
        Frame::Span { from, to, of, edges, rows } => nodes::FrameOf {
            rows: match rows {
                Some(rows) => rows,
                None => (None, None),
            },
            span: Some((|at: Scope| term(w, of, at), from, to, taken(w.env, edges))),
        },
    }
}

/// The table of a source: "a window other than `run` replaces the rule's".
#[verifier::opaque_outside_module]
pub open spec fn reached(
    w: World,
    names: Seq<Text>,
    clock: Choice<Clock>,
    reach: Reach,
    at: Scope,
) -> Fate<Table>
    decreases w.left, reach,
{
    let clock = taken(w.env, clock);
    match reach {
        Reach::Run => Ok(
            nodes::source(
                w.run.events,
                names,
                clock,
                time_or_missing(w.run.start),
                time_or_missing(w.run.end),
                w.run.edges,
            ),
        ),
        Reach::All => Ok(
            nodes::source(
                w.run.events,
                names,
                clock,
                Value::Missing,
                Value::Missing,
                Edges::RightOpen,
            ),
        ),
        // "From included, to excluded."
        Reach::Between(from, to) => match both(term(w, from, at.part(0)), term(w, to, at.part(1))) {
            Err(stop) => Err(stop),
            Ok((from, to)) => Ok(
                nodes::source(w.run.events, names, clock, from, to, Edges::RightOpen),
            ),
        },
    }
}

/// The tables of some plans.
#[verifier::opaque_outside_module]
pub open spec fn tables(w: World, of: Seq<Plan>, at: Scope) -> Fate<Seq<Table>>
    decreases w.left, of,
{
    each(
        of.len(),
        |i: int|
            if 0 <= i < of.len() {
                table(w, of[i], at.part(i as nat))
            } else {
                Ok(Seq::empty())
            },
    )
}

/// The steps of a sequence, by what they read.
#[verifier::opaque_outside_module]
pub open spec fn steps(w: World, of: Seq<Step>, at: Scope) -> Fate<Seq<StepOf>>
    decreases w.left, of,
{
    each(
        of.len(),
        |i: int|
            if 0 <= i < of.len() {
                step(w, of[i], at.part(i as nat))
            } else {
                Err(Stop::Run)
            },
    )
}

/// A step, by what it reads.
#[verifier::opaque_outside_module]
pub open spec fn step(w: World, s: Step, at: Scope) -> Fate<StepOf>
    decreases w.left, s,
{
    match table(w, *s.input, at) {
        Err(stop) => Err(stop),
        Ok(rows) => Ok(
            StepOf {
                name: s.name,
                table: rows,
                by: reads(w, s.by),
                condition: says(w, s.condition),
                within: match s.within {
                    Some(within) => Some(Value::Duration(taken(w.env, within))),
                    None => None,
                },
                edge: taken_if(w.env, s.edge),
                forbid: s.forbid,
                ties: taken_if(w.env, s.ties),
            },
        ),
    }
}

/// How many steps one stands for: "`times` (1 by default, and never less)",
/// so an environment that names 0, which `times` does not take, names nothing.
pub open spec fn often(e: Env, times: Choice<nat>) -> nat {
    let n = taken(e, times);
    if n > 0 {
        n
    } else {
        1
    }
}

/// A sequence, its options taken, over what its steps, its `order` and its
/// `until` are.
#[verifier::opaque]
pub open spec fn sequence_of(
    e: Env,
    p: Plan,
    steps: Seq<StepOf>,
    order: Seq<By>,
    until: Option<(Table, Seq<Reads>, Edges)>,
    missing: MissingKey,
) -> SequenceOf {
    match p {
        Plan::Sequence {
            steps: of,
            in_order,
            reuse,
            ties,
            within,
            edge,
            settled,
            pick,
            list,
            ..
        } => SequenceOf {
            steps,
            times: of.map_values(|s: Step| often(e, s.times)),
            order,
            in_order: taken(e, in_order),
            reuse: taken(e, reuse),
            ties: taken(e, ties),
            within: match within {
                Some(within) => Some(Value::Duration(taken(e, within))),
                None => None,
            },
            edge: taken_if(e, edge),
            until,
            settled: taken_if(e, settled) == Some(true),
            pick: taken(e, pick),
            missing,
            list: taken(e, list),
        },
        _ => arbitrary(),
    }
}

/// The steps of a scan, by what they read.
#[verifier::opaque_outside_module]
pub open spec fn moves(w: World, of: Seq<(Predicate, Seq<(Text, Term)>)>) -> Seq<(Says, Sets)>
    decreases w.left, of,
{
    Seq::new(
        of.len(),
        |i: int|
            if 0 <= i < of.len() {
                (|at: Scope| pred(w, of[i].0, at), sets(w, of[i].1))
            } else {
                arbitrary()
            },
    )
}

/// The rows of `values`.
#[verifier::opaque_outside_module]
pub open spec fn written(w: World, columns: Seq<Text>, rows: Seq<Seq<Term>>, at: Scope) -> Fate<
    Table,
>
    decreases w.left, rows,
{
    each_row(
        rows.len(),
        |i: int|
            if 0 <= i < rows.len() {
                match terms(w, rows[i], at.part(i as nat)) {
                    Err(stop) => Err(stop),
                    Ok(values) => Ok(
                        nodes::unbacked(
                            seq![
                                over(
                                    Seq::empty(),
                                    Seq::new(columns.len(), |c: int| (columns[c], values[c])),
                                ),
                            ],
                        ),
                    ),
                }
            } else {
                Ok(Seq::empty())
            },
    )
}

/// The columns of an answer; none where it is no map.
pub open spec fn columns_of(v: Value) -> Record {
    match one(v) {
        Value::Map(r) => r,
        _ => Seq::empty(),
    }
}

/// What an answer for a row sets: each column of `sets`, "of which one that the
/// answer lacks is `missing`". Where `sets` is left out, all that it has.
pub open spec fn added(v: Value, names: Option<Seq<Text>>) -> Record {
    match names {
        Some(names) => Seq::new(
            names.len(),
            |i: int| (names[i], value_at(columns_of(v), names[i])),
        ),
        None => columns_of(v),
    }
}

/// Whether a row of one of some tables has a column: a value there that is not
/// `missing`.
pub open spec fn some_row_has(inputs: Seq<Table>, name: Text) -> bool {
    exists|i: int, k: int|
        0 <= i < inputs.len() && 0 <= k < inputs[i].len() && !(#[trigger] value_at(
            inputs[i][k].row,
            name,
        ) is Missing)
}

/// The columns of a row of an answer to all inputs. "An answer's other columns
/// are not in the table, except with `rows: any` those that a row of its inputs
/// has."
pub open spec fn kept_of_answer(v: Value, names: Option<Seq<Text>>, inputs: Seq<Table>) -> Record {
    match names {
        Some(names) => columns_of(v).filter(
            |c: (Text, Value)| names.contains(c.0) || some_row_has(inputs, c.0),
        ),
        None => columns_of(v),
    }
}

/// The rows a box gives from all of its inputs together.
#[verifier::opaque_outside_module]
pub open spec fn said_of_all(says: Reply, names: Option<Seq<Text>>, inputs: Seq<Table>) -> Fate<
    Table,
> {
    match says {
        Reply::Gives(v) => Ok(
            present_rows(v).map_values(
                |r: Value|
                    Tuple {
                        row: kept_of_answer(r, names, inputs),
                        behind: behind(inputs.flatten()),
                    },
            ),
        ),
        Reply::Fails(OnFailure::Fail) => Err(Stop::Run),
        Reply::Fails(_) => Ok(Seq::empty()),
    }
}

/// What a box makes of one row; `may_drop` where it "may drop" one. A call that
/// fails with `missing` leaves the row, with the columns of `sets` `missing`.
#[verifier::opaque_outside_module]
pub open spec fn said_of_one(
    says: Reply,
    may_drop: bool,
    names: Option<Seq<Text>>,
    t: Tuple,
) -> Fate<Table> {
    match says {
        Reply::Gives(Value::Missing) if may_drop => Ok(Seq::empty()),
        Reply::Gives(v) => Ok(seq![Tuple { row: over(t.row, added(v, names)), ..t }]),
        Reply::Fails(OnFailure::Missing) => Ok(
            seq![Tuple { row: over(t.row, added(Value::Missing, names)), ..t }],
        ),
        Reply::Fails(OnFailure::Drop) => Ok(Seq::empty()),
        Reply::Fails(OnFailure::Fail) => Err(Stop::Run),
    }
}

/// A call that fails with `missing` leaves the row with its events, "every
/// column of `sets`" `missing` and every other column as it was.
proof fn lemma_a_failed_call_leaves_missing(may_drop: bool, names: Seq<Text>, t: Tuple, c: Text)
    ensures
        said_of_one(Reply::Fails(OnFailure::Missing), may_drop, Some(names), t) matches Ok(all)
            && all.len() == 1 && all[0].behind == t.behind && value_at(all[0].row, c) == (
        if names.contains(c) {
            Value::Missing
        } else {
            value_at(t.row, c)
        }),
{
    reveal(said_of_one);
    let set = added(Value::Missing, Some(names));
    crate::kept_columns::lemma_over(t.row, set, c);
    lemma_holds_named(set, c);
    crate::demand::lemma_place(set, c);
    assert forall|i: int| 0 <= i < names.len() implies (#[trigger] set[i]).0 == names[i] by {}
    if names.contains(c) {
        let i = choose|i: int| 0 <= i < names.len() && names[i] == c;
        assert(set[i].0 == c);
    }
}

/// A record holds a name exactly when one of its columns has it.
proof fn lemma_holds_named(r: Record, c: Text)
    ensures
        holds(r, c) == exists|i: int| 0 <= i < r.len() && (#[trigger] r[i]).0 == c,
    decreases r.len(),
{
    if r.len() > 0 {
        let rest = r.drop_last();
        lemma_holds_named(rest, c);
        crate::demand::lemma_place(rest, c);
        if holds(rest, c) {
            let i = choose|i: int| 0 <= i < rest.len() && (#[trigger] rest[i]).0 == c;
            assert(r[i] == rest[i]);
        }
        assert forall|i: int| 0 <= i < rest.len() implies #[trigger] r[i] == rest[i] by {}
    }
}

/// The table of a box. "With `rows: each` or `some` it answers row by row: a
/// row keeps its columns and its events and gains `sets`, and `some` may leave
/// rows out", by an answer that is `missing`. "A box's row [has] any of its
/// inputs'" events behind it.
#[verifier::opaque_outside_module]
pub open spec fn answered(
    w: World,
    call: Opaque,
    inputs: Seq<Table>,
    rows: BoxRows,
    names: Option<Seq<Text>>,
    at: Scope,
) -> Fate<Table>
    decreases w.left, call,
{
    if rows is Any || inputs.len() == 0 {
        match arguments(w, call.args, at) {
            Err(stop) => Err(stop),
            Ok(args) => said_of_all(
                reply(w.env, Ask { call, args, inputs, site: at.site }),
                names,
                inputs,
            ),
        }
    } else {
        each_row(
            inputs[0].len(),
            |i: int|
                {
                    let t = inputs[0][i];
                    let here = at.on(i as nat, t.row);
                    match arguments(w, call.args, here) {
                        Err(stop) => Err(stop),
                        Ok(args) => said_of_one(
                            reply(w.env, Ask { call, args, inputs, site: here.site }),
                            rows is Some,
                            names,
                            t,
                        ),
                    }
                },
        )
    }
}

/// The rows of a table a box answers with.
pub open spec fn present_rows(v: Value) -> Seq<Value> {
    listed(v).filter(|r: Value| one(r) is Map)
}

/// "A plan node's table is computed from its inputs' tables."
#[verifier::opaque_outside_module]
pub open spec fn table(w: World, p: Plan, at: Scope) -> Fate<Table>
    decreases w.left, p,
{
    let e = w.env;
    let own = at.part(9);
    match p {
        Plan::Source { names, clock, window } => reached(w, names, clock, window, own),
        Plan::Reference { name, .. } => Ok(
            nodes::unbacked((e.references)(name).map_values(|row: Record| nodes::stored(row))),
        ),
        // "The alerts a named rule raised, as events", of the source
        // `alerts:` and its name.
        Plan::Alerts { rule, clock, window } => reached(
            w,
            seq!["alerts:"@ + rule],
            clock,
            window,
            own,
        ),
        Plan::Values { columns, rows } => written(w, columns, rows, own),
        // "A plan listed in `once` is evaluated once per run, and every `ref`
        // reads that table."
        Plan::Ref { plan } => if w.left == 0 || !w.module.plans.contains_key(plan) {
            Ok(Seq::empty())
        } else if w.module.once.contains(plan) {
            table(
                w.deeper(),
                w.module.plans[plan],
                Scope::empty(Site { run: at.site.run, way: seq![Crumb::Plan(plan)] }),
            )
        } else {
            table(
                w.deeper(),
                w.module.plans[plan],
                Scope { site: at.site.at(Crumb::Plan(plan)), ..at },
            )
        },
        Plan::Filter { input, condition } => match table(w, *input, at.part(0)) {
            Err(stop) => Err(stop),
            Ok(rows) => nodes::filter(rows, |at: Scope| pred(w, condition, at), own),
        },
        Plan::Map { input, set, keep, drop } => match table(w, *input, at.part(0)) {
            Err(stop) => Err(stop),
            Ok(rows) => nodes::map(rows, sets(w, set), keep, drop, own),
        },
        Plan::Expand { input, columns, index, missing, empty, maps } => match table(
            w,
            *input,
            at.part(0),
        ) {
            Err(stop) => Err(stop),
            Ok(rows) => Ok(
                rows.map_values(
                    |t: Tuple|
                        nodes::expanded(
                            t,
                            columns,
                            index,
                            taken(e, missing),
                            taken(e, empty),
                            taken(e, maps),
                        ),
                ).flatten(),
            ),
        },
        Plan::Hop { input, time, size, step, origin, partial, start, end } => match both(
            table(w, *input, at.part(0)),
            match origin {
                Some(origin) => term(w, origin, own.part(0)),
                // "The epoch by default."
                None => Ok(Value::Time(0)),
            },
        ) {
            Err(stop) => Err(stop),
            Ok((rows, origin)) => match one(origin) {
                Value::Time(origin) => nodes::hop(
                    rows,
                    |at: Scope| term(w, time, at),
                    taken(e, size),
                    taken(e, step),
                    origin,
                    taken(e, partial),
                    w.run.times(),
                    (start, end),
                    own.part(1),
                ),
                _ => Ok(Seq::empty()),
            },
        },
        Plan::Union { inputs, tag } => match tables(w, inputs, at) {
            Err(stop) => Err(stop),
            Ok(found) => Ok(nodes::union(found, tag)),
        },
        Plan::Group { input, names, keys, aggs: of, max_groups, past, on_empty } => match table(
            w,
            *input,
            at.part(0),
        ) {
            Err(stop) => Err(stop),
            Ok(rows) => nodes::group(
                e,
                rows,
                names,
                keyed(w, keys),
                aggs(w, of),
                taken_if(e, max_groups),
                taken_if(e, past),
                taken_if(e, on_empty),
                own,
            ),
        },
        Plan::Window {
            input,
            partition,
            order,
            frame: rows,
            before,
            after,
            aggs: of,
        } => match table(w, *input, at.part(0)) {
            Err(stop) => Err(stop),
            Ok(found) => nodes::window(
                e,
                found,
                keyed(w, partition),
                ordering(w, order),
                frame(w, rows),
                says(w, before),
                says(w, after),
                aggs(w, of),
                own,
            ),
        },
        Plan::Session {
            input,
            partition,
            order,
            time,
            first,
            starts,
            ends,
            max_gap,
            max_span,
            max_rows,
            edge,
            name,
        } => match table(w, *input, at.part(0)) {
            Err(stop) => Err(stop),
            Ok(rows) => nodes::session(
                e,
                rows,
                keyed(w, partition),
                ordering(w, order),
                nodes::Sessions {
                    starts: says(w, starts),
                    ends: says(w, ends),
                    max_gap: taken_if(e, max_gap),
                    max_span: taken_if(e, max_span),
                    max_rows: taken_if(e, max_rows),
                    edge: taken_if(e, edge),
                    time: |at: Scope| term(w, time, at),
                },
                name,
                first,
                own,
            ),
        },
        Plan::Scan { input, partition, order, state, steps, emit } => match table(
            w,
            *input,
            at.part(0),
        ) {
            // The state it begins with stands beside its rows.
            Err(Stop::Row) => match set(Seq::empty(), sets(w, state), own.part(1)) {
                Err(stop) => Err(stop),
                Ok(_) => Err(Stop::Row),
            },
            Err(stop) => Err(stop),
            Ok(rows) => nodes::scan(
                e,
                rows,
                keyed(w, partition),
                ordering(w, order),
                sets(w, state),
                moves(w, steps),
                |at: Scope| pred(w, emit, at),
                own,
            ),
        },
        Plan::Fill { input, keys, axis, from, to, step, set, on_empty } => match both(
            table(w, *input, at.part(0)),
            both(term(w, from, own.part(0)), term(w, to, own.part(1))),
        ) {
            Err(stop) => Err(stop),
            Ok((rows, (from, to))) => nodes::fill(
                rows,
                keys,
                axis,
                from,
                to,
                taken(e, step),
                sets(w, set),
                taken_if(e, on_empty),
                own.part(2),
            ),
        },
        Plan::Keep { input, n, per, order, ties, past } => match table(w, *input, at.part(0)) {
            Err(stop) => Err(stop),
            Ok(rows) => nodes::keep(
                e,
                rows,
                taken(e, n),
                keyed(w, per),
                ordering(w, order),
                taken(e, ties),
                taken(e, past),
                own,
            ),
        },
        Plan::Join { kind, left, right, on, missing, list, condition, names, clash } => match both(
            table(w, *left, at.part(0)),
            table(w, *right, at.part(1)),
        ) {
            Err(stop) => Err(stop),
            Ok((a, b)) => {
                let side = |first: bool|
                    KeyedBy {
                        terms: Seq::new(
                            on.len(),
                            |i: int|
                                |at: Scope|
                                    if 0 <= i < on.len() {
                                        if first {
                                            term(w, on[i].0, at)
                                        } else {
                                            term(w, on[i].1, at)
                                        }
                                    } else {
                                        Ok(Value::Missing)
                                    },
                        ),
                        missing: missing_key(w, missing),
                        list: taken(e, list),
                    };
                nodes::join(
                    kind,
                    a,
                    b,
                    side(true),
                    side(false),
                    says(w, condition),
                    names,
                    taken(e, clash),
                    own,
                )
            },
        },
        Plan::Sequence { steps: of, order, until, missing, .. } => match both(
            steps(w, of, at.part(0)),
            match until {
                None => Ok(None),
                Some(u) => match table(w, *u.input, at.part(1)) {
                    Err(stop) => Err(stop),
                    Ok(rows) => Ok(Some((rows, reads(w, u.by), taken(e, u.edges)))),
                },
            },
        ) {
            Err(stop) => Err(stop),
            Ok((found, until)) => sequence(
                e,
                sequence_of(e, p, found, ordering(w, order), until, missing_key(w, missing)),
                w.run.times(),
                own,
            ),
        },
        Plan::Path { link, from, to, min, max, time, start, end, first, last, hops } => match table(
            w,
            *link,
            at.part(0),
        ) {
            Err(stop) => Err(stop),
            Ok(rows) => nodes::path(
                rows,
                |at: Scope| term(w, from, at),
                |at: Scope| term(w, to, at),
                taken(e, min),
                taken_if(e, max),
                match time {
                    Some(time) => Some(|at: Scope| term(w, time, at)),
                    None => None,
                },
                says(w, start),
                says(w, end),
                (first, last, hops),
                own,
            ),
        },
        Plan::Apply { input, params, plan, left, max, past } => match table(w, *input, at.part(0)) {
            Err(stop) => Err(stop),
            Ok(rows) => nodes::apply(
                e,
                rows,
                sets(w, params),
                |at: Scope| table(w, *plan, at),
                left,
                taken_if(e, max),
                taken_if(e, past),
                own,
            ),
        },
        Plan::Opaque { call, inputs, rows, sets } => match tables(w, inputs, at) {
            // What it is asked once stands beside its inputs.
            Err(Stop::Row) if rows is Any => match arguments(w, call.args, own) {
                Err(stop) => Err(stop),
                Ok(_) => Err(Stop::Row),
            },
            Err(stop) => Err(stop),
            Ok(found) => answered(w, call, found, rows, sets, own),
        },
        // "The input unchanged."
        Plan::Write { input, .. } => table(w, *input, at),
    }
}

} // verus!
