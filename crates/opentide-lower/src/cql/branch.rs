//! `case { }` and `match { }`.
//!
//! A row takes the first branch whose pipeline gives it, and a row that none
//! gives is dropped. A statement of filters and assignments in their usual form is
//! one filter and one `map` (`steps/calls/branches.rs`). Any other is lowered here.
//!
//! Where the filters of each branch come first, `$case` holds the number of a row's
//! branch, the first whose filters the row meets. Where the branches then only assign,
//! one filter keeps the rows that some branch takes, and each assignment of each branch
//! is a `map` over them, which sets its field on the rows of that branch and leaves it on
//! every other: the input is read once. That form is lowered and proved in
//! `steps/calls/branches/chosen.rs`; `one_reading` here writes it where a filter names a
//! group, and where a branch with no filter begins with a value that is neither a literal
//! nor a field.
//!
//! With any other stage, each branch is a plan of its own over the rows with its number:
//! its stages are lowered one after another, so that a value reads what the stages before
//! it in the branch set, and no branch reads what another wrote. The result is the union of
//! those plans.
//!
//! A filter after another stage may read what that stage set, and a row that it
//! refuses falls to the next branch as it came to the statement. So the rows are
//! numbered in `$row` before the first branch. Each branch reads the rows that are
//! left, its plan gives those it takes, and an anti join on `$row` takes these out of
//! the rows that the next branch reads. The result is the union again. A statement
//! inside a branch numbers its rows in a column of its own.
//!
//! In a union a column is one thing. A name is a number, and every row has it, only
//! where that is so of every branch. Where one branch made a column of `@timestamp`,
//! `@ingesttimestamp` or `@id`, or took `@timestamp` away, each other branch that
//! has the field writes it as a column, so that its rows still have it. Each event
//! keeps its place among the others, so the rows stay ordered by the columns they were
//! ordered by before the statement, which are the module's own and which no stage of a
//! branch writes.
//!
//! Verus: pending #5245

use opentide_core::ByteSpan;
use opentide_cql::catalog::Function;
use opentide_cql::reading::{Arg, Call, Called, Guard, Matched, Pipeline, Sign, Stage, Step};

use crate::form::{Agg, Aggregate, Constant, Frame, Keys, Op, Order, Plan, Predicate, Term, Why};
use crate::words::{JoinKind, MissingKey, Truth};

use super::filter::{Cond, literal_regexp};
use super::names::Names;
use super::patterns::may_name_a_group;
use super::{Columns, DEPTH, Flow, Lowerer};

vstd::prelude::verus! {

/// The most branches that are lowered.
pub(super) const BRANCHES: usize = 64;

} // verus!
/// The most of them where a stage of one leaves rows out.
const LATE: usize = 16;

/// The stages a branch of `case` may have beside its filters: those that keep
/// every row and only change columns.
const KEEPS_ROWS: [&str; 8] = [
    "rename",
    "default",
    "drop",
    "parseCsv",
    "kvParse",
    "parseUrl",
    "ipLocation",
    "asn",
];

/// A branch: which rows it takes, and what it then does.
struct Branch {
    when: Predicate,
    extracts: Vec<(String, Term)>,
    steps: Vec<Step>,
    /// Whether one of its stages leaves rows out.
    late: bool,
    at: ByteSpan,
}

/// Whether a function only leaves rows out.
pub(super) fn is_filter(of: &Function) -> bool {
    of.kind.iter().any(|k| k == "filter")
}

impl Lowerer<'_> {
    pub(super) fn case_step(&mut self, branches: &[Pipeline], flow: &mut Flow, at: ByteSpan) {
        let read = (!branches.is_empty() && branches.len() <= BRANCHES && self.depth < DEPTH / 4)
            .then(|| {
                branches
                    .iter()
                    .map(|b| self.case_branch(b, &flow.cols))
                    .collect::<Option<Vec<_>>>()
            })
            .flatten();
        match read {
            Some(branches) => self.branch(flow, branches, at),
            None => self.opaque(flow, at, "case", Why::Unsupported),
        }
    }

    /// The filters of a branch, which pick its rows, and its other stages.
    fn case_branch(&mut self, pipeline: &Pipeline, cols: &Columns) -> Option<Branch> {
        let at = pipeline.at;
        let mut tests = Vec::new();
        let mut extracts = Vec::new();
        let mut steps = Vec::new();
        let mut late = false;
        for step in &pipeline.steps {
            // A filter after another stage may read a column it set, a named group of a
            // regular expression among them.
            if !steps.is_empty() || !extracts.is_empty() {
                late |= self.leaves_out(step, cols)?;
                steps.push(step.clone());
                continue;
            }
            let (cond, is_filter) = match &step.is {
                Stage::Filter(filter) => (Some(self.condition(filter, cols)), true),
                Stage::Call(_) | Stage::Into(..) => {
                    let call = self.branch_call(step)?;
                    let cond = self.call_test(&call, cols).or_else(|| {
                        // A filter that is not lowered still picks its rows.
                        let filter = call.function().is_some_and(is_filter);
                        filter.then(|| {
                            Cond::of(self.boxed_test(call.at, &call.name, Why::Unsupported, cols))
                        })
                    });
                    // `field =~ f()` is a stage wider than its call.
                    let cond = cond.map(|mut cond| {
                        if matches!(step.is, Stage::Into(..)) {
                            let settled = Predicate::settle(cond.test);
                            cond.test = self.at(settled, step.at);
                        }
                        cond
                    });
                    let filter = cond.is_some();
                    if !filter {
                        late |= self.leaves_out(step, cols)?;
                    }
                    (cond, filter)
                }
                Stage::Not(call) => {
                    if keeps_all(call) {
                        return None;
                    }
                    let cond = self.call_test(call, cols)?;
                    let inner = self.at(cond.test, call.at);
                    let settled = self.at(Predicate::settle(inner), call.at);
                    let test = self.at(Predicate::not(settled), step.at);
                    (Some(Cond::of(test)), true)
                }
                _ => {
                    late |= self.leaves_out(step, cols)?;
                    (None, false)
                }
            };
            if is_filter {
                let cond = cond?;
                tests.push(cond.test);
                extracts.extend(cond.extracts);
            } else {
                steps.push(step.clone());
            }
        }
        let when = match tests.len() {
            0 => self.at(Predicate::literal(Truth::True), at),
            1 => tests.remove(0),
            _ => self.at(Predicate::all(tests), at),
        };
        Some(Branch {
            when,
            extracts,
            steps,
            late,
            at,
        })
    }

    /// The call of a stage that is one, `field =~` bound.
    fn branch_call(&self, step: &Step) -> Option<Call> {
        match &step.is {
            Stage::Call(call) => Some(call.clone()),
            Stage::Into(field, Called::Plain(call)) => {
                let mut call = call.clone();
                super::steps::bind_field(&mut call, field.clone(), self.query);
                Some(call)
            }
            _ => None,
        }
    }

    /// Whether a stage of a branch leaves rows out; `None` for one that may
    /// also give other rows, which no branch has.
    fn leaves_out(&mut self, step: &Step, cols: &Columns) -> Option<bool> {
        match &step.is {
            Stage::Filter(_) | Stage::Not(_) => Some(true),
            Stage::Assign(_) => Some(false),
            Stage::Call(_) | Stage::Into(..) => {
                let call = self.branch_call(step)?;
                // It may drop an event that is not JSON.
                if call.name == "parseJson" {
                    return Some(true);
                }
                if call.name == "match" {
                    let one = call.get("nrows").is_none() && call.get("include").is_some();
                    return call.flag("strict", true).filter(|_| one);
                }
                if call.function().is_some_and(is_filter) || call.name == "ioc:lookup" {
                    return call
                        .flag("strict", false)
                        .map(|strict| strict || call.name != "ioc:lookup");
                }
                self.keeps_rows(&call, cols).then_some(false)
            }
            // A row that no branch of the inner one gives is left out.
            Stage::Case(branches) => branches
                .iter()
                .flat_map(|p| &p.steps)
                .all(|s| self.leaves_out(s, cols).is_some())
                .then_some(true),
            Stage::Match(_, branches) => branches
                .iter()
                .flat_map(|b| &b.body.steps)
                .all(|s| self.leaves_out(s, cols).is_some())
                .then_some(true),
            _ => None,
        }
    }

    /// Whether a call keeps every row and only changes columns.
    fn keeps_rows(&mut self, call: &Call, cols: &Columns) -> bool {
        // A function with an `as` adds a column to the rows it is given.
        let adds = call
            .function()
            .is_some_and(|f| !f.aggregate && f.parameters.iter().any(|p| p.name == "as"));
        adds || KEEPS_ROWS.contains(&call.name.as_str())
            || self.function_worth(call, cols).is_some()
    }

    pub(super) fn match_step(
        &mut self,
        field: &Arg,
        branches: &[Matched],
        flow: &mut Flow,
        at: ByteSpan,
    ) {
        let read = (!branches.is_empty() && branches.len() <= BRANCHES && self.depth < DEPTH / 4)
            .then(|| {
                branches
                    .iter()
                    .map(|b| self.match_branch(b, field, &flow.cols))
                    .collect::<Option<Vec<_>>>()
            })
            .flatten();
        match read {
            Some(branches) => self.branch(flow, branches, at),
            None => self.opaque(flow, at, "match", Why::Unsupported),
        }
    }

    /// A guard, which picks the rows, and the branch's stages.
    // unproved(pending #5245)
    fn match_branch(&mut self, branch: &Matched, field: &Arg, cols: &Columns) -> Option<Branch> {
        let guard_at = branch.at;
        let name = field.literal()?;
        let name_at = field.at;
        let cond = match &branch.guard {
            // A bare `*` is the branch for every row that is left.
            Guard::Rest => Cond::of(Predicate::literal(Truth::True)),
            Guard::Pattern(value) => {
                let at = (guard_at, name_at, guard_at);
                Cond::of(self.compare(&name, Sign::Eq, value, cols, at))
            }
            Guard::Regex(regex) => {
                // A guard tests the field and "does not transform the event": one
                // that names a group would add a column.
                if may_name_a_group(&regex.pattern) {
                    return None;
                }
                let re = literal_regexp(regex)?;
                let read = self.read(&name, cols, name_at).0;
                let test = self.regex_test(read, &re, false);
                Cond::of(test)
            }
            Guard::Call(Called::Plain(call)) => {
                let mut call = call.clone();
                super::steps::bind_field(&mut call, field.clone(), self.query);
                let cond = self.call_test(&call, cols)?;
                // A function that adds columns transforms the event.
                if !cond.extracts.is_empty() {
                    return None;
                }
                cond
            }
            Guard::Call(Called::Not(_, call)) => {
                let mut call = call.clone();
                super::steps::bind_field(&mut call, field.clone(), self.query);
                if keeps_all(&call) {
                    return None;
                }
                let cond = self.call_test(&call, cols)?;
                if !cond.extracts.is_empty() {
                    return None;
                }
                let inner = self.at(cond.test, call.at);
                let settled = self.at(Predicate::settle(inner), call.at);
                Cond::of(Predicate::not(settled))
            }
            // "`*` where a filter or a function takes it": the field has to be there.
            Guard::Parameter(parameter) => {
                Cond::of(self.parameter_filter(&name, Sign::Eq, parameter, cols, guard_at))
            }
            Guard::Call(Called::Broken) | Guard::Broken => return None,
        };
        let when = self.at(cond.test, guard_at);
        let steps = branch.body.steps.clone();
        let mut late = false;
        for step in &steps {
            late |= self.leaves_out(step, cols)?;
        }
        Some(Branch {
            when,
            extracts: cond.extracts,
            steps,
            late,
            at: branch.body.at,
        })
    }

    /// The plan of the branches.
    fn branch(&mut self, flow: &mut Flow, mut branches: Vec<Branch>, at: ByteSpan) {
        // With nothing to do in any branch, the rows are those that meet one.
        if branches
            .iter()
            .all(|b| b.steps.is_empty() && b.extracts.is_empty())
        {
            let mut tests: Vec<Predicate> = branches.into_iter().map(|b| b.when).collect();
            let test = match tests.len() {
                1 => tests.remove(0),
                _ => self.at(Predicate::some_of(tests), at),
            };
            self.node(flow, at, |plan| plan.filter(test));
            return;
        }
        if branches.iter().any(|b| b.late) {
            if branches.len() > LATE {
                return self.opaque(flow, at, "case", Why::Unsupported);
            }
            return self.late(flow, branches, at);
        }
        if self.one_reading(flow, &branches, at) {
            return;
        }
        let mut cases = Vec::new();
        for (i, branch) in branches.iter_mut().enumerate() {
            let number = self.at(Term::constant(number_of(i)), branch.at);
            let when = std::mem::replace(&mut branch.when, Predicate::literal(Truth::False));
            cases.push((when, number));
        }
        let chosen = self.at(Term::choose(cases, None), at);
        self.node(flow, at, |plan| {
            plan.map(vec![("$case".to_owned(), chosen)])
        });
        let name = self.name("cases");
        let input = std::mem::replace(&mut flow.plan, Plan::named(""));
        flow.plan = self.s.plan(&name, input, true);

        let before = flow.cols.clone();
        let mut arms = Vec::new();
        let mut columns: Vec<Columns> = Vec::new();
        self.depth += 1;
        for (i, branch) in branches.into_iter().enumerate() {
            let mut arm = Flow::new(self.at(Plan::named(&name), at));
            arm.cols = flow.cols.clone();
            arm.aggregated = flow.aggregated;
            let chosen = self.at(Term::field("$case", None), branch.at);
            let number = self.at(Term::constant(number_of(i)), branch.at);
            let test = self.at(
                Predicate::test(chosen, Op::Eq(None), vec![number], Truth::False),
                branch.at,
            );
            self.node(&mut arm, branch.at, |plan| plan.filter(test));
            self.extract(&mut arm, branch.extracts, branch.at);
            self.stages(&branch.steps, &mut arm);
            flow.aggregated |= arm.aggregated;
            columns.push(arm.cols);
            arms.push(arm.plan);
        }
        self.depth -= 1;
        self.united(flow, &before, arms, columns, at);
    }

    /// Branches whose stages only assign values, as one filter and a chain of
    /// `map`s, which reads its input once. `$case` holds the number of a row's
    /// branch, the first whose filters it meets. What the filters of a branch
    /// take with named groups is one `map`, and each assignment after it one more,
    /// each of which sets its fields on the rows of that branch and leaves them on
    /// every other. Whether the branches are of that form; where they are not, the
    /// flow is as it was.
    fn one_reading(&mut self, flow: &mut Flow, branches: &[Branch], at: ByteSpan) -> bool {
        let assigns = |s: &Step| matches!(s.is, Stage::Assign(_));
        if !branches.iter().all(|b| b.steps.iter().all(assigns)) {
            return false;
        }
        let mut made = Flow::new(flow.plan.again());
        made.cols = flow.cols.clone();
        made.aggregated = flow.aggregated;
        let mut tests: Vec<Predicate> = branches.iter().map(|b| b.when.again()).collect();
        let taken = match tests.len() {
            1 => tests.remove(0),
            _ => self.at(Predicate::some_of(tests), at),
        };
        self.node(&mut made, at, |plan| plan.filter(taken));
        let mut cases = Vec::new();
        for (i, branch) in branches.iter().enumerate() {
            let number = self.at(Term::constant(number_of(i)), branch.at);
            cases.push((branch.when.again(), number));
        }
        let chosen = self.at(Term::choose(cases, None), at);
        self.node(&mut made, at, |plan| {
            plan.map(vec![("$case".to_owned(), chosen)])
        });
        self.depth += 1;
        let done = self.assigned_each(&mut made, branches);
        self.depth -= 1;
        if done {
            *flow = made;
        }
        done
    }

    /// The `map`s of each branch. `false` for an assignment that is not read as a
    /// value.
    fn assigned_each(&mut self, flow: &mut Flow, branches: &[Branch]) -> bool {
        for (i, branch) in branches.iter().enumerate() {
            let extracts = branch
                .extracts
                .iter()
                .map(|(name, value)| {
                    let value = self.of_branch(i, value.again(), branch.at);
                    (name.clone(), value)
                })
                .collect();
            self.extract(flow, extracts, branch.at);
            for step in &branch.steps {
                let Stage::Assign(assignment) = &step.is else {
                    return false;
                };
                // A value reads what the assignments before it set. On a row of
                // this branch the columns of other branches hold what the fields
                // held.
                let Some((name, value, number)) = self.assigned_value(assignment, &flow.cols)
                else {
                    return false;
                };
                let value = self.of_branch(i, value, step.at);
                self.set(flow, step.at, &name, value, number);
            }
        }
        true
    }

    /// A value on the rows of branch `i`, and none on any other.
    fn of_branch(&mut self, i: usize, value: Term, at: ByteSpan) -> Term {
        let chosen = self.at(Term::field("$case", None), at);
        let number = self.at(Term::constant(number_of(i)), at);
        let here = self.at(
            Predicate::test(chosen, Op::Eq(None), vec![number], Truth::False),
            at,
        );
        self.at(Term::choose(vec![(here, value)], None), at)
    }

    /// The union of the plans of the branches, and its columns. `before` holds those
    /// that each branch started with.
    fn united(
        &mut self,
        flow: &mut Flow,
        before: &Columns,
        arms: Vec<Plan>,
        mut columns: Vec<Columns>,
        at: ByteSpan,
    ) {
        let arms = self.aligned(arms, &mut columns, at);
        flow.plan = self.at(Plan::union(arms), at);
        self.merged(flow, &columns, at);
        // Each event keeps its place among the others. The columns that the rows
        // are ordered by are the module's own, which no stage of a branch writes.
        flow.cols.sorted.clone_from(&before.sorted);
        flow.cols.lost = before.lost;
    }

    /// Writes, in each branch, the fields of the event that another branch made a
    /// column of or took away: after the union, such a name is read as that column
    /// for every row.
    fn aligned(&mut self, mut arms: Vec<Plan>, columns: &mut [Columns], at: ByteSpan) -> Vec<Plan> {
        for name in ["@timestamp", "@ingesttimestamp", "@id"] {
            // Only a time can be taken away and the rows still be events.
            let time = name == "@timestamp";
            let column = columns
                .iter()
                .any(|cols| cols.made.contains(name) || (time && cols.no_time));
            if !column {
                continue;
            }
            for (plan, cols) in arms.iter_mut().zip(columns.iter_mut()) {
                let gone = if time { cols.no_time } else { cols.changed };
                if gone || cols.made.contains(name) {
                    continue;
                }
                let mut arm = Flow::new(std::mem::replace(plan, Plan::named("")));
                arm.cols = std::mem::take(cols);
                let (value, number) = self.read(name, &arm.cols, at);
                self.set(&mut arm, at, name, value, number);
                *cols = arm.cols;
                *plan = arm.plan;
            }
        }
        arms
    }

    /// The columns after the branches. Where a name is an array in one and not in
    /// another, what is behind them is not lowered.
    fn merged(&mut self, flow: &mut Flow, columns: &[Columns], at: ByteSpan) {
        if !merge(&mut flow.cols, columns) {
            self.opaque(flow, at, "case", Why::Unsupported);
        }
    }

    /// The plan of branches with a stage that leaves rows out: each reads the
    /// rows that those before it did not give.
    fn late(&mut self, flow: &mut Flow, branches: Vec<Branch>, at: ByteSpan) {
        // A statement inside a branch numbers its own rows, beside those around it.
        let column = format!("$row{}", self.depth);
        let number = self.at(Aggregate::new(&column, Agg::RowNumber), at);
        self.node(flow, at, |plan| {
            plan.window(Keys::None, Order::default(), Frame::All, vec![number])
        });
        let before = flow.cols.clone();
        let mut arms = Vec::new();
        let mut columns: Vec<Columns> = Vec::new();
        self.depth += 1;
        for branch in branches {
            let name = self.name("cases");
            let input = std::mem::replace(&mut flow.plan, Plan::named(""));
            flow.plan = self.s.plan(&name, input, true);
            let mut arm = Flow::new(self.at(Plan::named(&name), at));
            arm.cols = flow.cols.clone();
            arm.aggregated = flow.aggregated;
            self.node(&mut arm, branch.at, |plan| plan.filter(branch.when));
            self.extract(&mut arm, branch.extracts, branch.at);
            self.stages(&branch.steps, &mut arm);
            columns.push(arm.cols);
            let given = self.name("branch");
            let given = self.s.plan(&given, arm.plan, true);
            let row = || self.at(Term::field(&column, None), branch.at);
            let same = Keys::by(vec![(row(), row())], MissingKey::Drop);
            let rest = self.at(given.again(), branch.at);
            self.node(flow, branch.at, |plan| {
                Plan::join(JoinKind::Anti, plan, rest, same)
            });
            arms.push(self.at(given, branch.at));
        }
        self.depth -= 1;
        self.united(flow, &before, arms, columns, at);
    }
}

/// Whether a call is a `regex()` that may keep every event: "No page says what `!`
/// makes of" one, so no branch turns it.
fn keeps_all(call: &Call) -> bool {
    call.name == "regex"
        && call
            .get("strict")
            .is_some_and(|strict| strict.literal().as_deref() != Some("true"))
}

/// The number of a branch.
fn number_of(branch: usize) -> Constant {
    Constant::Int(i64::try_from(branch).unwrap_or(i64::MAX))
}

/// The columns after the branches: a name is a number, and every row has it, only
/// where that is so of every branch. Whether each name that is an array in one
/// branch is one in all of them: a column cannot be both.
fn merge(into: &mut Columns, arms: &[Columns]) -> bool {
    into.made = Names::new();
    into.lists = Names::new();
    for arm in arms {
        into.made.extend(arm.made.list());
        into.lists.extend(arm.lists.list());
        into.changed |= arm.changed;
        into.no_time |= arm.no_time;
    }
    if let Some((first, rest)) = arms.split_first() {
        into.numbers = first.numbers.clone();
        into.present = first.present.clone();
        for arm in rest {
            into.numbers.keep(&arm.numbers);
            into.present.keep(&arm.present);
        }
    }
    into.unsorted();
    arms.iter().all(|arm| into.lists.all_in(&arm.lists))
}

#[cfg(test)]
mod tests {
    use super::{Columns, merge};

    fn arm(number: bool, list: bool) -> Columns {
        let mut cols = Columns::default();
        cols.set("n[]", number);
        if list {
            cols.set_list("n");
        }
        cols
    }

    /// `laid_out` forbids a column that is both a number and an array, and the array `n` has the
    /// column of the name `n[]`, so a merge of branches that disagree about it makes neither.
    #[test]
    fn branches_that_disagree_never_leave_a_name_a_number_and_an_array() {
        for (first, second) in [
            (arm(true, false), arm(false, true)),
            (arm(false, true), arm(true, false)),
            (arm(true, false), arm(true, true)),
            (arm(true, true), arm(true, false)),
            (arm(true, false), arm(true, false)),
        ] {
            let mut into = Columns::default();
            merge(&mut into, &[first, second]);
            assert!(
                !(into.numbers.contains("n[]") && into.lists.contains("n")),
                "number and array"
            );
        }
        let mut into = Columns::default();
        assert!(merge(&mut into, &[arm(false, true), arm(false, true)]));
        assert!(into.lists.contains("n") && !into.numbers.contains("n[]"));
        let mut into = Columns::default();
        assert!(!merge(&mut into, &[arm(true, false), arm(false, true)]));
        assert!(!into.numbers.contains("n[]"));
    }
}
