//! `case { }` and `match { }`.
//!
//! A row takes the first branch whose pipeline gives it, and a row that none
//! gives is dropped. Where the filters of each branch come first, `$case` holds
//! the number of a row's branch, and each branch is a plan of its own over the
//! rows with its number. A filter after another stage may read what that stage
//! set, so a branch then reads the rows that no branch before it gave, which
//! `$row` tells apart.
//!
//! Verus: out of scope (rule 4): it is driven from `rowan` trees

use std::collections::BTreeSet;

use opentide_core::ByteSpan;
use opentide_cql::ast;
use opentide_cql::catalog::Function;
use opentide_parse::ast::AstNode;

use crate::form::{Agg, Aggregate, Constant, Frame, Keys, Op, Order, Plan, Predicate, Term, Why};
use crate::words::{JoinKind, MissingKey, Truth};

use super::args::{Arg, Call};
use super::filter::{Cond, literal_regexp, parameter_default};
use super::text;
use super::{Columns, DEPTH, Flow, Lowerer};

/// The most branches that are lowered.
const BRANCHES: usize = 64;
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
    steps: Vec<ast::Step>,
    /// Whether one of its stages leaves rows out.
    late: bool,
    at: ByteSpan,
}

/// Whether a function only leaves rows out.
pub(super) fn is_filter(of: &Function) -> bool {
    of.kind.iter().any(|k| k == "filter")
}

impl Lowerer<'_> {
    pub(super) fn case_step(&mut self, case: &ast::CaseStatement, flow: &mut Flow, at: ByteSpan) {
        let branches: Vec<ast::CaseBranch> = case.case_branches().collect();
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
    fn case_branch(&mut self, branch: &ast::CaseBranch, cols: &Columns) -> Option<Branch> {
        let pipeline = branch.pipeline()?;
        let at = text::span(pipeline.syntax());
        let mut tests = Vec::new();
        let mut extracts = Vec::new();
        let mut steps = Vec::new();
        let mut late = false;
        for step in pipeline.steps() {
            // A filter after another stage may read a column it set.
            if !steps.is_empty() {
                late |= self.leaves_out(&step, cols)?;
                steps.push(step);
                continue;
            }
            let (cond, is_filter) = match &step {
                ast::Step::Filter(filter) => (Some(self.condition(filter, cols)), true),
                ast::Step::FunctionCall(_) | ast::Step::FieldShorthand(_) => {
                    let call = self.branch_call(&step)?;
                    let cond = self.call_test(&call, cols).or_else(|| {
                        // A filter that is not lowered still picks its rows.
                        let filter = call.function.is_some_and(is_filter);
                        filter.then(|| {
                            Cond::of(self.boxed_test(call.at, &call.name, Why::Unsupported))
                        })
                    });
                    // `field =~ f()` is a stage wider than its call.
                    let cond = cond.map(|mut cond| {
                        if matches!(step, ast::Step::FieldShorthand(_)) {
                            let settled = Predicate::settle(cond.test);
                            cond.test = self.at(settled, text::span(step.syntax()));
                        }
                        cond
                    });
                    let filter = cond.is_some();
                    if !filter {
                        late |= self.leaves_out(&step, cols)?;
                    }
                    (cond, filter)
                }
                ast::Step::NegatedFunctionCall(negated) => {
                    let call = Call::read(self.query, &negated.function()?);
                    let cond = self.call_test(&call, cols)?;
                    let inner = self.at(cond.test, call.at);
                    let settled = self.at(Predicate::settle(inner), call.at);
                    let test = self.at(Predicate::not(settled), text::span(step.syntax()));
                    (Some(Cond::of(test)), true)
                }
                _ => {
                    late |= self.leaves_out(&step, cols)?;
                    (None, false)
                }
            };
            if is_filter {
                let cond = cond?;
                tests.push(cond.test);
                extracts.extend(cond.extracts);
            } else {
                steps.push(step);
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
    fn branch_call(&self, step: &ast::Step) -> Option<Call> {
        match step {
            ast::Step::FunctionCall(call) => Some(Call::read(self.query, call)),
            ast::Step::FieldShorthand(shorthand) => {
                let ast::CallStep::FunctionCall(call) = shorthand.function()? else {
                    return None;
                };
                let mut call = Call::read(self.query, &call);
                let field = Arg::new(shorthand.field()?.syntax().clone());
                super::call::bind_field(&mut call, field);
                Some(call)
            }
            _ => None,
        }
    }

    /// Whether a stage of a branch leaves rows out; `None` for one that may
    /// also give other rows, which no branch has.
    fn leaves_out(&mut self, step: &ast::Step, cols: &Columns) -> Option<bool> {
        match step {
            ast::Step::Filter(_) | ast::Step::NegatedFunctionCall(_) => Some(true),
            ast::Step::Assignment(_) => Some(false),
            ast::Step::FunctionCall(_) | ast::Step::FieldShorthand(_) => {
                let call = self.branch_call(step)?;
                // It may drop an event that is not JSON.
                if call.name == "parseJson" {
                    return Some(true);
                }
                if call.name == "match" {
                    let one = call.get("nrows").is_none() && call.get("include").is_some();
                    return call.flag(self.query, "strict", true).filter(|_| one);
                }
                if call.function.is_some_and(is_filter) || call.name == "ioc:lookup" {
                    return call
                        .flag(self.query, "strict", false)
                        .map(|strict| strict || call.name != "ioc:lookup");
                }
                self.keeps_rows(&call, cols).then_some(false)
            }
            // A row that no branch of the inner one gives is left out.
            ast::Step::CaseStatement(of) => of
                .case_branches()
                .filter_map(|b| b.pipeline())
                .flat_map(|p| p.steps().collect::<Vec<_>>())
                .all(|s| self.leaves_out(&s, cols).is_some())
                .then_some(true),
            ast::Step::MatchStatement(of) => of
                .match_branches()
                .filter_map(|b| b.body())
                .flat_map(|p| p.steps().collect::<Vec<_>>())
                .all(|s| self.leaves_out(&s, cols).is_some())
                .then_some(true),
            _ => None,
        }
    }

    /// Whether a call keeps every row and only changes columns.
    fn keeps_rows(&mut self, call: &Call, cols: &Columns) -> bool {
        // A function with an `as` adds a column to the rows it is given.
        let adds = call
            .function
            .is_some_and(|f| !f.aggregate && f.parameters.iter().any(|p| p.name == "as"));
        adds || KEEPS_ROWS.contains(&call.name.as_str())
            || self.function_value(call, cols).is_some()
    }

    pub(super) fn match_step(&mut self, of: &ast::MatchStatement, flow: &mut Flow, at: ByteSpan) {
        let branches: Vec<ast::MatchBranch> = of.match_branches().collect();
        let field = of.field().map(|f| Arg::new(f.syntax().clone()));
        let read = field
            .filter(|_| {
                !branches.is_empty() && branches.len() <= BRANCHES && self.depth < DEPTH / 4
            })
            .and_then(|field| {
                branches
                    .iter()
                    .map(|b| self.match_branch(b, &field, &flow.cols))
                    .collect::<Option<Vec<_>>>()
            });
        match read {
            Some(branches) => self.branch(flow, branches, at),
            None => self.opaque(flow, at, "match", Why::Unsupported),
        }
    }

    /// A guard, which picks the rows, and the branch's stages.
    fn match_branch(
        &mut self,
        branch: &ast::MatchBranch,
        field: &Arg,
        cols: &Columns,
    ) -> Option<Branch> {
        let guard = branch.guard()?;
        let guard_at = text::span(guard.syntax());
        let name = field.literal(self.query)?;
        let name_at = field.at();
        let cond = match &guard {
            ast::MatchGuard::UnquotedPattern(_) | ast::MatchGuard::String(_) => {
                let written = text::text(self.query, guard.syntax());
                // A bare `*` is the branch for every row that is left.
                let test = if written == "*" {
                    Predicate::literal(Truth::True)
                } else {
                    let value = text::unquote(written);
                    self.compare(&name, "=", &value, cols, (guard_at, name_at, guard_at))
                };
                Cond::of(test)
            }
            ast::MatchGuard::Boolean(_) => Cond::of(Predicate::literal(Truth::True)),
            ast::MatchGuard::Regex(regex) => {
                let re = literal_regexp(self.query, regex)?;
                let read = self.read(&name, cols, name_at).0;
                let test = self.regex_test(read, &re, Truth::False);
                let source = |of: &Self| of.read(&name, cols, name_at).0;
                let extracts = self.captures(&|| source(self), &re, guard_at);
                Cond { test, extracts }
            }
            ast::MatchGuard::FunctionCall(call) => {
                let mut call = Call::read(self.query, call);
                super::call::bind_field(&mut call, field.clone());
                self.call_test(&call, cols)?
            }
            ast::MatchGuard::NegatedFunctionCall(negated) => {
                let mut call = Call::read(self.query, &negated.function()?);
                super::call::bind_field(&mut call, field.clone());
                let cond = self.call_test(&call, cols)?;
                let inner = self.at(cond.test, call.at);
                let settled = self.at(Predicate::settle(inner), call.at);
                Cond::of(Predicate::not(settled))
            }
            ast::MatchGuard::QueryParameter(parameter) => {
                let default = parameter_default(self.query, parameter);
                if default.is_some() {
                    return None;
                }
                Cond::of(Predicate::literal(Truth::True))
            }
        };
        let when = self.at(cond.test, guard_at);
        let body = branch.body()?;
        let steps: Vec<ast::Step> = body.steps().collect();
        let mut late = false;
        for step in &steps {
            late |= self.leaves_out(step, cols)?;
        }
        Some(Branch {
            when,
            extracts: cond.extracts,
            steps,
            late,
            at: text::span(body.syntax()),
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
        flow.plan = self.at(Plan::union(arms), at);
        merge(&mut flow.cols, &columns);
    }

    /// The plan of branches with a stage that leaves rows out: each reads the
    /// rows that those before it did not give.
    fn late(&mut self, flow: &mut Flow, branches: Vec<Branch>, at: ByteSpan) {
        let number = self.at(Aggregate::new("$row", Agg::RowNumber), at);
        self.node(flow, at, |plan| {
            plan.window(Keys::None, Order::default(), Frame::All, vec![number])
        });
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
            let row = || self.at(Term::field("$row", None), branch.at);
            let same = Keys::by(vec![(row(), row())], MissingKey::Drop);
            let rest = self.at(given.again(), branch.at);
            self.node(flow, branch.at, |plan| {
                Plan::join(JoinKind::Anti, plan, rest, same)
            });
            arms.push(self.at(given, branch.at));
        }
        self.depth -= 1;
        flow.plan = self.at(Plan::union(arms), at);
        merge(&mut flow.cols, &columns);
    }
}

/// The number of a branch.
fn number_of(branch: usize) -> Constant {
    Constant::Int(i64::try_from(branch).unwrap_or(i64::MAX))
}

/// The columns after the branches: a name is a number only if every branch
/// that writes it makes one.
fn merge(into: &mut Columns, arms: &[Columns]) {
    let made: BTreeSet<String> = arms.iter().flat_map(|a| a.made.iter().cloned()).collect();
    into.numbers = made
        .iter()
        .filter(|name| {
            arms.iter()
                .all(|a| !a.made.contains(*name) || a.numbers.contains(*name))
        })
        .cloned()
        .collect();
    into.made = made;
    into.lists = arms.iter().flat_map(|a| a.lists.iter().cloned()).collect();
    into.changed |= arms.iter().any(|a| a.changed);
    into.no_time |= arms.iter().any(|a| a.no_time);
    into.sorted.clear();
}
