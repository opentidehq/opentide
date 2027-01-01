//! `group` and `top`, and the aggregates they take.

use opentide_mir::Kind as Is;
use opentide_s1ql::hunt::{self, Gives, Group, Set, Stage, Top};
use opentide_s1ql::reading::Part;

#[cfg(verus_keep_ghost)]
use super::flows::{
    after_knows, commands, gives_kept, goes_on, hunting, knows, makes, meets, names_of, neat,
};
#[cfg(verus_keep_ghost)]
use super::meaning::groups::is_sure;
#[cfg(verus_keep_ghost)]
use super::meaning::{Flow, is_box};
#[cfg(verus_keep_ghost)]
use super::whole::read_stage;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use opentide_s1ql::hunt::Does;
use vstd::prelude::*;

use crate::form::{
    Agg, Aggregate, Choice, Constant, Frame, From, Json, Keys as Per, Limit, Op, Order, Plan,
    Predicate, Term, Why, int,
};
use crate::words::{Dir, ListKey, Method, MissingKey, OfOne, OnEmpty, Over, PastGroups, Truth};

use super::super::kind::{Kind, kind_of, maybe_nan};

use super::order::numbered;
use super::rows::named_once;
use super::{Keys, Known, Making, Refused};

/// The most rows a `group` keeps where no `nolimit` raises it.
const MOST_GROUPS: u32 = 100_000;

/// What an aggregate of numbers gives where there is no number.
const NAN: &str = "NaN";

/// What an aggregate of numbers reads, to say when it is `NaN`.
#[verus_verify]
struct Numbers {
    of: Term,
    /// It is a number or null on every row.
    sure: bool,
    /// The aggregate is `NaN` where no row has a value.
    none_is_nan: bool,
}

/// One aggregate over the rows of a `group` that meet every condition.
// unproved(no-decision): how the conditions are put
fn over(name: &str, of: Agg, mut conditions: Vec<Predicate>) -> Aggregate {
    let sum = matches!(of, Agg::Sum(_));
    let mut made = Aggregate::new(name, of);
    // The sum of nothing is 0.
    if sum {
        made = made.with("empty", int(0));
    }
    let one = if conditions.len() == 1 {
        conditions.pop()
    } else {
        None
    };
    match one {
        Some(one) => made.only(one),
        None if conditions.is_empty() => made,
        None => made.only(Predicate::all(conditions)),
    }
}

/// The percentage of a percentile, from its digits as written.
// unproved(library): it reads a number with the library
fn percentage(digits: &str) -> Option<Json> {
    if let Ok(p) = digits.parse::<i64>() {
        return (0..=100).contains(&p).then(|| int(p));
    }
    let x = digits.parse::<f64>().ok()?;
    (0.0..=100.0).contains(&x).then(|| Json {
        at: 0,
        kind: Is::Real(x.to_bits()),
    })
}

/// Whether an aggregate of numbers surely reads a number or null on every row:
/// there is then no text to tell of.
#[verus_spec(r => ensures r == is_sure(*of))]
fn sure(of: &Part) -> bool {
    match kind_of(of) {
        Some(Kind::Time) => true,
        Some(Kind::Number) => !maybe_nan(of),
        _ => false,
    }
}

/// The keys of a `group`. A null is a key of its own, and the several values of a
/// field are one key.
// unproved(no-decision): how keys are compared
fn grouped(keys: Vec<(String, Term)>) -> Per<(String, Term)> {
    if keys.is_empty() {
        return Per::None;
    }
    Per::By(keys, MissingKey::Same.into(), Some(ListKey::Whole.into()))
}

#[verus_verify]
impl Making<'_, '_> {
    /// The keys, each under its name.
    #[verus_spec(r =>
        ensures
            goes_on(*final(self), *old(self)),
            r@.len() == by@.len(),
            forall|k: int| 0 <= k < by@.len() ==> (#[trigger] r@[k]).0@ == by@[k].name@
                && gives_kept(*final(self), found@, r@[k].1, by@[k].value),
    )]
    fn keys(&mut self, by: &[Set], found: &[Term]) -> Vec<(String, Term)> {
        let mut keys: Vec<(String, Term)> = Vec::with_capacity(by.len());
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                goes_on(*self, *old(self)),
                i <= by@.len(),
                keys@.len() == i,
                forall|k: int| 0 <= k < i ==> (#[trigger] keys@[k]).0@ == by@[k].name@
                    && gives_kept(*self, found@, keys@[k].1, by@[k].value),
            decreases by@.len() - i,
        ))]
        while i < by.len() {
            keys.push((by[i].name.clone(), self.kept(&by[i].value, found)));
            i += 1;
        }
        keys
    }

    /// The conditions of the rows that an aggregate reads.
    #[verus_spec(r =>
        ensures
            goes_on(*final(self), *old(self)),
            r@.len() == of@.len(),
            forall|k: int| 0 <= k < of@.len() ==> meets(
                *final(self),
                found@,
                #[trigger] r@[k],
                of@[k],
                false,
            ),
    )]
    fn conditions(&mut self, of: &[Part], found: &[Term]) -> Vec<Predicate> {
        let mut made: Vec<Predicate> = Vec::with_capacity(of.len());
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                goes_on(*self, *old(self)),
                i <= of@.len(),
                made@.len() == i,
                forall|k: int| 0 <= k < i ==> meets(
                    *self,
                    found@,
                    #[trigger] made@[k],
                    of@[k],
                    false,
                ),
            decreases of@.len() - i,
        ))]
        while i < of.len() {
            made.push(self.condition(&of[i], false, found));
            i += 1;
        }
        made
    }
}

#[verus_verify]
impl Making<'_, '_> {
    /// `group a = count() by b`.
    // unproved(pending #5731): a hunt's stages come next
    #[verus_verify(external_body)] // TEMP
    #[verus_spec(r =>
        requires
            neat(knows(*old(known))),
            read_stage(*stage),
            stage.does == Does::Group(*of),
        ensures
            goes_on(*final(self), *old(self)),
            match r {
                Ok(made) => {
                    &&& forall|before: Flow| !is_box(*stage, before)
                    &&& neat(knows(*final(known)))
                    &&& neat(after_knows(knows(*final(known)), stage.does))
                    &&& makes(made.formal(), plan.formal(), names_of(*final(self)), found@,
                        commands(hunting(*final(self)), *stage, knows(*old(known)),
                            after_knows(knows(*final(known)), stage.does)))
                },
                Err((same, _, _)) => {
                    &&& same == plan
                    &&& knows(*final(known)) == knows(*old(known))
                    &&& forall|before: Flow| is_box(*stage, before)
                },
            },
    )]
    pub(super) fn group(
        &mut self,
        plan: Plan,
        known: &mut Known,
        stage: &Stage,
        of: &Group,
        found: &[Term],
    ) -> Result<Plan, Refused> {
        if !named_once(&of.names) {
            return Err((plan, "group", Why::Unsupported));
        }
        let at = stage.at;
        let keys = self.keys(&of.by, found);
        let mut aggs = Vec::new();
        // The columns that aggregates read, which are set before the `group`.
        let mut values = Vec::new();
        // The columns that an aggregate is made into after the `group`.
        let mut made = Vec::new();
        let mut i = 0;
        while i < of.aggs.len() {
            let term = self.aggregate(&of.aggs[i], i, known, found, &mut values, &mut aggs);
            if let Some(term) = term {
                made.push((of.aggs[i].column.clone(), term));
            }
            i += 1;
        }
        let mut after = Vec::with_capacity(of.after.len());
        let mut i = 0;
        while i < of.after.len() {
            after.push((
                of.after[i].name.clone(),
                self.kept(&of.after[i].value, found),
            ));
            i += 1;
        }
        let plan = self.windowed(plan, known, stage, found);
        let plan = self.with(plan, values, at);
        let many = !keys.is_empty();
        // Measured: no rows give no row.
        let mut plan = plan.group(grouped(keys), aggs, OnEmpty::None);
        if many && !self.nolimit {
            plan = plan.at_most(Limit::by(From::Default, MOST_GROUPS), PastGroups::Partial);
        }
        plan = plan.at(self.session.place(at), self.session.via());
        plan = self.with(plan, made, at);
        Ok(self.with(plan, after, at))
    }

    /// `top K score by f`: the K groups with the greatest score, and their rank.
    // unproved(pending #5731): a hunt's stages come next
    #[verus_verify(external_body)] // TEMP
    #[verus_spec(r =>
        requires
            neat(knows(*old(known))),
            read_stage(*stage),
            stage.does == Does::Top(*of),
        ensures
            goes_on(*final(self), *old(self)),
            match r {
                Ok(made) => {
                    &&& forall|before: Flow| !is_box(*stage, before)
                    &&& neat(knows(*final(known)))
                    &&& neat(after_knows(knows(*final(known)), stage.does))
                    &&& makes(made.formal(), plan.formal(), names_of(*final(self)), found@,
                        commands(hunting(*final(self)), *stage, knows(*old(known)),
                            after_knows(knows(*final(known)), stage.does)))
                },
                Err((same, _, _)) => {
                    &&& same == plan
                    &&& knows(*final(known)) == knows(*old(known))
                    &&& forall|before: Flow| is_box(*stage, before)
                },
            },
    )]
    pub(super) fn top(
        &mut self,
        plan: Plan,
        known: &mut Known,
        stage: &Stage,
        of: &Top,
        found: &[Term],
    ) -> Result<Plan, Refused> {
        // Its columns: the keys, the score and the rank.
        let mut names = Vec::with_capacity(of.by.len());
        for key in &of.by {
            names.push(key.name.clone());
        }
        names.push(of.score.column.clone());
        names.push("rank".to_string());
        if !named_once(&names) {
            return Err((plan, "top", Why::Unsupported));
        }
        let at = stage.at;
        let keys = self.keys(&of.by, found);
        let mut aggs = Vec::new();
        let mut values = Vec::new();
        let made = self.aggregate(&of.score, 0, known, found, &mut values, &mut aggs);
        if of.estimated {
            // Only the score is one: how many texts are among its values is a count of its own.
            let mut estimated = Vec::with_capacity(aggs.len());
            let mut first = true;
            for agg in aggs {
                estimated.push(if first { agg.estimate(None) } else { agg });
                first = false;
            }
            aggs = estimated;
        }
        let plan = self.windowed(plan, known, stage, found);
        let plan = self.with(plan, values, at);
        let mut plan = plan.group(grouped(keys), aggs, OnEmpty::None);
        if !self.nolimit {
            plan = plan.at_most(Limit::by(From::Default, MOST_GROUPS), PastGroups::Partial);
        }
        plan = plan.at(self.session.place(at), self.session.via());
        if let Some(term) = made {
            plan = plan
                .map(vec![(of.score.column.clone(), term)])
                .at(self.session.place(at), self.session.via());
        }
        let ranked = Known {
            fresh: true,
            defined: Vec::new(),
            keys: Keys::Columns(vec![(of.score.column.clone(), Dir::Desc)]),
            sorted: true,
            capped: true,
        };
        let order = self.order(&ranked, at);
        plan = plan
            .keep(Limit::stated(of.n), Per::None, order)
            .at(self.session.place(at), self.session.via());
        let rank = Aggregate::new("rank", Agg::RowNumber);
        let order = self.order(&ranked, at);
        Ok(plan
            .window(Per::None, order, Frame::All, vec![rank])
            .at(self.session.place(at), self.session.via()))
    }

    #[cfg_attr(verus_keep_ghost, verifier::external)]
    fn push(&self, aggs: &mut Vec<Aggregate>, agg: Aggregate, of: &hunt::Agg) {
        aggs.push(agg.at(self.session.place(of.at), self.session.via()));
    }

    /// The aggregates that one of a `group` needs, the columns that they read, and, where its column is not one
    /// of them as it is, the value that the column is after the `group`. `n` tells
    /// its columns from those of the others.
    // unproved(pending #5731): a hunt's stages come next
    #[expect(clippy::too_many_lines, reason = "one arm for each aggregate")]
    #[cfg_attr(verus_keep_ghost, verifier::external)]
    fn aggregate(
        &mut self,
        of: &hunt::Agg,
        n: usize,
        known: &Known,
        found: &[Term],
        values: &mut Vec<(String, Term)>,
        aggs: &mut Vec<Aggregate>,
    ) -> Option<Term> {
        let at = of.at;
        let mut conditions = self.conditions(&of.when, found);
        let mut numbers = None;
        let gives = match &of.gives {
            Gives::Count => Agg::Rows,
            Gives::Unread(name) => return Some(self.box_term(name, Why::Unsupported, at)),
            Gives::Sum(x) => {
                let value = self.computed(x, found);
                let value = self.once(value, !sure(x), n, at, values);
                // The sum of nothing is 0.
                numbers = Some(Numbers {
                    of: value.again(),
                    sure: sure(x),
                    none_is_nan: false,
                });
                Agg::Sum(value)
            }
            Gives::Mean(x) => {
                let value = self.computed(x, found);
                let value = self.once(value, !sure(x), n, at, values);
                numbers = Some(Numbers::of(x, &value));
                Agg::Avg(value)
            }
            Gives::Min(x) => {
                let value = self.kept(x, found);
                let value = self.once(value, !sure(x), n, at, values);
                numbers = Some(Numbers::of(x, &value));
                Agg::Min(value)
            }
            Gives::Max(x) => {
                let value = self.kept(x, found);
                let value = self.once(value, !sure(x), n, at, values);
                numbers = Some(Numbers::of(x, &value));
                Agg::Max(value)
            }
            Gives::Percentile(x, digits) => {
                let Some(p) = percentage(digits) else {
                    return Some(self.box_term("pct", Why::Unsupported, at));
                };
                let value = self.computed(x, found);
                let value = self.once(value, !sure(x), n, at, values);
                numbers = Some(Numbers::of(x, &value));
                let why = self.session.unknown("percentile-method");
                let method = Choice::open(&why, Method::Nearest, Method::Linear);
                Agg::Percentile(value, p, method)
            }
            Gives::Deviation(x) => {
                let value = self.computed(x, found);
                let value = self.once(value, !sure(x), n, at, values);
                numbers = Some(Numbers::of(x, &value));
                // What one value gives is set on the aggregate below.
                Agg::Stdev(value, Over::Sample, OfOne::Missing)
            }
            Gives::Distinct(x) => return Some(self.distinct(of, x, n, conditions, found, aggs)),
            Gives::List(x, most) => {
                let value = self.computed(x, found);
                self.listed(of, Agg::List(value), *most, conditions, aggs);
                return None;
            }
            Gives::Set(x, most) => {
                let value = self.computed(x, found);
                self.listed(of, Agg::Set(value), *most, conditions, aggs);
                return None;
            }
            Gives::Any(x) => Agg::Any(self.kept(x, found)),
            Gives::AnyTrue(x) => {
                let meets = self.condition(x, false, found);
                return Some(self.counted(of, meets, false, n, conditions, aggs));
            }
            Gives::AllTrue(x) => {
                let meets = self.condition(x, false, found);
                let settled = self.pred_at(Predicate::settle(meets), at);
                let fails = self.pred_at(Predicate::not(settled), at);
                return Some(self.counted(of, fails, true, n, conditions, aggs));
            }
            Gives::First(x) => return self.ends(of, x, "first", known, conditions, found, aggs),
            Gives::Last(x) => return self.ends(of, x, "last", known, conditions, found, aggs),
            Gives::Oldest(x) => return self.ends(of, x, "oldest", known, conditions, found, aggs),
            Gives::Newest(x) => return self.ends(of, x, "newest", known, conditions, found, aggs),
            Gives::MinBy(x, y) | Gives::MaxBy(x, y) => {
                let value = self.kept(x, found);
                let by = self.kept(y, found);
                let present = Predicate::present(value.again());
                conditions.push(self.pred_at(present, at));
                let present = Predicate::present(by.again());
                conditions.push(self.pred_at(present, at));
                let dir = if matches!(of.gives, Gives::MinBy(..)) {
                    Dir::Asc
                } else {
                    Dir::Desc
                };
                let order = self.order_of(vec![(by, dir)]);
                Agg::First(value, Choice::of(order))
            }
        };
        let mut kept = Vec::with_capacity(conditions.len());
        let mut i = 0;
        while i < conditions.len() {
            kept.push(conditions[i].again());
            i += 1;
        }
        let mut agg = over(&of.column, gives, conditions);
        if matches!(of.gives, Gives::Deviation(_)) {
            let why = self.session.unknown("one-value-stdev");
            agg = agg.with("one", Choice::open(&why, OfOne::Missing, OfOne::Zero));
        }
        self.push(aggs, agg, of);
        self.numeric(of, numbers?, n, kept, aggs)
    }

    /// An aggregate of numbers is `NaN` where no row has one, and where a row has
    /// a text. `None` where the column is that as it is.
    // unproved(pending #5731): a hunt's stages come next
    #[cfg_attr(verus_keep_ghost, verifier::external)]
    fn numeric(
        &mut self,
        of: &hunt::Agg,
        numbers: Numbers,
        n: usize,
        mut conditions: Vec<Predicate>,
        aggs: &mut Vec<Aggregate>,
    ) -> Option<Term> {
        let at = of.at;
        let read = self.term_at(Term::field(&of.column, None), at);
        let given = if numbers.none_is_nan {
            self.lower(&[]).or_nan(read, at)
        } else {
            read
        };
        if numbers.sure {
            return numbers.none_is_nan.then_some(given);
        }
        let column = numbered("$text", n);
        let kind = self.term_at(Term::call("type_of", vec![numbers.of]), at);
        let string = self.term_at(Term::text("string"), at);
        let text = Predicate::test(kind, Op::Eq(None), vec![string], Truth::False);
        conditions.push(self.pred_at(text, at));
        self.push(aggs, over(&column, Agg::Rows, conditions), of);
        let texts = self.some(&column, of);
        let nan = self.term_at(Term::text(NAN), at);
        let made = Term::choose(vec![(texts, nan)], Some(given));
        Some(self.term_at(made, at))
    }

    /// Whether a count of rows is not 0.
    // unproved(no-decision): it writes one test of a count
    #[cfg_attr(verus_keep_ghost, verifier::external)]
    fn some(&self, column: &str, of: &hunt::Agg) -> Predicate {
        let zero = self.term_at(Term::constant(Constant::Int(0)), of.at);
        let count = self.term_at(Term::field(column, None), of.at);
        let some = Predicate::test(count, Op::Gt, vec![zero], Truth::False);
        self.pred_at(some, of.at)
    }

    /// `array_agg` and `array_agg_distinct`, with the most values they give.
    // unproved(no-decision): it writes one aggregate with its option
    #[cfg_attr(verus_keep_ghost, verifier::external)]
    fn listed(
        &mut self,
        of: &hunt::Agg,
        gives: Agg,
        most: Option<u32>,
        conditions: Vec<Predicate>,
        aggs: &mut Vec<Aggregate>,
    ) {
        let mut agg = over(&of.column, gives, conditions);
        if let Some(most) = most {
            agg = agg.with("max", most);
        }
        self.push(aggs, agg, of);
    }

    /// `any_true` and `all_true`: a count of the rows that `meets`, which is not 0,
    /// or, for `all`, is 0.
    // unproved(pending #5731): a hunt's stages come next
    #[cfg_attr(verus_keep_ghost, verifier::external)]
    fn counted(
        &mut self,
        of: &hunt::Agg,
        meets: Predicate,
        all: bool,
        n: usize,
        mut conditions: Vec<Predicate>,
        aggs: &mut Vec<Aggregate>,
    ) -> Term {
        let at = of.at;
        let column = numbered("$met", n);
        conditions.insert(0, meets);
        self.push(aggs, over(&column, Agg::Rows, conditions), of);
        let zero = self.term_at(Term::constant(Constant::Int(0)), at);
        let count = self.term_at(Term::field(&column, None), at);
        let op = if all { Op::Eq(None) } else { Op::Gt };
        let test = Predicate::test(count, op, vec![zero], Truth::False);
        let made = Term::bool(self.pred_at(test, at));
        self.term_at(made, at)
    }

    /// `estimate_distinct`: the different values, a null being one of them.
    // unproved(pending #5731): a hunt's stages come next
    #[cfg_attr(verus_keep_ghost, verifier::external)]
    fn distinct(
        &mut self,
        of: &hunt::Agg,
        x: &Part,
        n: usize,
        conditions: Vec<Predicate>,
        found: &[Term],
        aggs: &mut Vec<Aggregate>,
    ) -> Term {
        let at = of.at;
        let value = self.computed(x, found);
        let column = numbered("$distinct", n);
        let absent = numbered("$null", n);
        let present = self.pred_at(Predicate::present(value.again()), at);
        let present = self.pred_at(Predicate::settle(present), at);
        let mut without = Vec::with_capacity(conditions.len() + 1);
        let mut i = 0;
        while i < conditions.len() {
            without.push(conditions[i].again());
            i += 1;
        }
        without.push(self.pred_at(Predicate::not(present), at));
        let distinct = over(&column, Agg::Distinct(value), conditions).estimate(Some((
            "typical",
            Json {
                at: 0,
                kind: Is::Real(1.3_f64.to_bits()),
            },
        )));
        self.push(aggs, distinct, of);
        self.push(aggs, over(&absent, Agg::Rows, without), of);
        let some = self.some(&absent, of);
        let zero = self.term_at(Term::constant(Constant::Int(0)), at);
        let one = self.term_at(Term::constant(Constant::Int(1)), at);
        let null = self.term_at(Term::choose(vec![(some, one)], Some(zero)), at);
        let values = self.term_at(Term::field(&column, None), at);
        self.term_at(Term::call("add", vec![values, null]), at)
    }

    /// `first` and `last` in the order of a `sort` before, `newest` and `oldest`
    /// by the events' time.
    // unproved(pending #5731): a hunt's stages come next
    #[expect(clippy::too_many_arguments, reason = "the parts of one aggregate")]
    #[cfg_attr(verus_keep_ghost, verifier::external)]
    fn ends(
        &mut self,
        of: &hunt::Agg,
        x: &Part,
        name: &str,
        known: &Known,
        conditions: Vec<Predicate>,
        found: &[Term],
        aggs: &mut Vec<Aggregate>,
    ) -> Option<Term> {
        let at = of.at;
        let order = if matches!(name, "first" | "last") {
            let none = matches!(&known.keys, Keys::Columns(keys) if keys.is_empty());
            if none || !known.sorted {
                return Some(self.box_term(name, Why::Closed, at));
            }
            self.order(known, at)
        } else {
            // They read the events' time, which a table no longer has, nor one that
            // `columns` made.
            if known.capped || known.fresh {
                return Some(self.box_term(name, Why::Closed, at));
            }
            let time = self.term_at(Term::field("$time", None), at);
            self.order_of(vec![(time, Dir::Asc)])
        };
        let value = self.kept(x, found);
        let made = self.end(value, order, matches!(name, "first" | "oldest"));
        // No page says whether a null is a first or last value.
        let why = self.session.unknown("null-as-end");
        let agg = over(&of.column, made, conditions)
            .with("skip_missing", Choice::open(&why, true, false));
        self.push(aggs, agg, of);
        None
    }

    // unproved(no-decision): it picks the aggregate of one end of an order
    #[cfg_attr(verus_keep_ghost, verifier::external)]
    fn end(&self, value: Term, order: Order, first: bool) -> Agg {
        if first {
            Agg::First(value, Choice::of(order))
        } else {
            Agg::Last(value, Choice::of(order))
        }
    }
}

#[verus_verify]
impl Numbers {
    /// Those of an aggregate that is `NaN` where no row has a value.
    #[verus_spec(r => ensures r.sure == is_sure(*x), r.none_is_nan)]
    fn of(x: &Part, value: &Term) -> Self {
        Self {
            of: value.again(),
            sure: sure(x),
            none_is_nan: true,
        }
    }
}
