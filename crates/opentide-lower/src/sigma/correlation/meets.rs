//! The rows at which the condition of a correlation holds.
use std::cmp::Ordering;

use opentide_core::ByteSpan;
use opentide_mir::{Value as Number, stand};
#[cfg(verus_keep_ghost)]
use opentide_sigma::rule::{Correlation, Word};
use opentide_sigma::rule::{Scalar, Threshold};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::correlated::{
    Rules, asks_in_order, choice, compares, fields_of, is_compared, meets_all, takes_all, wants_all,
};
use super::super::field::constant;
#[cfg(verus_keep_ghost)]
use super::super::meaning::{as_given, number_of};
use super::super::unknown;
#[cfg(verus_keep_ghost)]
use super::says::{gives_firsts, gives_what_passes, nth_column, readings};
use super::{Not, Read, Rows, Whole, nth, once_each};
#[cfg(verus_keep_ghost)]
use super::{is_whole, names_of};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Op, Plan, Predicate, Term, Why};
#[cfg(verus_keep_ghost)]
use crate::made::{lemma_dressed, says_plan};
use crate::session::Session;
#[cfg(verus_keep_ghost)]
use crate::told::worth;
use crate::words::Truth;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Value, key, keys, two_to};
#[cfg(verus_keep_ghost)]
use rows::{
    asks_each, compared, compared_to, count_meets, is_one, lemma_compared_so, lemma_condition,
    lemma_count_meets, lemma_firsts, lemma_halved, lemma_one_reading, lemma_powers, lemma_readings,
    lemma_what_passes, reads, reads_taken, texts_of,
};

/// The proof that these rows are right.
#[cfg(verus_keep_ghost)]
mod rows;

impl Whole<'_> {
    /// The rows at which the condition holds.
    #[verus_spec(r =>
        requires
            rows.counts@.len() == readings(*self.of),
        ensures
            r is Ok <==> (self.of.condition matches Some(c) && is_compared(c)),
            r matches Ok(made) ==> forall|p: means::Plan| #[trigger] says_plan(made.formal(), p)
                ==> exists|q: means::Plan| #[trigger] says_plan(rows.plan.formal(), q)
                    && gives_what_passes(*self.of, q, p, names_of(rows.counts@)),
    )]
    pub(super) fn meets(&self, session: &Session<'_>, rows: Rows) -> Read<Plan> {
        let Some(condition) = &self.of.condition else {
            return Err(Not("correlation.condition", Why::Unresolved));
        };
        if condition.compare.is_empty() {
            return Err(Not("correlation.condition", Why::Unresolved));
        }
        // Each comparison is read first: one that is none is told whatever the columns are.
        let mut n = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                self.of.condition == Some(*condition),
                n <= condition.compare@.len(),
                forall|i: int| 0 <= i < n ==> is_one(#[trigger] condition.compare@[i]),
            decreases condition.compare@.len() - n,
        ))]
        while n < condition.compare.len() {
            let (op, than) = &condition.compare[n];
            proof! { assert(is_one(condition.compare@[n as int]) <==> compares(op.text@) && !(number_of(than.of) is Missing)); }
            compare("", op.text.as_str(), &than.of)?;
            n += 1;
        }
        proof! {
            assert(is_compared(*condition)) by {
                assert forall|i: int| 0 <= i < condition.compare@.len() implies compares(
                    (#[trigger] condition.compare@[i]).0.text@,
                ) && !(number_of(condition.compare@[i].1.of) is Missing) by {
                    assert(is_one(condition.compare@[i]));
                }
            }
        }
        let plain = read_by(condition, &rows.counts, "")?;
        let fixed = read_by(condition, &rows.counts, "::fixed")?;
        let why = unknown("time_frame");
        let either = Predicate::open(&why, plain, fixed);
        proof_decl! {
            let ghost (a, b) = (plain, fixed);
            let ghost opened = either.formal();
            let ghost counts = rows.counts@;
            let ghost from = rows.plan.formal();
        }
        let at: ByteSpan = session.place(condition.at);
        let held = either.at(at, session.via());
        proof_decl! { let ghost placed = held.formal(); }
        let made = rows.plan.filter(held);
        proof! {
            assert forall|p: means::Plan| #[trigger] says_plan(made.formal(), p) implies exists|
                q: means::Plan,
            | #[trigger] says_plan(from, q) && gives_what_passes(*self.of, q, p, names_of(counts)) by {
                let input = p->Filter_input;
                let holds = p->Filter_condition;
                let q = *input;
                lemma_dressed(placed, opened, holds);
                let open = holds->Open_0;
                lemma_condition(holds, a, b, open, *self.of, *condition, counts, why.name());
                lemma_what_passes(*condition, *self.of, q, p, names_of(counts));
                assert(says_plan(from, q));
            }
        }
        Ok(made)
    }

    /// The rows of the first element of each field. A correlation finds an event, and not each value
    /// that it gives.
    #[verus_spec(r =>
        requires
            exists|rules: Rules| #[trigger] is_whole(*self, rules),
        ensures
            r matches Ok(made) && forall|p: means::Plan| #[trigger] says_plan(made.formal(), p)
                ==> exists|q: means::Plan| #[trigger] says_plan(plan.formal(), q)
                    && gives_firsts(*self.of, q, p),
    )]
    pub(super) fn firsts(&self, plan: Plan) -> Read<Plan> {
        let fields = once_each(self.fields());
        proof! {
            reveal_strlit("eq");
            reveal_strlit("gt");
            reveal_strlit("gte");
            reveal_strlit("lt");
            reveal_strlit("lte");
            reveal_strlit("neq");
        }
        let mut all: Vec<Predicate> = Vec::with_capacity(fields.len());
        let mut n = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                compares("eq"@),
                n <= fields@.len(),
                all@.len() == n,
                forall|i: int|
                    0 <= i < n ==> compared_to(
                        #[trigger] all@[i],
                        nth_column(fields@[i].text@),
                        "eq"@,
                        Scalar::Int(0),
                    ),
            decreases fields@.len() - n,
        ))]
        while n < fields.len() {
            all.push(compare(&nth(&fields[n].text), "eq", &Scalar::Int(0))?);
            n += 1;
        }
        proof_decl! {
            let ghost tests = all@;
            let ghost from = plan.formal();
        }
        let made = plan.filter(Predicate::all(all));
        proof! {
            assert forall|p: means::Plan| #[trigger] says_plan(made.formal(), p) implies exists|
                q: means::Plan,
            | #[trigger] says_plan(from, q) && gives_firsts(*self.of, q, p) by {
                let q = *p->Filter_input;
                lemma_firsts(*self.of, fields@, tests, q, p);
                assert(says_plan(from, q));
            }
        }
        Ok(made)
    }
}

/// The numbers meet each comparison, in the reading of the count that the product takes.
#[verus_spec(r =>
    requires
        is_compared(*condition),
        counts@.len() > 0,
    ensures
        r is Ok,
        r matches Ok(made) ==> reads_taken(made, counts@, end@, *condition),
)]
fn read_by(condition: &Threshold, counts: &[Vec<String>], end: &str) -> Read<Predicate> {
    let mut all = Vec::with_capacity(counts.len());
    let mut c = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            is_compared(*condition),
            c <= counts@.len(),
            all@.len() == c,
            forall|i: int|
                0 <= i < c ==> reads(
                    #[trigger] all@[i],
                    texts_of(counts@[i]@),
                    end@,
                    *condition,
                ),
        decreases counts@.len() - c,
    ))]
    while c < counts.len() {
        all.push(every(condition, &counts[c], end)?);
        c += 1;
    }
    let why = unknown("value_fields");
    proof_decl! { let ghost made = all@; }
    let last = all.pop();
    let r = match last {
        Some(one) if all.is_empty() => one,
        last => {
            if let Some(last) = last {
                all.push(last);
            }
            proof! { assert(all@ =~= made); }
            Predicate::one_of(&why, all)
        }
    };
    proof! { lemma_readings(r, made, counts@, end@, *condition, why.name()); }
    Ok(r)
}

/// Each of the columns, with `end` after its name, meets every comparison.
#[verus_spec(r =>
    requires
        is_compared(*condition),
    ensures
        r is Ok,
        r matches Ok(made) ==> reads(made, texts_of(columns@), end@, *condition),
)]
#[expect(
    clippy::collapsible_if,
    reason = "the prover reads no `let` in a condition with more"
)]
fn every(condition: &Threshold, columns: &[String], end: &str) -> Read<Predicate> {
    let mut all: Vec<Predicate> = Vec::new();
    proof_decl! {
        let ghost names = texts_of(columns@);
        let ghost mut which: Seq<(int, int)> = Seq::empty();
    }
    let mut a = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            is_compared(*condition),
            names == texts_of(columns@),
            a <= columns@.len(),
            which.len() == all@.len(),
            forall|i: int|
                0 <= i < all@.len() ==> {
                    let (x, y) = #[trigger] which[i];
                    &&& 0 <= x < columns@.len()
                    &&& 0 <= y < condition.compare@.len()
                    &&& compared(all@[i], names[x] + end@, condition.compare@[y])
                },
            forall|x: int, y: int|
                0 <= x < a && 0 <= y < condition.compare@.len() ==> #[trigger] which.contains((x, y)),
        decreases columns@.len() - a,
    ))]
    while a < columns.len() {
        let mut name = columns[a].as_str().to_owned();
        name.push_str(end);
        proof! { assert(name@ == names[a as int] + end@); }
        let mut b = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                is_compared(*condition),
                names == texts_of(columns@),
                a < columns@.len(),
                name@ == names[a as int] + end@,
                b <= condition.compare@.len(),
                which.len() == all@.len(),
                forall|i: int|
                    0 <= i < all@.len() ==> {
                        let (x, y) = #[trigger] which[i];
                        &&& 0 <= x < columns@.len()
                        &&& 0 <= y < condition.compare@.len()
                        &&& compared(all@[i], names[x] + end@, condition.compare@[y])
                    },
                forall|x: int, y: int|
                    0 <= x < a && 0 <= y < condition.compare@.len()
                        ==> #[trigger] which.contains((x, y)),
                forall|y: int| 0 <= y < b ==> #[trigger] which.contains((a as int, y)),
            decreases condition.compare@.len() - b,
        ))]
        while b < condition.compare.len() {
            let (op, than) = &condition.compare[b];
            proof! {
                assert(compares(condition.compare@[b as int].0.text@));
                assert(!(number_of(condition.compare@[b as int].1.of) is Missing));
            }
            let one = compare(name.as_str(), op.text.as_str(), &than.of)?;
            proof_decl! { let ghost before = which; }
            all.push(one);
            proof! {
                which = which.push((a as int, b as int));
                assert(compared(one, name@, condition.compare@[b as int]));
                assert forall|x: int, y: int|
                    before.contains((x, y)) implies #[trigger] which.contains((x, y)) by {
                    let i = choose|i: int| 0 <= i < before.len() && before[i] == (x, y);
                    assert(which[i] == (x, y));
                }
                assert(which[before.len() as int] == (a as int, b as int));
            }
            b += 1;
        }
        a += 1;
    }
    proof_decl! { let ghost made = all@; }
    proof! { assert(asks_each(made, which, names, end@, *condition)); }
    if all.len() == 1 {
        if let Some(one) = all.pop() {
            proof! { lemma_one_reading(one, made, which, names, end@, *condition); }
            return Ok(one);
        }
    }
    let r = Predicate::all(all);
    proof! { lemma_one_reading(r, made, which, names, end@, *condition); }
    Ok(r)
}

/// How a number of rules stands to a number, exactly, however large either is.
#[verus_spec(r =>
    requires
        *than is Int || *than is Real,
    ensures
        ({
            let order = keys(
                key(Value::Int(count as int)),
                key(
                    match *than {
                        Number::Int(n) => Value::Int(n as int),
                        Number::Real(bits) => Value::Real(bits),
                        _ => Value::Missing,
                    },
                ),
            );
            &&& order is Before <==> r == Ordering::Less
            &&& order is Tied <==> r == Ordering::Equal
            &&& order is After <==> r == Ordering::Greater
        }),
)]
#[expect(clippy::cast_possible_wrap, reason = "half of a `u64` is below 2^63")]
fn stands_to(count: usize, than: &Number) -> Ordering {
    if let Ok(small) = i64::try_from(count) {
        return stand(&Number::Int(small), than);
    }
    let many = count as u64;
    let Number::Real(bits) = than else {
        proof! {
            lemma_powers(1074, 0);
            let unit = two_to(1074);
            let n = match *than {
                Number::Int(n) => n as int,
                _ => 0,
            };
            assert(count * unit > n * unit) by (nonlinear_arith)
                requires
                    count > n,
                    unit > 0,
            ;
        }
        return Ordering::Greater;
    };
    proof! { lemma_powers(1074, 0); }
    if !matches!(stand(than, &Number::Int(i64::MAX)), Ordering::Greater) {
        proof! {
            let unit = two_to(1074);
            assert(count * unit > i64::MAX * unit) by (nonlinear_arith)
                requires
                    count > i64::MAX,
                    unit > 0,
            ;
        }
        return Ordering::Greater;
    }
    // A double this large is whole, and so is its half, of which `i64` holds half the count.
    proof! { lemma_halved(*bits, many); }
    let half = *bits - 0x10_0000_0000_0000;
    let halves = stand(&Number::Int((many / 2) as i64), &Number::Real(half));
    if matches!(halves, Ordering::Equal) && many % 2 == 1 {
        Ordering::Greater
    } else {
        halves
    }
}

/// Whether a number of rules meets one comparison, which is none where its number or its word is
/// none.
#[verus_spec(r =>
    ensures
        r == count_meets(count as int, *c),
)]
fn meets_one(count: usize, c: &(opentide_sigma::rule::Word, opentide_sigma::rule::Value)) -> bool {
    let (op, than) = c;
    let than = match &than.of {
        Scalar::Int(n) => Number::Int(*n),
        Scalar::Real(x) => Number::Real(x.to_bits()),
        _ => return false,
    };
    let order = stands_to(count, &than);
    let op = op.text.as_str();
    if op == "gt" {
        matches!(order, Ordering::Greater)
    } else if op == "gte" {
        !matches!(order, Ordering::Less)
    } else if op == "lt" {
        matches!(order, Ordering::Less)
    } else if op == "lte" {
        !matches!(order, Ordering::Greater)
    } else if op == "eq" {
        matches!(order, Ordering::Equal)
    } else if op == "neq" {
        !matches!(order, Ordering::Equal)
    } else {
        false
    }
}

/// Whether a number of rules meets each comparison.
#[verus_spec(r =>
    ensures
        r == forall|i: int|
            0 <= i < condition.compare@.len() ==> count_meets(
                count as int,
                #[trigger] condition.compare@[i],
            ),
)]
fn meets_each(condition: &Threshold, count: usize) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= condition.compare@.len(),
            forall|j: int|
                0 <= j < i ==> count_meets(count as int, #[trigger] condition.compare@[j]),
        decreases condition.compare@.len() - i,
    ))]
    while i < condition.compare.len() {
        if !meets_one(count, &condition.compare[i]) {
            return false;
        }
        i += 1;
    }
    true
}

/// Whether a condition holds when every rule matched.
#[verus_spec(r =>
    ensures
        r == takes_all(*condition, rules as int),
)]
fn also_all(condition: &Threshold, rules: usize) -> bool {
    if condition.compare.is_empty() {
        return false;
    }
    proof! { lemma_count_meets(*condition, rules as int); }
    meets_each(condition, rules)
}

/// Whether the condition of a `temporal_ordered` asks for every rule, one after the other.
#[verus_spec(r =>
    ensures
        r == asks_in_order(*condition, rules as int),
)]
pub(super) fn in_order(condition: &Threshold, rules: usize) -> bool {
    if !also_all(condition, rules) {
        return false;
    }
    proof! { lemma_count_meets(*condition, 1); }
    rules <= 1 || !meets_each(condition, 1)
}

/// Whether a condition holds when every rule matched, and at no smaller number.
#[verus_spec(r =>
    ensures
        r == wants_all(*condition, rules as int),
)]
pub(super) fn only_all(condition: &Threshold, rules: usize) -> bool {
    if !also_all(condition, rules) {
        return false;
    }
    let mut count = 1;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            1 <= count,
            condition.compare@.len() > 0,
            is_compared(*condition),
            meets_all(Value::Int(rules as int), *condition),
            forall|k: int|
                1 <= k < count && k < rules ==> !#[trigger] meets_all(Value::Int(k), *condition),
        decreases rules - count,
    ))]
    while count < rules {
        proof! { lemma_count_meets(*condition, count as int); }
        if meets_each(condition, count) {
            return false;
        }
        count += 1;
    }
    true
}

/// A test of a column against a number, as a comparison of a condition writes it.
#[verus_spec(r =>
    ensures
        r is Ok <==> (compares(op@) && !(number_of(*than) is Missing)),
        r matches Ok(made) ==> compared_to(made, column@, op@, *than),
)]
fn compare(column: &str, op: &str, than: &Scalar) -> Read<Predicate> {
    proof! {
        reveal_strlit("gt");
        reveal_strlit("gte");
        reveal_strlit("lt");
        reveal_strlit("lte");
        reveal_strlit("eq");
        reveal_strlit("neq");
    }
    let (op_is, negated) = if op == "gt" {
        (Op::Gt, false)
    } else if op == "gte" {
        (Op::Ge, false)
    } else if op == "lt" {
        (Op::Lt, false)
    } else if op == "lte" {
        (Op::Le, false)
    } else if op == "eq" {
        (Op::Eq(None), false)
    } else if op == "neq" {
        (Op::Eq(None), true)
    } else {
        return Err(Not("correlation.condition", Why::Unsupported));
    };
    let number = match than {
        Scalar::Int(_) | Scalar::Real(_) => constant(than),
        _ => None,
    };
    let Some(number) = number else {
        return Err(Not("correlation.condition", Why::Unsupported));
    };
    proof_decl! { let ghost value = number; }
    let field = Term::field(column, None);
    proof_decl! { let ghost subject = field; }
    let values = vec![number];
    proof_decl! { let ghost given = values@; }
    // Without a value there is nothing to compare, so neither a test nor its opposite holds.
    let test = Predicate::test(field, op_is, values, Truth::Unknown);
    proof_decl! { let ghost first = test.formal(); }
    let made = if negated { test.negated() } else { test };
    proof! {
        assert(given[0] == value);
        assert(as_given(*than) == Some(number_of(*than)));
        assert forall|w: World, at: Scope| #[trigger] worth(w, given[0], at, number_of(*than)) by {
            assert(worth(w, value, at, as_given(*than)->0));
        }
        lemma_compared_so(made, first, subject, op_is, given, negated, column@, op@, *than);
    }
    Ok(made)
}

#[cfg(test)]
mod tests {
    use opentide_sigma::rule::{Value, Word};

    use super::*;

    fn condition(compare: &[(&str, Scalar)]) -> Threshold {
        let at = ByteSpan::new(0, 0);
        let compare = compare.iter().map(|(op, of)| {
            let text = (*op).to_owned();
            (Word { text, at }, Value { of: of.clone(), at })
        });
        Threshold {
            at,
            compare: compare.collect(),
            fields: Vec::new(),
            percentile: None,
        }
    }

    #[test]
    fn only_all_is_true_for_all_the_rules_and_no_fewer() {
        let all = |compare: &[(&str, Scalar)]| only_all(&condition(compare), 3);
        assert!(all(&[("gte", Scalar::Int(3))]));
        assert!(all(&[("gt", Scalar::Real(2.5))]));
        assert!(all(&[("eq", Scalar::Int(3)), ("neq", Scalar::Int(2))]));
        assert!(!all(&[("gte", Scalar::Int(2))]));
        assert!(!all(&[("lte", Scalar::Int(3))]));
        assert!(!all(&[("gte", Scalar::Int(i64::MAX))]));
        assert!(!all(&[("near", Scalar::Int(3))]));
        assert!(!all(&[("gte", Scalar::Null)]));
        assert!(!all(&[]));
    }

    #[test]
    fn also_all_is_true_for_all_the_rules_whatever_fewer_do() {
        let all = |compare: &[(&str, Scalar)]| also_all(&condition(compare), 3);
        assert!(all(&[("gte", Scalar::Int(3))]));
        assert!(all(&[("gte", Scalar::Int(2))]));
        assert!(all(&[("lte", Scalar::Int(3))]));
        assert!(!all(&[("gt", Scalar::Int(3))]));
        assert!(!all(&[("gte", Scalar::Int(2)), ("lt", Scalar::Int(3))]));
        assert!(!all(&[("near", Scalar::Int(3))]));
        assert!(!all(&[]));
    }

    #[test]
    fn an_order_is_asked_for_where_one_rule_is_not_enough() {
        let asks = |compare: &[(&str, Scalar)], rules| in_order(&condition(compare), rules);
        assert!(asks(&[("gte", Scalar::Int(2))], 3));
        assert!(asks(&[("gt", Scalar::Int(1))], 3));
        assert!(!asks(&[("gte", Scalar::Int(1))], 2));
        assert!(!asks(&[("lte", Scalar::Int(3))], 3));
        assert!(!asks(&[("eq", Scalar::Int(2))], 3));
        assert!(asks(&[("gte", Scalar::Int(1))], 1));
        assert!(!asks(&[], 1));
    }

    /// Beyond the greatest `i64` a number of rules still stands to a double exactly.
    #[cfg(target_pointer_width = "64")]
    #[test]
    fn a_large_number_of_rules_stands_exactly() {
        let two_to_63 = 9_223_372_036_854_775_808_u64;
        let against = |count: u64, than: f64| {
            let count = usize::try_from(count).unwrap();
            stands_to(count, &Number::Real(than.to_bits()))
        };
        let double = 9_223_372_036_854_775_808.0_f64;
        assert_eq!(against(two_to_63, double), Ordering::Equal);
        assert_eq!(against(two_to_63 + 1, double), Ordering::Greater);
        assert_eq!(against(two_to_63, double * 2.0), Ordering::Less);
        assert_eq!(against(u64::MAX, double * 2.0), Ordering::Less);
        assert_eq!(against(u64::MAX, 1.5), Ordering::Greater);
    }
}
