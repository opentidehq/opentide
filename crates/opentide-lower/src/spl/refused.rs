//! What makes Splunk refuse the window of a search, so that the run gives nothing: a value that it
//! reads as no time, a time that it does not hold, and a start after the end.

use super::Lowering;
#[cfg(verus_keep_ghost)]
use super::meaning::{On, terms};
use super::plain::When;
#[cfg(verus_keep_ghost)]
use super::refusals::{
    all_true, all_worth, asked_ends, asked_times, cut_says, end_value, goes_back, guards, halts,
    is_back, lemma_cut_says, lemma_either, lemma_is_back, lemma_near_start, lemma_near_step,
    lemma_now_back, lemma_now_cut, lemma_one_kept, lemma_one_more, lemma_onward_far,
    lemma_onward_start, lemma_onward_step, lemma_order_back, lemma_order_numbers,
    lemma_order_small, lemma_stopped, lemma_values, near, onward, order_says, read_word,
    refusal_says, some_refused,
};
use super::search::arrival;
use super::time::{Step, Unit, characters, cut_behind, digits_from, number, step};
#[cfg(verus_keep_ghost)]
use super::times::{
    a_unit, asked_time, digits_alone, goes, lemma_cut_moment, lemma_cut_once, lemma_digits_word,
    lemma_now_worth, lemma_signed_digits, lemma_whole_digits, past_digits, reachable, read_amount,
    seconds_of, step_of, takes, white_refused,
};
use super::window::is_known;
#[cfg(verus_keep_ghost)]
use super::windowed::lemma_beside_times;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Constant, Keys, Limit, Op, Order, Plan, Predicate, Term};
use crate::index::beside;
#[cfg(verus_keep_ghost)]
use crate::indexed::compared;
#[cfg(verus_keep_ghost)]
use crate::made::nodes::is_node;
#[cfg(verus_keep_ghost)]
use crate::made::{says_plan, says_term};
#[cfg(verus_keep_ghost)]
use crate::told::{lemma_constant_worth, tells, true_when, worth};
use crate::words::{PastKeep, Truth};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::digits_value;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value as Held};
use vstd::prelude::*;

/// The last second that a time of Splunk holds, 2038-01-19T03:14:07Z.
#[verus_verify]
pub(super) const LAST: i64 = 2_147_483_647;

/// Seconds that a value may go back and surely stay after the epoch: a run starts later than 2^30
/// seconds after it, in January 2004, and this is half of that.
#[verus_verify]
const NEAR: i64 = 536_870_912;

/// A day, in seconds.
#[verus_verify]
const DAY: i64 = 86_400;

/// Whether Splunk refuses something.
#[verus_verify]
pub(super) enum Refusal {
    /// In no run.
    Never,
    /// In every run.
    Always,
    /// Where this is true, which goes by when the run starts.
    When(Predicate),
}

/// How far before the start of the run a time is, in seconds: from `least` to `most`.
#[verus_verify]
#[derive(Clone, Copy)]
struct Back {
    least: i64,
    most: i64,
}

/// Whether a value ends in an offset, behind which Splunk lets white space be.
#[verus_spec(r =>
    ensures
        r == terms::ends_in_offset(of@),
)]
pub(super) fn ends_in_offset(of: &[char]) -> bool {
    let mut to = of.len();
    proof! { assert(of@.take(to as int) =~= of@); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            to <= of@.len(),
            terms::ends_in_offset(of@) == terms::ends_in_offset(of@.take(to as int)),
        decreases to,
    ))]
    while to > 0 {
        proof! { assert(of@.take(to as int).drop_last() =~= of@.take(to - 1)); }
        to -= 1;
        if of[to] == '@' {
            return false;
        }
        if of[to] == '+' || of[to] == '-' {
            return true;
        }
    }
    false
}

/// Whether a part of a modifier is one that the lowering makes a term of.
#[verus_spec(r =>
    requires
        part matches Step::Snap(by) ==> a_unit(by),
        part matches Step::Move { minus, many, by } ==> a_unit(by) && many >= 0,
    ensures
        r == takes(part),
)]
fn is_taken(part: Step) -> bool {
    match part {
        Step::Snap(Unit::Days(each)) => each == 1,
        Step::Snap(_) => true,
        // Splunk reads an amount of seconds in 32 bits (measured).
        Step::Move {
            many,
            by: Unit::Seconds(1),
            ..
        } => many % 4_294_967_296 < 2_147_483_648,
        Step::Move {
            by: Unit::Seconds(_) | Unit::Days(_),
            ..
        } => true,
        Step::Move { .. } => false,
    }
}

/// How far back one part of a modifier goes. `None` for one that goes ahead, or far.
#[verus_spec(r =>
    requires
        part matches Step::Snap(by) ==> a_unit(by),
        part matches Step::Move { minus, many, by } ==> a_unit(by) && many >= 0,
    ensures
        r matches Some(b) ==> {
            &&& takes(part)
            &&& 0 <= b.least <= b.most <= NEAR
            &&& goes_back(part, b.least as int, b.most as int)
        },
)]
fn back_by(part: Step) -> Option<Back> {
    match part {
        Step::Snap(Unit::Seconds(each)) => {
            proof! {
                assert(each * 1_000_000_000 / 1_000_000_000 == each);
            }
            Some(Back {
                least: 0,
                most: each,
            })
        }
        Step::Snap(Unit::Days(1)) => Some(Back {
            least: 0,
            most: 2 * DAY,
        }),
        Step::Snap(Unit::Days(_)) => None,
        Step::Snap(_) => Some(Back {
            least: 0,
            most: 367 * DAY,
        }),
        Step::Move {
            minus: true,
            many,
            by,
        } => {
            let each = match by {
                Unit::Seconds(each) => each,
                Unit::Days(each) => each * DAY,
                _ => return None,
            };
            if many > NEAR / each {
                return None;
            }
            proof! {
                assert(0 <= many * each <= 536_870_912) by (nonlinear_arith)
                    requires
                        0 <= many <= 536_870_912int / each as int,
                        each > 0,
                ;
                assert(many <= many * each) by (nonlinear_arith)
                    requires
                        many >= 0,
                        each >= 1,
                ;
                assert(read_amount(step_of(by), many as int) == Some(many as int));
                assert(seconds_of(by) == each);
            }
            let length = many * each;
            Some(Back {
                least: length,
                most: length,
            })
        }
        Step::Move { .. } => None,
    }
}

/// How far back a value goes from the start of the run, where it only goes back, and not far.
#[verus_spec(r =>
    requires
        terms::without_white_behind(of@) == of@,
    ensures
        r matches Some(b) ==> 0 <= b.least <= b.most <= NEAR && is_back(
            of@,
            b.least as int,
            b.most as int,
        ),
)]
fn back(of: &str) -> Option<Back> {
    if of == "now" || of == "now()" {
        proof! { lemma_now_back(of@); }
        return Some(Back { least: 0, most: 0 });
    }
    let mut text = String::new();
    text.push_str(of);
    proof! { assert(text@ =~= of@); }
    let all = characters(of);
    if all.len() > 1 && all[0] == '-' && digits_from(&all, 1) {
        text.push('s');
        proof! {
            lemma_signed_digits(of@);
            assert(text@ =~= of@.push('s'));
        }
    }
    let all = characters(&text);
    if all.is_empty() {
        return None;
    }
    let mut total = Back { least: 0, most: 0 };
    let mut at = 0;
    proof! {
        lemma_near_start(text@);
        assert(all@.skip(0) =~= text@);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            all@ == text@,
            all@.len() > 0,
            at <= all@.len(),
            0 <= total.least <= total.most <= NEAR,
            at > 0 ==> all@[0] == '+' || all@[0] == '-' || all@[0] == '@',
            near(text@, all@.skip(at as int), total.least as int, total.most as int),
        decreases all@.len() - at,
    ))]
    while at < all.len() {
        proof_decl! { let ghost rest = all@.skip(at as int); }
        proof! {
            assert(rest[0] == all@[at as int]);
            assert(all@.subrange(at as int, all@.len() as int) =~= rest);
        }
        let (part, next) = step(&all, at, all.len())?;
        proof! {
            assert(all@.subrange(next as int, all@.len() as int) =~= all@.skip(next as int));
        }
        let by = back_by(part)?;
        proof! {
            lemma_near_step(
                text@,
                rest,
                part,
                total.least as int,
                total.most as int,
                by.least as int,
                by.most as int,
            );
        }
        total = Back {
            least: total.least + by.least,
            most: total.most + by.most,
        };
        if total.most > NEAR {
            return None;
        }
        at = next;
    }
    proof! {
        assert(all@.skip(at as int) =~= Seq::empty());
        assert(of@[0] == all@[0]);
        lemma_is_back(of@, text@, total.least as int, total.most as int);
    }
    Some(total)
}

/// Whether a length is one that 64 bits of nanoseconds do not hold: 292 years.
#[verus_spec(r =>
    requires
        a_unit(by) && many >= 0,
        by is Seconds || by is Days,
    ensures
        r ==> forall|minus: bool, at: int, next: int|
            !#[trigger] goes(Step::Move { minus, many, by }, at, next),
)]
fn too_long(many: i64, by: Unit) -> bool {
    let each = match by {
        Unit::Seconds(1) => return false,
        Unit::Seconds(each) => each,
        Unit::Days(each) => each * DAY,
        _ => return false,
    };
    let most = i64::MAX / 1_000_000_000 / each;
    proof! {
        if many > most {
            assert(many * each * 1_000_000_000 > i64::MAX) by (nonlinear_arith)
                requires
                    many > most,
                    most == 0x7fff_ffff_ffff_ffff_int / 1_000_000_000 / each as int,
                    each > 0,
            ;
        }
    }
    many > most
}

/// Whether a value goes so far that its time is one no run has.
#[verus_spec(r =>
    requires
        terms::without_white_behind(of@) == of@,
    ensures
        r ==> forall|on: On| !#[trigger] reachable(on, of@),
)]
#[expect(clippy::collapsible_if, reason = "Verus reads no `let` chain")]
fn far(of: &str) -> bool {
    let all = characters(of);
    let mut at = 0;
    proof! {
        lemma_onward_start(of@);
        assert(all@.skip(0) =~= of@);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            all@ == of@,
            at <= all@.len(),
            onward(of@, all@.skip(at as int)),
        decreases all@.len() - at,
    ))]
    while at < all.len() {
        proof_decl! { let ghost rest = all@.skip(at as int); }
        proof! {
            assert(rest[0] == all@[at as int]);
            assert(all@.subrange(at as int, all@.len() as int) =~= rest);
        }
        let Some((part, next)) = step(&all, at, all.len()) else {
            return false;
        };
        proof! {
            assert(all@.subrange(next as int, all@.len() as int) =~= all@.skip(next as int));
        }
        if !is_taken(part) {
            return false;
        }
        if let Step::Move { many, by, .. } = part {
            if too_long(many, by) {
                proof! {
                    if let Step::Move { minus, .. } = part {
                        assert(part == Step::Move { minus, many, by });
                    }
                    assert forall|at: int, next: int| !#[trigger] goes(part, at, next) by {}
                    lemma_onward_far(of@, rest, part);
                }
                return true;
            }
        }
        proof! { lemma_onward_step(of@, rest, part); }
        at = next;
    }
    false
}

/// The whole number of seconds that a value is, where it is digits alone and Splunk has it.
#[verus_spec(r =>
    ensures
        r matches Some(n) ==> digits_alone(of@) && n == digits_value(of@) && 0 <= n <= LAST,
)]
fn whole(of: &str) -> Option<i64> {
    let all = characters(of);
    if all.is_empty() || !digits_from(&all, 0) {
        return None;
    }
    proof! { lemma_digits_word(of@); }
    match number(&all) {
        Some(seconds) if seconds <= LAST => Some(seconds),
        _ => None,
    }
}

/// Whether a term is before another.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, v: Held, x: Held|
            #![trigger worth(w, *one, at, v), worth(w, other, at, x)]
            worth(w, *one, at, v) && worth(w, other, at, x) && !(x is List) ==> true_when(
                w,
                r,
                at,
                compared(w.env, w.module.tokenizers, means::Op::Lt, v, x),
            ),
)]
fn is_before(one: &Term, other: Term) -> Predicate {
    beside(one, Op::Lt, other)
}

/// A term that stops the run where a condition holds, and else has the value of another. The
/// condition is one of the run and not of an event: it is asked over a row of its own, which the
/// run fails on as it does on one row too many.
#[verus_spec(r =>
    ensures
        forall|w: World| #[trigger] all_true(w, on, true) ==> halts(w, r),
        forall|w: World, v: Held|
            #![trigger all_true(w, on, false), all_worth(w, of, v)]
            all_true(w, on, false) && all_worth(w, of, v) && (v is Missing || v is Time)
                ==> all_worth(w, r, v),
)]
pub(super) fn stopped(on: Predicate, of: Term) -> Term {
    let yes = Term::constant(Constant::Bool(true));
    proof_decl! { let ghost (yes_is, on_is, of_is) = (yes, on, of); }
    let cells = vec![yes];
    proof! { assert(cells@ =~= seq![yes_is]); }
    proof_decl! { let ghost row_is = cells; }
    let rows = vec![cells];
    proof! { assert(rows@ =~= seq![row_is]); }
    proof_decl! { let ghost rows_are = rows@; }
    let columns = vec!["one".to_owned()];
    proof_decl! { let ghost columns_are = crate::made::each(columns@); }
    let row = Plan::values(columns, rows);
    proof_decl! { let ghost one_is = row; }
    let some = row.filter(on);
    proof_decl! { let ghost some_is = some; }
    let (rows, order) = (Limit::stated(0), Order(Vec::new()));
    proof_decl! { let ghost (rows_said, order_said) = (rows, order); }
    let kept = some.keep(rows, Keys::None, order);
    proof! {
        assert(Keys::<Term>::None.of() =~= Seq::<Term>::empty());
        assert(crate::made::each(Keys::<Term>::None.of())->List_0 =~= Seq::<formal::Json>::empty());
        assert(Keys::<Term>::None.options() =~= Seq::<(Text, formal::Json)>::empty());
        assert(order_said.formal()->List_0 =~= Seq::<formal::Json>::empty());
        let head = seq![
            ("input"@, some_is.formal()),
            ("n"@, rows_said.formal()),
            ("per"@, crate::made::each(Keys::<Term>::None.of())),
        ];
        assert(head + Keys::<Term>::None.options() + seq![("order"@, order_said.formal())] =~= seq![
            ("input"@, some_is.formal()),
            ("n"@, 0u32.formal()),
            ("per"@, formal::Json::List(Seq::empty())),
            ("order"@, formal::Json::List(Seq::empty())),
        ]);
    }
    proof_decl! { let ghost kept_is = kept; }
    let none = kept.past(PastKeep::Fail);
    proof_decl! { let ghost none_is = none; }
    let guard = Term::scalar(none, "one");
    proof_decl! { let ghost guard_is = guard; }
    let args = vec![guard, of];
    proof! { assert(args@ =~= seq![guard_is, of_is]); }
    let r = Term::call("coalesce", args);
    proof! {
        let four = seq![
            ("input"@, some_is.formal()),
            ("n"@, 0u32.formal()),
            ("per"@, formal::Json::List(Seq::empty())),
            ("order"@, formal::Json::List(Seq::empty())),
        ];
        assert(is_node(kept_is.formal(), "keep"@, four));
        assert(four + seq![("past"@, PastKeep::Fail.formal())] =~= seq![
            ("input"@, some_is.formal()),
            ("n"@, 0u32.formal()),
            ("per"@, formal::Json::List(Seq::empty())),
            ("order"@, formal::Json::List(Seq::empty())),
            ("past"@, PastKeep::Fail.formal()),
        ]);
        assert forall|x: means::Term| #[trigger] says_term(guard_is.formal(), x) implies guards(
            x,
            on_is,
        ) by {
            let p = *x->Scalar_0;
            lemma_one_kept(none_is.formal(), some_is.formal(), p);
            let input = *p->Keep_input;
            assert(says_plan(some_is.formal(), input));
            let one = *input->Filter_input;
            assert(says_plan(one_is.formal(), one));
            lemma_values(one_is.formal(), columns_are, rows_are, one);
        }
        assert forall|w: World| #[trigger] all_true(w, on_is, true) implies halts(w, r) by {
            lemma_stopped(w, r, guard_is, of_is, on_is);
        }
        assert forall|w: World, v: Held|
            #![trigger all_true(w, on_is, false), all_worth(w, of_is, v)]
            all_true(w, on_is, false) && all_worth(w, of_is, v) && (v is Missing || v is Time)
                implies all_worth(w, r, v) by {
            lemma_stopped(w, r, guard_is, of_is, on_is);
        }
    }
    r
}

/// One refusal for both.
#[verus_spec(r =>
    ensures
        forall|w: World, a: bool, b: bool|
            #![trigger refusal_says(one, w, a), refusal_says(other, w, b)]
            refusal_says(one, w, a) && refusal_says(other, w, b) ==> refusal_says(r, w, a || b),
        r is Always <==> one is Always || other is Always,
)]
pub(super) fn either(one: Refusal, other: Refusal) -> Refusal {
    match (one, other) {
        (Refusal::Always, _) | (_, Refusal::Always) => Refusal::Always,
        (Refusal::Never, one) | (one, Refusal::Never) => one,
        (Refusal::When(p), Refusal::When(q)) => {
            proof_decl! { let ghost (first, second) = (p, q); }
            let both = vec![p, q];
            proof! { assert(both@ =~= seq![first, second]); }
            let any = Predicate::some_of(both);
            proof! {
                assert forall|w: World, a: bool, b: bool|
                    #![trigger refusal_says(one, w, a), refusal_says(other, w, b)]
                    refusal_says(one, w, a) && refusal_says(other, w, b) implies refusal_says(
                    Refusal::When(any),
                    w,
                    a || b,
                ) by {
                    let so = a || b;
                    assert forall|sc: Scope| #[trigger] true_when(w, any, sc, so) by {
                        assert(true_when(w, first, sc, a));
                        assert(true_when(w, second, sc, b));
                        lemma_either(w, any, first, second, sc, a, b);
                    }
                }
            }
            Refusal::When(any)
        }
    }
}

/// What the run fails on, as a condition. `None` where it never does.
#[verus_spec(r =>
    ensures
        r is None <==> of is Never,
        r matches Some(p) ==> forall|w: World, so: bool| #[trigger]
            refusal_says(of, w, so) ==> all_true(w, p, so),
)]
pub(super) fn condition(of: Refusal) -> Option<Predicate> {
    match of {
        Refusal::Never => None,
        Refusal::Always => {
            let r = Predicate::literal(Truth::True);
            proof! {
                assert forall|w: World, sc: Scope| #[trigger] true_when(w, r, sc, true) by {
                    reveal(tells);
                    reveal(opentide_semantics::meaning::pred);
                }
            }
            Some(r)
        }
        Refusal::When(p) => Some(p),
    }
}

/// When a start is after an end that both say, without the white space behind them, where that is
/// known before the search runs.
#[verus_spec(r =>
    requires
        terms::without_white_behind(start@) == start@,
        terms::without_white_behind(end@) == end@,
    ensures
        r matches Some(known) ==> !(known is When) && order_says(start@, end@, known is Always),
)]
fn known_order(start: &str, end: &str) -> Option<Refusal> {
    let starts_back = back(start);
    let ends_back = back(end);
    if let (Some(first), Some(last)) = (starts_back, ends_back) {
        proof_decl! {
            let ghost one = (first.least as int, first.most as int);
            let ghost other = (last.least as int, last.most as int);
        }
        if first.least >= last.most {
            proof! { lemma_order_back(start@, end@, one, other, false); }
            return Some(Refusal::Never);
        }
        if first.most < last.least {
            proof! { lemma_order_back(start@, end@, one, other, true); }
            return Some(Refusal::Always);
        }
    }
    if let Some(first) = whole(start) {
        if first <= NEAR && ends_back.is_some() {
            proof! {
                let last = ends_back->0;
                lemma_order_small(start@, end@, (last.least as int, last.most as int));
            }
            return Some(Refusal::Never);
        }
        if let Some(last) = whole(end) {
            proof! { lemma_order_numbers(start@, end@); }
            return Some(if first > last {
                Refusal::Always
            } else {
                Refusal::Never
            });
        }
    }
    None
}

#[verus_verify]
impl Lowering<'_> {
    /// When Splunk refuses the value of a word of the window.
    #[verus_spec(r =>
        ensures
            final(self).stays(*old(self)),
            white_refused(of.value@) || past_digits(of.value@) ==> r is Always,
            forall|on: On, w: World, sc: Scope|
                #[trigger] asked_time(*old(self), on, w, sc, of.value@) ==> refusal_says(
                    r,
                    w,
                    terms::refused(on, of.value@),
                ),
    )]
    fn refusal(&mut self, of: &When) -> Refusal {
        proof_decl! {
            let ghost me = *self;
            let ghost raw = of.value@;
        }
        let cut = cut_behind(&of.value);
        let written = characters(&cut);
        proof! {
            lemma_cut_once(raw);
            assert forall|on: On|
                #![trigger terms::written_at(on, raw)]
                #![trigger reachable(on, raw)]
                !white_refused(raw) implies terms::written_at(on, raw) == terms::written_at(on, cut@)
                && reachable(on, raw) == reachable(on, cut@) by {
                lemma_cut_moment(on, raw);
            }
        }
        if cut.as_str() != of.value.as_str() && !ends_in_offset(&written) {
            return Refusal::Always;
        }
        if !written.is_empty() && digits_from(&written, 0) {
            proof! {
                lemma_digits_word(cut@);
                assert forall|on: On| #[trigger] terms::written_at(on, raw) == Some(
                    digits_value(cut@) * terms::nanos(),
                ) by {}
            }
            return match number(&written) {
                Some(seconds) if seconds <= LAST => Refusal::Never,
                _ => Refusal::Always,
            };
        }
        proof! { lemma_whole_digits(cut@); }
        if back(&cut).is_some() {
            return Refusal::Never;
        }
        match self.moment(&of.value) {
            Some(at) => {
                proof_decl! { let ghost time = at; }
                let zero = Term::constant(Constant::Time(0));
                proof_decl! { let ghost start = zero; }
                let first = is_before(&at, zero);
                let last = Term::constant(Constant::Time(LAST * 1_000_000_000));
                let then = is_before(&last, at);
                proof_decl! { let ghost (one, other) = (first, then); }
                let both = vec![first, then];
                proof! { assert(both@ =~= seq![one, other]); }
                let any = Predicate::some_of(both);
                proof! {
                    assert forall|on: On, w: World, sc: Scope|
                        #[trigger] asked_time(me, on, w, sc, raw) implies refusal_says(
                        Refusal::When(any),
                        w,
                        terms::refused(on, raw),
                    ) by {
                        let t = terms::written_at(on, raw)->0;
                        let end = 2_147_483_647int * 1_000_000_000;
                        let own = w.module.tokenizers;
                        assert forall|sc: Scope| #[trigger] true_when(w, any, sc, terms::refused(on, raw)) by {
                            assert(asked_time(me, on, w, sc, raw));
                            assert(worth(w, time, sc, Held::Time(t)));
                            lemma_constant_worth(w, Constant::Time(0), start, sc);
                            lemma_constant_worth(w, Constant::Time(2_147_483_647_000_000_000), last, sc);
                            lemma_beside_times(w.env, own, t, 0);
                            lemma_beside_times(w.env, own, end, t);
                            assert(true_when(w, one, sc, t < 0));
                            assert(true_when(w, other, sc, end < t));
                            lemma_either(w, any, one, other, sc, t < 0, end < t);
                        }
                    }
                }
                Refusal::When(any)
            }
            None => {
                if far(&cut) {
                    Refusal::Always
                } else {
                    Refusal::Never
                }
            }
        }
    }

    /// When Splunk refuses one of the values.
    #[verus_spec(r =>
        ensures
            final(self).stays(*old(self)),
            !(r is Always) ==> forall|i: int|
                0 <= i < times@.len() && read_word(#[trigger] times@[i]) ==> !white_refused(
                    times@[i].value@,
                ) && !past_digits(times@[i].value@),
            forall|on: On, w: World|
                #[trigger] asked_times(*old(self), on, w, times@) ==> refusal_says(
                    r,
                    w,
                    some_refused(on, times@, times@.len() as int),
                ),
    )]
    pub(super) fn refusals(&mut self, times: &[When]) -> Refusal {
        proof_decl! { let ghost me = *self; }
        let mut all = Refusal::Never;
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= times@.len(),
                self.stays(me),
                !(all is Always) ==> forall|k: int|
                    0 <= k < i && read_word(#[trigger] times@[k]) ==> !white_refused(
                        times@[k].value@,
                    ) && !past_digits(times@[k].value@),
                forall|on: On, w: World|
                    #[trigger] asked_times(me, on, w, times@) ==> refusal_says(
                        all,
                        w,
                        some_refused(on, times@, i as int),
                    ),
            decreases times@.len() - i,
        ))]
        while i < times.len() {
            // What an older word is given is Splunk's to read.
            if is_known(&times[i].word) || arrival(&times[i]).is_some() {
                proof_decl! { let ghost (mid, before) = (*self, all); }
                let one = self.refusal(&times[i]);
                proof_decl! { let ghost here = one; }
                all = either(all, one);
                proof! {
                    me.lemma_stays_after(mid, *self);
                    assert forall|on: On, w: World|
                        #[trigger] asked_times(me, on, w, times@) implies refusal_says(
                        all,
                        w,
                        some_refused(on, times@, i + 1),
                    ) by {
                        mid.lemma_stays_timely(me, on, w);
                        let t = times@[i as int];
                        assert(asked_time(mid, on, w, Scope::empty(arbitrary()), t.value@));
                        assert(refusal_says(before, w, some_refused(on, times@, i as int)));
                        assert(refusal_says(here, w, terms::refused(on, t.value@)));
                        lemma_one_more(on, times@, i as int);
                    }
                }
            } else {
                proof! {
                    assert forall|on: On| #[trigger] some_refused(on, times@, i + 1) == some_refused(
                        on,
                        times@,
                        i as int,
                    ) by {
                        lemma_one_more(on, times@, i as int);
                    }
                }
            }
            i += 1;
        }
        all
    }

    /// When a start is after an end, which is the start of the run where it is not written.
    #[verus_spec(r =>
        requires
            !white_refused(from.value@),
            to matches Some(t) ==> !white_refused(t.value@),
        ensures
            final(self).stays(*old(self)),
            forall|on: On, w: World|
                #[trigger] asked_ends(*old(self), on, w, *from, to) ==> refusal_says(
                    r,
                    w,
                    compared(
                        w.env,
                        w.module.tokenizers,
                        means::Op::Lt,
                        end_value(on, to),
                        end_value(on, Some(from)),
                    ),
                ),
    )]
    pub(super) fn disorder(&mut self, from: &When, to: Option<&When>) -> Refusal {
        proof_decl! { let ghost me = *self; }
        let start = cut_behind(&from.value);
        let end = match to {
            Some(to) => cut_behind(&to.value),
            None => "now".to_owned(),
        };
        proof! {
            assert forall|on: On, w: World| #[trigger] asked_ends(me, on, w, *from, to) implies
                cut_says(on, start@, end_value(on, Some(from))) && cut_says(on, end@, end_value(on, to)) by {
                lemma_cut_says(on, Some(from), start@);
                lemma_cut_says(on, to, end@);
            }
            lemma_cut_once(from.value@);
            if let Some(t) = to {
                lemma_cut_once(t.value@);
            } else {
                lemma_now_cut();
            }
        }
        if let Some(known) = known_order(&start, &end) {
            return known;
        }
        let first = self.end(from);
        proof_decl! { let ghost (mid, started) = (*self, first); }
        let last = match to {
            Some(to) => self.end(to),
            None => Term::now(),
        };
        proof_decl! { let ghost ended = last; }
        let before = is_before(&last, first);
        proof! {
            me.lemma_stays_after(mid, *self);
            assert forall|on: On, w: World| #[trigger] asked_ends(me, on, w, *from, to) implies refusal_says(
                Refusal::When(before),
                w,
                compared(
                    w.env,
                    w.module.tokenizers,
                    means::Op::Lt,
                    end_value(on, to),
                    end_value(on, Some(from)),
                ),
            ) by {
                mid.lemma_stays_timely(me, on, w);
                assert forall|sc: Scope| #[trigger] true_when(
                    w,
                    before,
                    sc,
                    compared(
                        w.env,
                        w.module.tokenizers,
                        means::Op::Lt,
                        end_value(on, to),
                        end_value(on, Some(from)),
                    ),
                ) by {
                    assert(asked_time(me, on, w, sc, from.value@));
                    assert(worth(w, started, sc, end_value(on, Some(from))));
                    if let Some(t) = to {
                        assert(asked_time(mid, on, w, sc, t.value@));
                    } else {
                        lemma_now_worth(w, ended, sc);
                    }
                    assert(worth(w, ended, sc, end_value(on, to)));
                }
            }
        }
        Refusal::When(before)
    }
}
