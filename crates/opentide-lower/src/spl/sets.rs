//! What the proof of the window's two ends in `window.rs` says: the ends that its terms set, and
//! that the start stops the run where Splunk fails the search.
//!
//! Only ghost code: a normal build has none of it.
use vstd::prelude::*;

use super::Lowering;
use super::meaning::On;
use super::meaning::terms::{self, counting};
use super::plain::{Search, When};
use super::refusals::{
    all_worth, asked_ends, end_value, halts, read_word, refusal_says, some_refused,
};
use super::refused::Refusal;
use super::times::{
    asked_name, asked_time, end_read, lemma_end_read, past_digits, reachable, white_refused,
};
use super::windowed::{
    answers_bound, ends_are, is_bound, lemma_beside_missing, lemma_beside_none, lemma_beside_times,
    lemma_from_is, lemma_own_names, lemma_to_is, window_asked,
};
use crate::form::Term;
use crate::indexed::compared;
use crate::told::worth;
use opentide_semantics::env::{Env, Scope, Site};
use opentide_semantics::meaning::{World, time_or_missing};
use opentide_semantics::module as means;
use opentide_semantics::value::{Text, Value as Held};

verus! {

/// Whether the start that is given has this value: where only an end is, there is none, and where
/// neither is, it is the run's.
pub(super) open spec fn starts_with(
    w: World,
    from: Option<Term>,
    to: Option<Term>,
    v: Held,
) -> bool {
    match from {
        Some(t) => all_worth(w, t, v),
        None => if to is None {
            v == time_or_missing(w.run.start)
        } else {
            v is Missing
        },
    }
}

/// What the ends are that stop the run where Splunk refuses the window.
pub(super) open spec fn failing_says(
    refused: Refusal,
    from: Option<Term>,
    to: Option<Term>,
    r: (Option<Term>, Option<Term>),
) -> bool {
    if refused is Never {
        r == (from, to)
    } else {
        &&& r.0 is Some
        &&& r.1 is Some
        &&& forall|w: World| #[trigger] refusal_says(refused, w, true) ==> halts(w, r.0->0)
        &&& forall|w: World, v: Held|
            #![trigger refusal_says(refused, w, false), starts_with(w, from, to, v)]
            refusal_says(refused, w, false) && starts_with(w, from, to, v) && is_bound(v)
                ==> all_worth(w, r.0->0, v)
        &&& to matches Some(t) ==> r.1 == Some(t)
        &&& to is None ==> forall|w: World| #[trigger]
            all_worth(w, r.1->0, time_or_missing(w.run.end))
    }
}

/// The words of a window of `_time` are none of the time of indexing.
pub(super) proof fn lemma_no_index_words()
    ensures
        !terms::by_index("earliest"@),
        !terms::by_index("latest"@),
{
    reveal_strlit("_index_earliest");
    reveal_strlit("_index_latest");
    reveal_strlit("earliest");
    reveal_strlit("latest");
}

/// They are words that are read.
pub(super) proof fn lemma_known_words()
    ensures
        terms::known_word("earliest"@),
        terms::known_word("latest"@),
{
}

/// Splunk fails the search where it refuses a value, or the start is after the end.
pub(super) proof fn lemma_fails_is(on: On, of: Search, last: bool)
    ensures
        terms::window_fails(on, of, last) == (some_refused(on, of.times@, of.times@.len() as int)
            || terms::start_after_end(on, of, last)),
{
    let times = of.times@;
    if some_refused(on, times, times.len() as int) {
        let i = choose|i: int|
            0 <= i < times.len() && read_word(#[trigger] times[i]) && terms::refused(
                on,
                times[i].value@,
            );
        assert(terms::known_word(times[i].word@) || terms::by_index(times[i].word@));
    }
    if exists|i: int|
        0 <= i < times.len() && (terms::known_word((#[trigger] times[i]).word@) || terms::by_index(
            times[i].word@,
        )) && terms::refused(on, times[i].value@) {
        let i = choose|i: int|
            0 <= i < times.len() && (terms::known_word((#[trigger] times[i]).word@)
                || terms::by_index(times[i].word@)) && terms::refused(on, times[i].value@);
        assert(read_word(times[i]));
    }
}

/// The term that counts of a word is one that is written.
pub(super) open spec fn counts(
    times: Seq<When>,
    word: Text,
    last: bool,
    of: Option<&When>,
) -> bool {
    match of {
        Some(t) => t.word@ == word && counting(times, word, last, times.len() as int) == Some(
            t.value@,
        ) && exists|k: int| 0 <= k < times.len() && times[k] == *t,
        None => counting(times, word, last, times.len() as int) is None,
    }
}

/// The value of an end, as the lowering reads it and as the meaning has it: they are the same
/// where Splunk does not refuse it, and it is a time where it does but for what is refused in
/// every run.
proof fn lemma_one_end(on: On, t: When, word: Text)
    requires
        t.word@ == word,
        word == "earliest"@ || word == "latest"@,
        reachable(on, t.value@),
        !white_refused(t.value@),
        !past_digits(t.value@),
    ensures
        end_value(on, Some(&t)) == end_read(on, word, t.value@),
        !terms::refused(on, t.value@) ==> end_read(on, word, t.value@) == terms::end_of(
            on,
            word,
            t.value@,
        ),
        terms::refused(on, t.value@) ==> end_read(on, word, t.value@) is Time,
{
    lemma_own_names();
    if !terms::refused(on, t.value@) {
        lemma_end_read(on, word, t.value@);
    }
}

/// Whether an `earliest` counts that is not `0`.
pub(super) open spec fn has_start(earliest: Option<&When>) -> bool {
    earliest matches Some(t) && !terms::all_time(t.value@)
}

/// The start that the lowering makes, before it stops the run.
pub(super) open spec fn start_is(
    w: World,
    on: On,
    last: bool,
    earliest: Option<&When>,
    from: Option<Term>,
) -> bool {
    match earliest {
        None => from is None,
        Some(t) => if !terms::all_time(t.value@) {
            from matches Some(x) && all_worth(w, x, end_read(on, "earliest"@, t.value@))
        } else if last {
            from is None
        } else {
            from matches Some(x) && all_worth(w, x, Held::Missing)
        },
    }
}

/// The end that it makes.
pub(super) open spec fn finish_is(
    w: World,
    on: On,
    last: bool,
    earliest: Option<&When>,
    latest: Option<&When>,
    to: Option<Term>,
) -> bool {
    match latest {
        Some(t) => to matches Some(x) && all_worth(
            w,
            x,
            if last && terms::all_time(t.value@) && !has_start(earliest) {
                Held::Missing
            } else {
                end_read(on, "latest"@, t.value@)
            },
        ),
        None => if !has_start(earliest) {
            to is None
        } else if last {
            to matches Some(x) && all_worth(w, x, Held::Missing)
        } else {
            to matches Some(x) && all_worth(w, x, Held::Time(w.run.now))
        },
    }
}

/// Whether the end is before the start, as the module compares them.
pub(super) open spec fn out_of_order(w: World, on: On, from: When, to: Option<&When>) -> bool {
    compared(
        w.env,
        w.module.tokenizers,
        means::Op::Lt,
        end_value(on, to),
        end_value(on, Some(&from)),
    )
}

/// The two ends that are made of a start, an end and what the run fails on are those of the
/// search's window.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_ends_made(
    on: On,
    w: World,
    of: Search,
    last: bool,
    earliest: Option<&When>,
    latest: Option<&When>,
    refusals: Refusal,
    disorder: Refusal,
    failed: Refusal,
    from: Option<Term>,
    to: Option<Term>,
    r: (Option<Term>, Option<Term>),
)
    requires
        !terms::window_replaced(of),
        !terms::tstats_unmeasured(of, last),
        on.now == w.run.now,
        answers_bound(on, of, last),
        forall|i: int| 0 <= i < of.times@.len() ==> reachable(on, (#[trigger] of.times@[i]).value@),
        counts(of.times@, "earliest"@, last, earliest),
        counts(of.times@, "latest"@, last, latest),
        !(refusals is Always) ==> forall|i: int|
            0 <= i < of.times@.len() && read_word(#[trigger] of.times@[i]) ==> !white_refused(
                of.times@[i].value@,
            ) && !past_digits(of.times@[i].value@),
        refusal_says(refusals, w, some_refused(on, of.times@, of.times@.len() as int)),
        if !(refusals is Always) && has_start(earliest) && !(last && latest is None) {
            !(end_value(on, earliest) is List) ==> refusal_says(
                disorder,
                w,
                out_of_order(w, on, *earliest->0, latest),
            )
        } else {
            disorder is Never
        },
        forall|a: bool, b: bool|
            #![trigger refusal_says(refusals, w, a), refusal_says(disorder, w, b)]
            refusal_says(refusals, w, a) && refusal_says(disorder, w, b) ==> refusal_says(
                failed,
                w,
                a || b,
            ),
        start_is(w, on, last, earliest, from),
        finish_is(w, on, last, earliest, latest, to),
        failing_says(failed, from, to, r),
    ensures
        ends_are(w, on, of, last, r.0, r.1),
{
    let times = of.times@;
    let so = some_refused(on, times, times.len() as int);
    lemma_fails_is(on, of, last);
    lemma_from_is(on, of, last);
    lemma_to_is(on, of, last);
    lemma_known_words();
    if refusals is Always {
        assert(refusal_says(disorder, w, false));
        assert(refusal_says(failed, w, so || false));
        assert(refusal_says(failed, w, true));
    } else {
        if let Some(t) = earliest {
            let k = choose|k: int| 0 <= k < times.len() && times[k] == *t;
            assert(read_word(times[k]));
            lemma_one_end(on, *t, "earliest"@);
            assert(terms::refused(on, times[k].value@) ==> so);
        }
        if let Some(t) = latest {
            let k = choose|k: int| 0 <= k < times.len() && times[k] == *t;
            assert(read_word(times[k]));
            lemma_one_end(on, *t, "latest"@);
            assert(terms::refused(on, times[k].value@) ==> so);
        }
        let ordered = has_start(earliest) && !(last && latest is None);
        let b = ordered && out_of_order(w, on, *earliest->0, latest);
        assert(refusal_says(disorder, w, b));
        assert(refusal_says(failed, w, so || b));
        if so {
            assert(refusal_says(failed, w, true));
        } else {
            assert(b == terms::start_after_end(on, of, last)) by {
                if ordered {
                    lemma_order_read(w, end_value(on, latest), end_value(on, earliest));
                }
            }
            if b {
                assert(refusal_says(failed, w, true));
            } else {
                assert(refusal_says(failed, w, false));
                let (fv, tv, _) = terms::time_ends(on, w.run, of, last);
                assert(is_bound(fv));
                assert(starts_with(w, from, to, fv));
            }
        }
    }
}

/// Of two bounds, one is before the other where both are times and it is.
proof fn lemma_order_read(w: World, one: Held, other: Held)
    requires
        is_bound(one),
        is_bound(other),
    ensures
        compared(w.env, w.module.tokenizers, means::Op::Lt, one, other) == (one matches Held::Time(
            a,
        ) && other matches Held::Time(b) && a < b),
{
    let own = w.module.tokenizers;
    match (one, other) {
        (Held::Time(a), Held::Time(b)) => lemma_beside_times(w.env, own, a, b),
        (Held::Time(a), _) => lemma_beside_none(w.env, own, a),
        _ => lemma_beside_missing(w.env, own, means::Op::Lt, other),
    }
}

} // verus!
