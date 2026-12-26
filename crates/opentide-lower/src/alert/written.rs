//! A rule's alert level as a module writes it.
//!
//! What is proved: if the definition reads what is written here at all, which
//! `crate::seal` and `Checked::of` hold, it reads the alert level that
//! `super::meaning` says the rule has: every setting under its key, none left out
//! and none added.

use std::time::Duration;

#[cfg(verus_keep_ghost)]
use opentide_mir::{is_form, json};
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::{get, has_key, member};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form::{self, readers};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::same_module::theorem_same_but_alert;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::duration_text;
#[cfg(verus_keep_ghost)]
use opentide_spec::std_specs::nanos;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::meaning::{
    are_all_hours, are_columns, are_days, are_guardrails, are_hours, at_most, is_alert,
    is_calendar, is_cap, is_count, is_dedup, is_number, is_payload, is_schedule, is_shown,
    is_suppression, is_time, is_trigger, is_unit, most, unstated,
};
use super::{
    Alert, Calendar, Cap, Count, Days, Dedup, Grammar, Guardrail, Hours, Schedule, Setting, Shown,
    Stops, Suppression, Unit, When,
};
#[cfg(verus_keep_ghost)]
use crate::form::Unknown;
use crate::form::{Choice, Constant, Json, Limit, Term, Value, boolean, int, list, object, text};
#[cfg(verus_keep_ghost)]
use crate::made::nodes::{by_whom, lemma_count, lemma_lasting, lemma_set};
#[cfg(verus_keep_ghost)]
use crate::made::{
    lemma_absent, lemma_there, listed, open_json, put_in, says_term, with_members, written,
};
use crate::words::{MissingKey, TriggerOp};

/// The names of keys, letter by letter.
#[cfg(verus_keep_ghost)]
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

verus! {

/// Whether a value is read as an alert level, by the readers of some depth.
#[verifier::opaque]
pub open spec fn says_alert(j: formal::Json, m: means::Alert) -> bool {
    exists|deep: nat| #[trigger] form::alert_form(readers(deep), j) == Some(m)
}

/// What is under a name once a member may have been put after the others.
spec fn then(
    of: Seq<(Seq<char>, formal::Json)>,
    key: Seq<char>,
    v: Option<formal::Json>,
    name: Seq<char>,
) -> Option<formal::Json> {
    if v is Some && name == key {
        v
    } else {
        member(of, name)
    }
}

/// What a value that may be there is written as.
spec fn maybe_json(of: Option<Json>) -> Option<formal::Json> {
    match of {
        Some(v) => Some(json(v)),
        None => None,
    }
}

/// How a setting is written: with who set it, or as one that nobody states, with
/// what the vendor shows.
spec fn is_written<T: Value>(of: Setting<T>, j: formal::Json) -> bool {
    match of {
        Setting::Is(value, who) => j == by_whom(value.formal(), who),
        Setting::Open(why, shown) => is_open(why, j) && (shown matches Some(one) ==> get(
            j,
            "example"@,
        ) == Some(one.formal())),
    }
}

/// How something that nobody states is written.
spec fn is_open(why: Unknown, j: formal::Json) -> bool {
    &&& get(j, "open"@) == Some(formal::Json::Str("any"@))
    &&& get(j, "id"@) == Some(formal::Json::Str(why.name()))
    &&& get(j, "from"@) is None
}

/// What [`open_json`] has under its names, also with an example.
proof fn lemma_open(why: Unknown)
    ensures
        ({
            let j = open_json(why, formal::Json::Str("any"@));
            &&& is_open(why, j)
            &&& forall|v: formal::Json, r: formal::Json| #[trigger]
                put_in(j, "example"@, v, r) ==> is_open(why, r)
        }),
{
    letters!["open" "id" "reason" "from" "example"];
    let all = open_json(why, formal::Json::Str("any"@))->Object_0;
    lemma_absent(all);
    lemma_there(all, 0);
    lemma_there(all, 1);
}

/// Something open is read as what nobody states.
proof fn lemma_unstated<T>(
    why: Unknown,
    j: formal::Json,
    read: spec_fn(formal::Json) -> Option<T>,
)
    requires
        is_open(why, j),
    ensures
        form::choice(j, read) matches Some(c) ==> c == unstated::<T>(why),
        form::limit(j, read) matches Some(c) ==> c == unstated::<T>(why),
{
}

proof fn lemma_time(of: Setting<Duration>, j: formal::Json, m: means::Choice<int>)
    requires
        is_written(of, j),
        form::lasting(j) == Some(m),
    ensures
        is_time(of, m),
{
    match of {
        Setting::Is(long, who) => {
            let d = crate::form::Duration(at_most(nanos(long) as int) as i64);
            assert(d.formal() == long.formal());
            lemma_lasting(d, m);
        },
        Setting::Open(why, _) => {
            reveal(form::lasting);
            lemma_unstated(why, j, |v: formal::Json| form::a_duration(v));
        },
    }
}

proof fn lemma_number(of: Setting<u32>, j: formal::Json, m: means::Choice<nat>)
    requires
        is_written(of, j),
        form::count(j) == Some(m),
    ensures
        is_number(of, m),
{
    match of {
        Setting::Is(n, _) => lemma_count(n, m),
        Setting::Open(why, _) => {
            reveal(form::count);
            lemma_unstated(why, j, |v: formal::Json| form::natural(v));
        },
    }
}

proof fn lemma_rows(of: Setting<Count>, j: formal::Json, m: means::Choice<nat>)
    requires
        is_written(of, j),
        form::count(j) == Some(m),
    ensures
        is_count(of, m),
{
    reveal(form::count);
    match of {
        Setting::Is(n, who) => {
            letters!["value" "from"];
            let all = by_whom(n.formal(), who)->Object_0;
            lemma_there(all, 0);
            lemma_there(all, 1);
        },
        Setting::Open(why, _) => {
            lemma_unstated(why, j, |v: formal::Json| form::natural(v));
        },
    }
}

/// Whether some values are read as these columns' terms.
spec fn are_written(of: Seq<String>, j: formal::Json) -> bool {
    &&& j matches formal::Json::List(all) && all.len() == of.len() && forall|i: int, x: means::Term|
        0 <= i < of.len() && #[trigger] says_term(all[i], x) ==> x == means::Term::Field(
            of[i]@,
            None,
        )
}

proof fn lemma_columns(of: Seq<String>, j: formal::Json, deep: nat, m: Seq<means::Term>)
    requires
        are_written(of, j),
        form::all_of(j, readers(deep).term) == Some(m),
    ensures
        are_columns(of, m),
{
    reveal(says_term);
    let all = j->List_0;
    assert forall|i: int| 0 <= i < of.len() implies #[trigger] m[i] == means::Term::Field(
        of[i]@,
        None,
    ) by {
        assert((readers(deep).term)(all[i]) == Some(m[i]));
        assert(says_term(all[i], m[i]));
    }
}

} // verus!
/// Puts a member after the others, where there is one.
#[verus_spec(
    ensures
        forall|name: Seq<char>| #[trigger] member(written(final(of)@), name)
            == then(written(old(of)@), key@, maybe_json(value), name),
)]
fn put(of: &mut Vec<(&'static str, Json)>, key: &'static str, value: Option<Json>) {
    if let Some(value) = value {
        proof_decl! { let ghost before = written(of@); }
        of.push((key, value));
        proof! {
            assert(written(of@) =~= before.push((key@, json(value))));
            assert(written(of@).drop_last() =~= before);
        }
    }
}

#[verus_verify]
impl<T: Value> Setting<T> {
    #[verus_spec(r =>
        ensures
            is_written(self, json(r)),
    )]
    fn limit(self) -> Json {
        match self {
            Self::Is(value, from) => Limit::by(from, value).json(),
            Self::Open(why, example) => {
                proof! { lemma_open(why); }
                Limit::any(&why, example).json()
            }
        }
    }
}

/// A setting that a rule need not say.
#[verus_spec(r =>
    ensures
        of is None ==> r is None,
        of matches Some(of) ==> r matches Some(j) && is_written(of, json(j)),
)]
fn maybe<T: Value>(of: Option<Setting<T>>) -> Option<Json> {
    match of {
        Some(of) => Some(of.limit()),
        None => None,
    }
}

#[verus_spec(r =>
    ensures
        of is None ==> r is None,
        of matches Some(of) ==> r matches Some(j) && json(j) == formal::Json::Str(of@),
)]
fn maybe_text(of: Option<&String>) -> Option<Json> {
    match of {
        Some(of) => Some(text(of)),
        None => None,
    }
}

#[verus_spec(r =>
    ensures
        are_written(of@, json(r)),
)]
fn columns(of: &[String]) -> Json {
    let mut all: Vec<Json> = Vec::with_capacity(of.len());
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            all@.len() == i,
            forall|k: int, x: means::Term| 0 <= k < i && #[trigger] says_term(json(all@[k]), x)
                ==> x == means::Term::Field(of@[k]@, None),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        all.push(Term::field(&of[i], None).json());
        i += 1;
    }
    let r = list(all);
    proof! {
        assert forall|k: int, x: means::Term| 0 <= k < of@.len() && #[trigger] says_term(json(r)->List_0[k], x)
            implies x == means::Term::Field(of@[k]@, None) by {
            assert(json(r)->List_0[k] == json(all@[k]));
        }
    }
    r
}

#[verus_verify]
impl Value for Duration {
    #[rustfmt::skip]
    verus! {

open spec fn formal(self) -> formal::Json {
    formal::Json::Str(duration_text(at_most(nanos(self) as int)))
}

} // verus!
    /// The longest a module can write where it is more: no two times of a trace
    /// are further apart.
    #[verus_spec]
    fn json(self) -> Json {
        let all = self.as_nanos();
        #[expect(
            clippy::cast_possible_truncation,
            clippy::cast_sign_loss,
            reason = "it is compared first, and a proof reads a cast"
        )]
        let kept = if all <= i64::MAX as u128 {
            all as i64
        } else {
            i64::MAX
        };
        crate::form::Duration(kept).json()
    }
}

#[verus_verify]
impl Value for Count {
    #[rustfmt::skip]
    verus! {

open spec fn formal(self) -> formal::Json {
    formal::Json::Int(at_most(self.0 as int))
}

} // verus!
    #[verus_spec]
    fn json(self) -> Json {
        #[expect(
            clippy::cast_possible_wrap,
            clippy::cast_sign_loss,
            reason = "it is compared first, and a proof reads a cast"
        )]
        let kept = if self.0 <= i64::MAX as u64 {
            self.0 as i64
        } else {
            i64::MAX
        };
        int(kept)
    }
}

#[verus_verify]
impl Calendar {
    #[verus_spec(r =>
        ensures
            form::calendar(json(r)) matches Some(m) ==> is_calendar(self, m),
    )]
    fn json(self) -> Json {
        proof_decl! { let ghost me = self; }
        let grammar = match self.grammar {
            Grammar::Cron => "cron",
            Grammar::Quartz => "quartz",
            Grammar::Rrule => "rrule",
        };
        let zone = match &self.zone {
            Ok(name) => text(name),
            Err((why, example)) => {
                proof! { lemma_open(*why); }
                Limit::<&str>::any(why, Some(example.as_str())).json()
            }
        };
        let mut of = vec![
            ("in", text(grammar)),
            ("text", text(&self.text)),
            ("zone", zone),
        ];
        proof_decl! { let ghost first = written(of@); }
        put(&mut of, "start", maybe_text(self.start.as_ref()));
        let r = object(of);
        proof! {
            letters!["in" "text" "zone" "start" "cron" "quartz" "rrule" "open"];
            lemma_absent(first);
            lemma_there(first, 0);
            lemma_there(first, 1);
            lemma_there(first, 2);
            let j = json(r);
            if let Some(m) = form::calendar(j) {
                reveal(form::calendar);
                assert(opentide_semantics::words::Word::word(m.grammar)
                    == formal::value_of(formal::Json::Str(grammar@)));
                if let Err((why, _)) = me.zone {
                    lemma_unstated(why, json(zone), |v: formal::Json| form::a_name(v));
                }
            }
        }
        r
    }
}

/// How much later the same window is read again, each time.
#[verus_spec(r =>
    ensures
        r is None <==> of@.len() == 0,
        r matches Some(j) ==> form::reruns(json(j)) matches Some(m) ==> m.len() == of@.len() && forall|i: int| 0 <= i < of@.len() ==> is_time(of@[i], #[trigger] m[i]),
)]
fn reruns(of: Vec<Setting<Duration>>) -> Option<Json> {
    if of.is_empty() {
        return None;
    }
    let mut all: Vec<Json> = Vec::with_capacity(of.len());
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            iter.seq() == of@,
            all@.len() == iter.index(),
            forall|k: int| 0 <= k < all@.len() ==> is_written(of@[k], json(#[trigger] all@[k])),
    ))]
    for one in of {
        all.push(one.limit());
    }
    let r = list(all);
    proof! {
        if let Some(m) = form::reruns(json(r)) {
            assert forall|i: int| 0 <= i < of@.len() implies is_time(of@[i], #[trigger] m[i]) by {
                assert(json(r)->List_0[i] == json(all@[i]));
                lemma_time(of@[i], json(all@[i]), m[i]);
            }
        }
    }
    Some(r)
}

#[verus_verify]
impl Schedule {
    #[verus_spec(r =>
        ensures
            form::schedule(json(r)) matches Some(m) ==> is_schedule(self, m),
    )]
    fn json(self) -> Json {
        proof_decl! { let ghost me = self; }
        let mut of = Vec::new();
        proof! {
            letters!["every" "times" "stream" "begins" "ends" "lookback" "delay" "snap" "edges" "reruns"];
            assert forall|name: Seq<char>| #[trigger] member(written(of@), name) is None by {}
        }
        let (every, times, stream) = match self.when {
            When::Every(every) => (Some(every.limit()), None, None),
            When::Times(of) => (None, Some(list(vec![of.json()])), None),
            When::Stream => (None, None, Some(boolean(true))),
        };
        put(&mut of, "every", every);
        put(&mut of, "times", times);
        put(&mut of, "stream", stream);
        put(&mut of, "begins", maybe_text(self.begins.as_ref()));
        put(&mut of, "ends", maybe_text(self.ends.as_ref()));
        put(&mut of, "lookback", maybe(self.lookback));
        put(&mut of, "delay", maybe(self.delay));
        put(&mut of, "snap", maybe(self.snap));
        put(
            &mut of,
            "edges",
            match self.edges {
                Some(edges) => Some(edges.json()),
                None => None,
            },
        );
        put(&mut of, "reruns", reruns(self.reruns));
        let r = object(of);
        proof! {
            let j = json(r);
            if let Some(m) = form::schedule(j) {
                reveal(form::schedule);
                reveal(form::timing);
                lemma_outside(j);
                if let When::Every(long) = me.when {
                    lemma_time(long, get(j, "every"@)->0, m.timing->Every_0);
                }
                if let When::Times(one) = me.when {
                    let all = get(j, "times"@)->0;
                    assert(all->List_0.len() == 1);
                    assert(form::calendar(all->List_0[0]) == Some(m.timing->Times_0[0]));
                    assert(is_calendar(one, m.timing->Times_0[0]));
                }
                if let Some(long) = me.lookback {
                    lemma_time(long, get(j, "lookback"@)->0, m.lookback->0);
                }
                if let Some(long) = me.delay {
                    lemma_time(long, get(j, "delay"@)->0, m.delay);
                }
                if let Some(long) = me.snap {
                    lemma_time(long, get(j, "snap"@)->0, m.snap);
                }
                if let Some(edges) = me.edges {
                    lemma_set(edges, m.edges);
                }
            }
        }
        r
    }
}

/// The numbers of some days.
#[verus_spec(r =>
    ensures
        r@.len() == of@.len(),
        forall|i: int| 0 <= i < of@.len() ==> json(#[trigger] r@[i]) == formal::Json::Int(of@[i] as int),
)]
fn numbers(of: &[u8]) -> Vec<Json> {
    let mut all: Vec<Json> = Vec::with_capacity(of.len());
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            all@.len() == i,
            forall|k: int| 0 <= k < i ==> json(#[trigger] all@[k]) == formal::Json::Int(of@[k] as int),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        #[expect(clippy::cast_lossless, reason = "a proof reads a cast")]
        all.push(int(of[i] as i64));
        i += 1;
    }
    all
}

#[verus_verify]
impl Hours {
    #[verus_spec(r =>
        ensures
            form::hours(json(r)) matches Some(m) ==> are_hours(self, m),
    )]
    fn json(self) -> Json {
        proof_decl! { let ghost me = self; }
        let (days, dates) = match &self.days {
            Days::Week(days) => (Some(list(numbers(days))), None),
            Days::Month(days, last) => {
                let mut dates = numbers(days);
                if *last {
                    dates.push(text("last"));
                }
                (None, Some(list(dates)))
            }
        };
        let mut of = Vec::new();
        proof! {
            letters!["days" "dates" "from" "to" "zone" "last"];
            assert forall|name: Seq<char>| #[trigger] member(written(of@), name) is None by {}
        }
        put(&mut of, "days", days);
        put(&mut of, "dates", dates);
        put(&mut of, "from", Some(text(&self.from)));
        put(&mut of, "to", Some(text(&self.to)));
        put(&mut of, "zone", Some(text(&self.zone)));
        let r = object(of);
        proof! {
            let j = json(r);
            if let Some(m) = form::hours(j) {
                reveal(form::hours);
                reveal(form::starting_days);
                reveal(form::day);
                reveal(form::month_day);
                match me.days {
                    Days::Week(days) => {
                        let all = get(j, "days"@)->0->List_0;
                        let got = m.days->OfWeek_0;
                        assert forall|i: int| 0 <= i < days@.len() implies #[trigger] got[i] == days@[i] as nat by {
                            assert(form::day(all[i]) == Some(got[i]));
                        }
                    },
                    Days::Month(days, last) => {
                        let all = get(j, "dates"@)->0->List_0;
                        let got = m.days->OfMonth_0;
                        assert forall|i: int| 0 <= i < days@.len() implies #[trigger] got[i]
                            == means::MonthDay::Nth(days@[i] as nat) by {
                            assert(form::month_day(all[i]) == Some(got[i]));
                        }
                        if last {
                            let i = days@.len() as int;
                            assert(form::month_day(all[i]) == Some(got[i]));
                        }
                    },
                }
            }
        }
        r
    }
}

/// The hours that a rule may alert in, where it has any.
#[verus_spec(r =>
    ensures
        r is None <==> of@.len() == 0,
        r matches Some(j) ==> form::all_hours(json(j)) matches Some(m) ==> are_all_hours(of@, Some(m)),
)]
fn all_hours(of: Vec<Hours>) -> Option<Json> {
    if of.is_empty() {
        return None;
    }
    let mut all: Vec<Json> = Vec::with_capacity(of.len());
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            iter.seq() == of@,
            all@.len() == iter.index(),
            forall|k: int, m: means::Hours| 0 <= k < all@.len() && form::hours(json(all@[k])) == Some(m)
                ==> #[trigger] are_hours(of@[k], m),
    ))]
    for one in of {
        all.push(one.json());
    }
    let r = list(all);
    proof! {
        if let Some(m) = form::all_hours(json(r)) {
            assert forall|i: int| 0 <= i < of@.len() implies are_hours(of@[i], #[trigger] m[i]) by {
                assert(json(r)->List_0[i] == json(all@[i]));
                assert(form::hours(json(all@[i])) == Some(m[i]));
            }
        }
    }
    Some(r)
}

#[verus_verify]
impl Dedup {
    #[verus_spec(r =>
        ensures
            forall|deep: nat| (#[trigger] form::dedup(readers(deep), json(r))) matches Some(m) ==> is_dedup(Some(self), Some(m)),
    )]
    fn json(self) -> Json {
        proof_decl! { let ghost me = self; }
        let mut of = Vec::new();
        proof! {
            letters!["by" "for" "open_for" "at_most" "events"];
            assert forall|name: Seq<char>| #[trigger] member(written(of@), name) is None by {}
        }
        match self {
            Self::Events => {
                put(&mut of, "by", Some(text("events")));
                put(&mut of, "for", Some(null()));
            }
            Self::Columns(by, lasts) => {
                put(&mut of, "by", Some(columns(&by)));
                put(
                    &mut of,
                    "for",
                    Some(match lasts {
                        Some(lasts) => lasts.limit(),
                        None => null(),
                    }),
                );
            }
            Self::Open {
                open_for,
                at_most,
                by,
            } => {
                put(&mut of, "open_for", Some(open_for.limit()));
                put(&mut of, "at_most", Some(at_most.limit()));
                put(&mut of, "by", Some(columns(&by)));
            }
        }
        let r = object(of);
        proof! {
                    let j = json(r);
                    assert forall|deep: nat| (#[trigger] form::dedup(readers(deep), j)) matches Some(m) ==> is_dedup(Some(me), Some(m)) by {
        if let Some(m) = form::dedup(readers(deep), j) {
                        reveal(form::dedup);
                        match me {
                            Dedup::Events => {},
                            Dedup::Columns(by, lasts) => {
                                lemma_columns(by@, get(j, "by"@)->0, deep, m->SameValues_0);
                                if let Some(long) = lasts {
                                    lemma_time(long, get(j, "for"@)->0, m->SameValues_1->0);
                                }
                            },
                            Dedup::Open { open_for, at_most, by } => {
                                lemma_columns(by@, get(j, "by"@)->0, deep, m->Joins_2);
                                lemma_time(open_for, get(j, "open_for"@)->0, m->Joins_0);
                                lemma_time(at_most, get(j, "at_most"@)->0, m->Joins_1->0);
                            },
                        }
                    }
        }
                }
        r
    }
}

#[verus_verify]
impl Suppression {
    #[verus_spec(r =>
        ensures
            forall|deep: nat| (#[trigger] form::suppression(readers(deep), json(r))) matches Some(m) ==> is_suppression(Some(self), Some(m)),
    )]
    fn json(self) -> Json {
        proof_decl! { let ghost me = self; }
        let missing = if self.by.is_empty() {
            None
        } else {
            Some(match &self.missing_key {
                Ok(it) => it.json(),
                Err(why) => {
                    proof! { lemma_open(*why); }
                    Choice::<MissingKey>::any(why).json()
                }
            })
        };
        let mut of = Vec::new();
        proof! {
            letters!["for" "by" "what" "missing_key" "list_key" "alert" "notification"];
            assert forall|name: Seq<char>| #[trigger] member(written(of@), name) is None by {}
        }
        put(&mut of, "for", Some(self.lasts.limit()));
        put(&mut of, "by", Some(columns(&self.by)));
        put(
            &mut of,
            "what",
            Some(text(match self.stops {
                Stops::Alert => "alert",
                Stops::Notification => "notification",
            })),
        );
        put(&mut of, "missing_key", missing);
        let r = object(of);
        proof! {
                    let j = json(r);
                    assert forall|deep: nat| (#[trigger] form::suppression(readers(deep), j)) matches Some(m) ==> is_suppression(Some(me), Some(m)) by {
        if let Some(m) = form::suppression(readers(deep), j) {
                        reveal(form::suppression);
                        reveal(form::keyed_by);
                        lemma_time(me.lasts, get(j, "for"@)->0, m.0);
                        lemma_columns(me.by@, get(j, "by"@)->0, deep, m.1.terms);
                        if me.by@.len() > 0 {
                            match me.missing_key {
                                Ok(it) => lemma_set(it, m.1.missing->0),
                                Err(why) => lemma_unstated(
                                    why,
                                    get(j, "missing_key"@)->0,
                                    |v: formal::Json| form::word_of::<MissingKey>(v),
                                ),
                            }
                        }
                    }
        }
                }
        r
    }
}

#[verus_verify]
impl Cap {
    #[verus_spec(r =>
        ensures
            forall|deep: nat| (#[trigger] form::cap(readers(deep), json(r))) matches Some(m) ==> is_cap(Some(self), Some(m)),
    )]
    fn json(self) -> Json {
        proof_decl! { let ghost me = self; }
        let r = object(vec![("n", self.n.limit()), ("past", self.past.json())]);
        proof! {
                    letters!["n" "per" "order" "past"];
                    let j = json(r);
                    lemma_absent(j->Object_0);
                    lemma_there(j->Object_0, 0);
                    lemma_there(j->Object_0, 1);
                    assert forall|deep: nat| (#[trigger] form::cap(readers(deep), j)) matches Some(m) ==> is_cap(Some(me), Some(m)) by {
        if let Some(m) = form::cap(readers(deep), j) {
                        reveal(form::cap);
                        lemma_number(me.n, get(j, "n"@)->0, m.n);
                        lemma_set(me.past, m.past);
                    }
        }
                }
        r
    }
}

/// What the number of rows has to be.
#[verus_spec(r =>
    ensures
        form::trigger(json(r)) matches Some(m) ==> is_trigger(Some((op, count)), m),
)]
fn trigger(op: TriggerOp, count: Setting<Count>) -> Json {
    let r = object(vec![("op", op.json()), ("count", count.limit())]);
    proof! {
        letters!["op" "count"];
        let j = json(r);
        lemma_there(j->Object_0, 0);
        lemma_there(j->Object_0, 1);
        if let Some(m) = form::trigger(j) {
            reveal(form::trigger);
            lemma_rows(count, get(j, "count"@)->0, m.1);
            lemma_set(op, means::Choice::Set(m.0));
        }
    }
    r
}

/// The columns for whose values an alert uses up its rows.
#[verus_spec(r =>
    ensures
        forall|deep: nat| (#[trigger] form::consumes(readers(deep), json(r))) matches Some(m) ==> are_columns(per@, m),
)]
fn consumes(per: &[String]) -> Json {
    let r = object(vec![("per", columns(per))]);
    proof! {
            let j = json(r);
            lemma_there(j->Object_0, 0);
            assert forall|deep: nat| (#[trigger] form::consumes(readers(deep), j)) matches Some(m) ==> are_columns(per@, m) by {
    if let Some(m) = form::consumes(readers(deep), j) {
                reveal(form::consumes);
                lemma_columns(per@, get(j, "per"@)->0, deep, m);
            }
    }
        }
    r
}

#[verus_verify]
impl Guardrail {
    #[verus_spec(r =>
        ensures
            form::guardrail(json(r)) matches Some(m) ==> are_guardrails(seq![self], seq![m]),
    )]
    fn json(self) -> Json {
        proof_decl! { let ghost me = self; }
        let r = object(vec![("n", self.n.limit()), ("per", self.per.limit())]);
        proof! {
            letters!["n" "per" "of"];
            let j = json(r);
            lemma_absent(j->Object_0);
            lemma_there(j->Object_0, 0);
            lemma_there(j->Object_0, 1);
            if let Some(m) = form::guardrail(j) {
                reveal(form::guardrail);
                lemma_number(me.n, get(j, "n"@)->0, m.0);
                lemma_time(me.per, get(j, "per"@)->0, m.1);
            }
        }
        r
    }
}

/// What turns a rule off, where anything does.
#[verus_spec(r =>
    ensures
        r is None <==> of@.len() == 0,
        r matches Some(j) ==> form::guardrails(json(j)) matches Some(m) ==> are_guardrails(of@, m),
)]
fn guardrails(of: Vec<Guardrail>) -> Option<Json> {
    if of.is_empty() {
        return None;
    }
    let mut all: Vec<Json> = Vec::with_capacity(of.len());
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            iter.seq() == of@,
            all@.len() == iter.index(),
            forall|k: int, m: (means::Choice<nat>, means::Choice<int>, Option<Seq<char>>)|
                0 <= k < all@.len() && form::guardrail(json(all@[k])) == Some(m)
                    ==> #[trigger] are_guardrails(seq![of@[k]], seq![m]),
    ))]
    for one in of {
        all.push(one.json());
    }
    let r = list(all);
    proof! {
        if let Some(m) = form::guardrails(json(r)) {
            assert forall|i: int| 0 <= i < of@.len() implies is_number(of@[i].n, (#[trigger] m[i]).0)
                && is_time(of@[i].per, m[i].1) && m[i].2 is None by {
                assert(json(r)->List_0[i] == json(all@[i]));
                assert(form::guardrail(json(all@[i])) == Some(m[i]));
                assert(are_guardrails(seq![of@[i]], seq![m[i]]));
                assert(seq![m[i]][0] == m[i]);
            }
        }
    }
    Some(r)
}

/// What an alert shows, under its name.
#[verus_spec(r =>
    ensures
        json(r) matches formal::Json::List(two) && two.len() == 2 && two[0] == formal::Json::Str(name@)
            && forall|x: means::Term| #[trigger] says_term(two[1], x) ==> is_shown(of, x),
)]
fn shown(name: &str, of: Shown) -> Json {
    let term = match of {
        Shown::Column(column) => Term::field(&column, None),
        Shown::Text(words) => Term::constant(Constant::Text(words)),
        Shown::Unreachable => Term::constant(Constant::Missing),
    };
    list(vec![text(name), term.json()])
}

/// What an alert shows, where it shows anything.
#[verus_spec(r =>
    ensures
        r is None <==> of@.len() == 0,
        r matches Some(j) ==> forall|deep: nat| (#[trigger] form::pairs(json(j), readers(deep).term)) matches Some(m) ==> is_payload(of@, m),
)]
fn payload(of: Vec<(String, Shown)>) -> Option<Json> {
    if of.is_empty() {
        return None;
    }
    let mut all: Vec<Json> = Vec::with_capacity(of.len());
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            iter.seq() == of@,
            all@.len() == iter.index(),
            forall|k: int| 0 <= k < all@.len() ==> is_pair(of@[k], json(#[trigger] all@[k])),
    ))]
    for (name, what) in of {
        all.push(shown(&name, what));
    }
    let r = list(all);
    proof! {
            reveal(says_term);
            assert forall|deep: nat| (#[trigger] form::pairs(json(r), readers(deep).term)) matches Some(m) ==> is_payload(of@, m) by {
    if let Some(m) = form::pairs(json(r), readers(deep).term) {
                assert forall|i: int| 0 <= i < of@.len() implies (#[trigger] m[i]).0 == of@[i].0@
                    && is_shown(of@[i].1, m[i].1) by {
                    let two = json(r)->List_0[i];
                    assert(two == json(all@[i]));
                    assert((readers(deep).term)(two->List_0[1]) == Some(m[i].1));
                    assert(says_term(two->List_0[1], m[i].1));
                }
            }
    }
        }
    Some(r)
}

#[verus_spec(r =>
    ensures
        json(r) == formal::Json::Null,
)]
fn null() -> Json {
    Json {
        at: 0,
        kind: opentide_mir::Kind::Null,
    }
}

#[verus_verify]
impl Alert {
    /// The value of a module's key `alert`.
    #[verus_spec(r =>
        ensures
            json(r) is Object,
            forall|m: means::Alert| #[trigger] says_alert(json(r), m) ==> is_alert(self, m),
    )]
    pub(crate) fn json(self) -> Json {
        proof_decl! { let ghost me = self; }
        let (unit, by) = match &self.unit {
            Unit::Run => ("run", None),
            Unit::Row => ("row", None),
            Unit::Event => ("event", None),
            Unit::Group(by) => ("group", Some(columns(by))),
        };
        let mut of = Vec::new();
        proof! {
            letters!["schedule" "unit" "group_by" "active" "trigger" "cap" "dedup" "consumes" "suppression" "guardrails" "payload"];
            letters!["run" "row" "event" "group"];
            assert forall|name: Seq<char>| #[trigger] member(written(of@), name) is None by {}
        }
        put(&mut of, "schedule", Some(self.schedule.json()));
        put(&mut of, "unit", Some(text(unit)));
        put(&mut of, "group_by", by);
        put(&mut of, "active", all_hours(self.active));
        put(
            &mut of,
            "trigger",
            match self.trigger {
                Some((op, count)) => Some(trigger(op, count)),
                None => None,
            },
        );
        put(
            &mut of,
            "cap",
            match self.cap {
                Some(cap) => Some(cap.json()),
                None => None,
            },
        );
        put(
            &mut of,
            "dedup",
            match self.dedup {
                Some(dedup) => Some(dedup.json()),
                None => None,
            },
        );
        put(
            &mut of,
            "consumes",
            match &self.consumes {
                Some(per) => Some(consumes(per)),
                None => None,
            },
        );
        put(
            &mut of,
            "suppression",
            match self.suppression {
                Some(suppression) => Some(suppression.json()),
                None => None,
            },
        );
        put(&mut of, "guardrails", guardrails(self.guardrails));
        put(&mut of, "payload", payload(self.payload));
        let r = object(of);
        proof! {
            let j = json(r);
            assert forall|m: means::Alert| #[trigger] says_alert(j, m) implies is_alert(me, m) by {
                reveal(says_alert);
                let deep = choose|deep: nat| #[trigger] form::alert_form(readers(deep), j) == Some(m);
                reveal(form::alert_form);
                assert(is_schedule(me.schedule, m.schedule));
                assert(opentide_semantics::words::Word::word(m.unit)
                    == formal::value_of(formal::Json::Str(unit@)));
                if let Unit::Group(by) = me.unit {
                    lemma_columns(by@, get(j, "group_by"@)->0, deep, m.group_by);
                }
            }
        }
        r
    }
}

verus! {

/// Whether a list of two is what an alert shows, under its name.
spec fn is_pair(of: (String, Shown), j: formal::Json) -> bool {
    j matches formal::Json::List(two) && two.len() == 2 && two[0] == formal::Json::Str(of.0@)
        && forall|x: means::Term| #[trigger] says_term(two[1], x) ==> is_shown(of.1, x)
}

/// A name outside the list that an object keeps to is under nothing.
proof fn lemma_outside(j: formal::Json)
    ensures
        forall|keys: Seq<Seq<char>>, name: Seq<char>|
            #![trigger form::exactly(j, keys), get(j, name)]
            form::exactly(j, keys) && !keys.contains(name) ==> get(j, name) is None,
{
    reveal(form::exactly);
    let of = j->Object_0;
    assert forall|keys: Seq<Seq<char>>, name: Seq<char>|
        #![trigger form::exactly(j, keys), get(j, name)]
        form::exactly(j, keys) && !keys.contains(name) implies get(j, name) is None by {
        lemma_absent(of);
    }
}

/// A form that has, in place of what another has under `alert`, an object, is that
/// of the same module but for its alert level, which the object is read as.
pub proof fn lemma_rule_around(
    j: formal::Json,
    m: means::Module,
    k: formal::Json,
    n: means::Module,
)
    requires
        is_form(j, m),
        is_form(k, n),
        get(k, "alert"@) is Some,
        get(k, "alert"@)->0 is Object,
        forall|name: Seq<char>| name != "alert"@ ==> #[trigger] get(k, name) == get(j, name),
    ensures
        n == (means::Module { alert: n.alert, ..m }),
        n.alert matches Some(rule) && says_alert(get(k, "alert"@)->0, rule),
{
    reveal(is_form);
    theorem_same_but_alert(j, k);
    reveal(form::module_of);
    reveal(says_alert);
}

} // verus!
