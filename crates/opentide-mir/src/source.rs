//! The rows of a source: the events of some names whose time is in a window
//! (specs/mir.md, "Plans").

use std::sync::Arc;

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::env as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::{first_in, last_in};
#[cfg(verus_keep_ghost)]
use opentide_semantics::nodes::{event_row, fits_name, named, source, stored};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{self, glob, starts};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value as Means, one as means_one, with};
use opentide_semantics::words::{Clock, Edges};

use crate::behind::Behind;
use crate::budget::Budget;
use crate::constant::set;
#[cfg(verus_keep_ghost)]
use crate::given::Lacks;
use crate::given::{Ended, Row};
use crate::keyed::{again, one};
use crate::matching::{Piece, matches};
#[cfg(verus_keep_ghost)]
use crate::matching::{piece_of, pieces_of};
use crate::read::characters;
use crate::schedule::Trace;
use crate::size::row_bytes;
use crate::table::Line;
#[cfg(verus_keep_ghost)]
use crate::table::{ids_of, line_of, lines_of};
use crate::value::Value;
#[cfg(verus_keep_ghost)]
use crate::value::{record_of, value_of};
#[cfg(verus_keep_ghost)]
use crate::view::names_of;

/// "An **event** has an identity, a source, a time it happened, a time it
/// became searchable, and fields."
#[verus_verify]
pub struct Event {
    /// "Equal for two rows exactly when they are the same event."
    pub id: String,
    /// "The name of the source it is read from."
    pub source: String,
    /// "When the event happened", in nanoseconds since the epoch.
    pub time: i64,
    /// "When it became searchable."
    pub arrived: i64,
    /// Its fields.
    pub fields: Row,
}

/// The bytes of the rows that all runs may share. They come on top of what an
/// evaluation may hold: each run counts those that it reads, and a trace that
/// one run can read is not refused because there are two.
#[verus_verify]
const MOST_SHARED: u64 = 1 << 26;

/// What every run that sees an event has of it, made once.
#[verus_verify]
pub(crate) struct Shared {
    /// Its identity.
    pub(crate) behind: Behind,
    /// Its row, where the runs share it.
    pub(crate) row: Option<Arc<Row>>,
}

/// An event that a run sees.
#[verus_verify]
pub(crate) struct Seen<'a> {
    /// The event.
    of: &'a Event,
    /// What all runs have of it.
    shared: &'a Shared,
}

verus! {

/// An event, to the definition.
pub open spec fn event_of(of: Event) -> formal::Event {
    formal::Event {
        id: of.id@,
        source: of.source@,
        time: of.time as int,
        arrived: of.arrived as int,
        fields: record_of(of.fields),
    }
}

/// Some events, likewise.
pub open spec fn events_of(of: Seq<Event>) -> Seq<formal::Event> {
    of.map_values(|v: Event| event_of(v))
}

/// Whether this is the identity of an event, and its row.
pub open(crate) spec fn is_shared(of: Shared, event: Event) -> bool {
    &&& of.behind.ids() == Set::<Text>::empty().insert(event.id@)
    &&& of.row matches Some(row) ==> record_of(*row) == event_row(event_of(event))
}

/// Whether these are the identities and the rows of those events.
pub open(crate) spec fn are_shared(of: Seq<Shared>, events: Seq<Event>) -> bool {
    &&& of.len() == events.len()
    &&& forall|i: int| 0 <= i < of.len() ==> is_shared(#[trigger] of[i], events[i])
}

/// The same of those a run sees, which the trace has.
pub open(crate) spec fn seen_of(of: Seq<Seen<'_>>) -> Seq<formal::Event> {
    of.map_values(|v: Seen<'_>| v.means())
}

#[expect(
    clippy::elidable_lifetime_names,
    reason = "Verus wants the name for the type invariant"
)]
impl<'a> Seen<'a> {
    /// The identity and the row are the event's.
    #[verifier::type_invariant]
    closed spec fn wf(self) -> bool {
        is_shared(*self.shared, *self.of)
    }

    /// The event, to the definition.
    pub closed spec fn means(self) -> formal::Event {
        event_of(*self.of)
    }
}

/// The parts of a name with `*` in it.
pub open(crate) spec fn name_pieces(p: Text) -> Seq<text::Piece> {
    p.map_values(
        |c: char|
            if c == '*' {
                text::Piece::Run
            } else {
                text::Piece::Is(seq![c])
            },
    )
}

/// A name fits when the text matches its parts.
proof fn lemma_fits(p: Text, s: Text)
    ensures
        fits_name(p, s) == glob(s, name_pieces(p)),
    decreases p.len(), s.len(),
{
    if p.len() > 0 {
        assert(name_pieces(p).skip(1) =~= name_pieces(p.skip(1)));
        lemma_fits(p.skip(1), s);
        if s.len() > 0 {
            lemma_fits(p, s.skip(1));
            lemma_fits(p.skip(1), s.skip(1));
        }
        if p[0] != '*' {
            let c = seq![p[0]];
            assert(starts(s, c) == (s.len() > 0 && s[0] == p[0])) by {
                if s.len() > 0 {
                    assert(s.take(1) =~= seq![s[0]]);
                    assert(c[0] == p[0]);
                    assert(s.take(1)[0] == s[0]);
                }
            }
        }
    }
}

} // verus!

/// The parts of a name, from a place on.
#[verus_spec(r =>
    requires
        from <= p@.len(),
    ensures
        pieces_of(r@) == name_pieces(p@.skip(from as int)),
)]
#[expect(clippy::vec_init_then_push, reason = "`vec!` has no specification")]
fn parts(p: &[char], from: usize) -> Vec<Piece> {
    let mut all: Vec<Piece> = Vec::with_capacity(p.len());
    let mut i: usize = from;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= i <= p@.len(),
            all@.len() == i - from,
            forall|k: int| 0 <= k < all@.len() ==> piece_of(#[trigger] all@[k]) == name_pieces(
                p@.skip(from as int),
            )[k],
        decreases p@.len() - i,
    ))]
    while i < p.len() {
        if p[i] == '*' {
            all.push(Piece::Run);
        } else {
            let mut only: Vec<char> = Vec::new();
            only.push(p[i]);
            proof! { assert(only@ =~= seq![p@[i as int]]); }
            all.push(Piece::Is(only));
        }
        i += 1;
    }
    proof! { assert(pieces_of(all@) =~= name_pieces(p@.skip(from as int))); }
    all
}

/// Whether a name fits a pattern, in which "`*` is any run of characters".
#[verus_spec(r =>
    ensures
        r == fits_name(pattern@, name@),
)]
pub(crate) fn like(pattern: &str, name: &str) -> bool {
    let (pattern, name) = (characters(pattern), characters(name));
    proof! {
        assert(pattern@.skip(0) =~= pattern@);
        lemma_fits(pattern@, name@);
    }
    matches(name.as_slice(), &parts(pattern.as_slice(), 0))
}

/// A name of a source: whether it leaves out what it matches, and its parts.
#[verus_verify]
pub(crate) struct Named {
    /// Whether it starts with `-`.
    pub(crate) out: bool,
    /// Its parts, without that.
    pub(crate) parts: Vec<Piece>,
}

verus! {

/// Whether this is a name, read.
pub open(crate) spec fn is_named(of: Named, name: Text) -> bool {
    &&& of.out == (name.len() > 0 && name[0] == '-')
    &&& pieces_of(of.parts@) == name_pieces(
        if of.out {
            name.skip(1)
        } else {
            name
        },
    )
}

/// Whether these are some names, read.
pub open(crate) spec fn all_named(of: Seq<Named>, names: Seq<Text>) -> bool {
    &&& of.len() == names.len()
    &&& forall|i: int| 0 <= i < of.len() ==> is_named(#[trigger] of[i], names[i])
}

} // verus!

/// The names of a source, read.
#[verus_spec(r =>
    ensures
        all_named(r@, names_of(*names)),
)]
pub(crate) fn read_names(names: &Vec<String>) -> Vec<Named> {
    let mut all: Vec<Named> = Vec::with_capacity(names.len());
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= names@.len(),
            all@.len() == i,
            forall|k: int| 0 <= k < i ==> is_named(#[trigger] all@[k], names_of(*names)[k]),
        decreases names@.len() - i,
    ))]
    while i < names.len() {
        let name = characters(names[i].as_str());
        let out = !name.is_empty() && name[0] == '-';
        let start = if out { 1 } else { 0 };
        proof! {
            assert(names_of(*names)[i as int] == name@);
            assert(name@.skip(0) =~= name@);
        }
        all.push(Named {
            out,
            parts: parts(name.as_slice(), start),
        });
        i += 1;
    }
    all
}

/// Whether a source is one of those named.
#[verus_spec(r =>
    with
        Ghost(all): Ghost<Seq<Text>>,
    requires
        all_named(names@, all),
    ensures
        r == named(all, source@),
)]
pub(crate) fn is_one(names: &Vec<Named>, source: &str) -> bool {
    let text = characters(source);
    let mut found = false;
    let mut i: usize = 0;
    proof_decl! { let ghost out = |n: Text| n.len() > 0 && n[0] == '-'; }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= names@.len(),
            all_named(names@, all),
            text@ == source@,
            out == |n: Text| n.len() > 0 && n[0] == '-',
            found == exists|k: int|
                0 <= k < i && !out(all[k]) && fits_name(#[trigger] all[k], source@),
            forall|k: int| 0 <= k < i ==> !(out(all[k]) && fits_name(
                (#[trigger] all[k]).skip(1),
                source@,
            )),
        decreases names@.len() - i,
    ))]
    while i < names.len() {
        proof! {
            assert(is_named(names@[i as int], all[i as int]));
            lemma_fits(all[i as int], source@);
            lemma_fits(all[i as int].skip(1), source@);
        }
        if matches(text.as_slice(), &names[i].parts) {
            if names[i].out {
                return false;
            }
            found = true;
        }
        i += 1;
    }
    found
}

/// The columns of a stored row: a field that is null is one the row lacks.
#[verus_spec(r =>
    ensures
        record_of(r) == stored(record_of(*fields)),
)]
pub(crate) fn kept_fields(fields: &Row) -> Row {
    // Room for the four columns that `line` adds: a row has no spare block then.
    let mut out: Row = Vec::with_capacity(fields.len().saturating_add(4));
    let mut i: usize = 0;
    proof_decl! { let ghost all = record_of(*fields); }
    proof! {
        reveal(Seq::filter);
        assert(record_of(out) =~= stored(all.take(0)));
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= fields@.len(),
            all == record_of(*fields),
            all.len() == fields@.len(),
            record_of(out) == stored(all.take(i as int)),
        decreases fields@.len() - i,
    ))]
    while i < fields.len() {
        proof! {
            reveal(Seq::filter);
            assert(all.take(i + 1).drop_last() =~= all.take(i as int));
            assert(all.take(i + 1).last() == all[i as int]);
            assert(all[i as int] == (fields@[i as int].0@, value_of(fields@[i as int].1)));
        }
        if !matches!(fields[i].1, Value::Missing) {
            proof_decl! { let ghost was = record_of(out); }
            out.push((fields[i].0.clone(), again(&fields[i].1)));
            proof! { assert(record_of(out) =~= was.push(all[i as int])); }
        }
        i += 1;
    }
    proof! { assert(all.take(i as int) =~= all); }
    out
}

/// The row of an event: its fields, "and four columns of the module's own".
#[verus_spec(r =>
    ensures
        record_of(r) == event_row(event_of(*v)),
)]
fn made_row(v: &Event) -> Row {
    proof! {
        reveal_strlit("$time");
        reveal_strlit("$arrived");
        reveal_strlit("$id");
        reveal_strlit("$source");
    }
    let mut row = kept_fields(&v.fields);
    set(&mut row, "$time".to_owned(), Value::Time(v.time));
    set(&mut row, "$arrived".to_owned(), Value::Time(v.arrived));
    set(&mut row, "$id".to_owned(), Value::Str(v.id.clone()));
    set(&mut row, "$source".to_owned(), Value::Str(v.source.clone()));
    row
}

/// The row of an event that a run sees, and the event behind it.
#[verus_spec(r =>
    ensures
        line_of(r) == (formal::Tuple {
            row: event_row(v.means()),
            behind: Set::empty().insert(v.means().id),
        }),
)]
pub(crate) fn line(v: &Seen<'_>) -> Line {
    let behind = v.behind();
    match v.row() {
        Some(row) => Line { row, behind },
        None => Line::new(made_row(v.event()), behind),
    }
}

/// The identity of each event of a trace, to stand behind the rows of all runs.
/// Where there are several, they share the events' rows too, as long as those
/// take no more than [`MOST_SHARED`]: a row is then made once and not by each
/// run that reads it.
#[verus_spec(r =>
    ensures
        match r {
            Ok(r) => are_shared(r@, t.events@),
            Err(why) => why == Ended::Lacks(Lacks::Budget) || why == Ended::Lacks(Lacks::Depth),
        },
)]
pub(crate) fn shared(t: &Trace, runs: usize, budget: &Budget) -> Result<Vec<Shared>, Ended> {
    let mut out: Vec<Shared> = Vec::with_capacity(t.events.len());
    let mut room = if runs > 1 { MOST_SHARED } else { 0 };
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= t.events@.len(),
            are_shared(out@, t.events@.take(i as int)),
        decreases t.events@.len() - i,
    ))]
    while i < t.events.len() {
        let event = &t.events[i];
        let mut row = None;
        if room > 0 {
            let one = made_row(event);
            let bytes = row_bytes(&one)?;
            if bytes <= room {
                budget.spend(bytes / 1024)?;
                room -= bytes;
                row = Some(Arc::new(one));
            } else {
                room = 0;
            }
        }
        out.push(Shared {
            behind: Behind::one(&event.id),
            row,
        });
        i += 1;
    }
    proof! { assert(t.events@.take(i as int) =~= t.events@); }
    Ok(out)
}

#[verus_verify]
impl<'a> Seen<'a> {
    /// An event with what is shared of it.
    #[verus_spec(r =>
        requires
            is_shared(*shared, *of),
        ensures
            r.means() == event_of(*of),
    )]
    pub(crate) fn new(of: &'a Event, shared: &'a Shared) -> Self {
        Self { of, shared }
    }

    /// The same.
    #[verus_spec(r =>
        ensures
            r.means() == self.means(),
    )]
    pub(crate) fn again(&self) -> Self {
        proof! { use_type_invariant(self); }
        Self {
            of: self.of,
            shared: self.shared,
        }
    }

    /// The event.
    #[verus_spec(r =>
        ensures
            event_of(*r) == self.means(),
    )]
    pub(crate) fn event(&self) -> &'a Event {
        self.of
    }

    /// Its identity.
    #[verus_spec(r =>
        ensures
            r.ids() == Set::<Text>::empty().insert(self.means().id),
    )]
    pub(crate) fn behind(&self) -> Behind {
        proof! { use_type_invariant(self); }
        self.shared.behind.again()
    }

    /// Its row, where the runs share it.
    #[verus_spec(r =>
        ensures
            r matches Some(row) ==> record_of(*row) == event_row(self.means()),
    )]
    fn row(&self) -> Option<Arc<Row>> {
        proof! { use_type_invariant(self); }
        match &self.shared.row {
            Some(row) => Some(Arc::clone(row)),
            None => None,
        }
    }
}

/// Whether a time is not before the start of a window.
#[verus_spec(r =>
    ensures
        r == match means_one(value_of(*from)) {
            Means::Time(t) => t < at || (t == at && first_in(edges)),
            _ => true,
        },
)]
pub(crate) fn begun(from: &Value, at: i64, edges: Edges) -> bool {
    match one(from) {
        Value::Time(t) => {
            *t < at || (*t == at && matches!(edges, Edges::Closed | Edges::RightOpen))
        }
        _ => true,
    }
}

/// Whether a time is not after the end of a window.
#[verus_spec(r =>
    ensures
        r == match means_one(value_of(*to)) {
            Means::Time(t) => at < t || (t == at && last_in(edges)),
            _ => true,
        },
)]
pub(crate) fn not_over(to: &Value, at: i64, edges: Edges) -> bool {
    match one(to) {
        Value::Time(t) => at < *t || (*t == at && matches!(edges, Edges::Closed | Edges::LeftOpen)),
        _ => true,
    }
}

/// "One row per event of the named sources whose clock is in the window."
#[verus_spec(r =>
    ensures
        lines_of(r@) == source(
            seen_of(events@),
            names_of(*names),
            clock,
            value_of(*from),
            value_of(*to),
            edges,
        ),
)]
pub(crate) fn read_source(
    events: &Vec<Seen<'_>>,
    names: &Vec<String>,
    clock: Clock,
    from: &Value,
    to: &Value,
    edges: Edges,
) -> Vec<Line> {
    let wanted = read_names(names);
    let mut out: Vec<Line> = Vec::new();
    let mut i: usize = 0;
    proof_decl! {
        let ghost all = seen_of(events@);
        let ghost of = |some: Seq<formal::Event>|
            source(some, names_of(*names), clock, value_of(*from), value_of(*to), edges);
    }
    proof! {
        reveal(Seq::filter);
        assert(lines_of(out@) =~= of(all.take(0)));
    }
    // Events mostly come from one source, and matching a name reads it into
    // characters.
    let mut last: Option<(&str, bool)> = None;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= events@.len(),
            all == seen_of(events@),
            all_named(wanted@, names_of(*names)),
            last matches Some(last) ==> last.1 == named(names_of(*names), last.0@),
            of == |some: Seq<formal::Event>|
                source(some, names_of(*names), clock, value_of(*from), value_of(*to), edges),
            lines_of(out@) == of(all.take(i as int)),
        decreases events@.len() - i,
    ))]
    while i < events.len() {
        let seen = &events[i];
        let v = seen.event();
        proof! {
            reveal(Seq::filter);
            assert(all.take(i + 1).drop_last() =~= all.take(i as int));
            assert(all.take(i + 1).last() == all[i as int]);
            assert(all[i as int] == event_of(*v));
        }
        let at = match clock {
            Clock::Time => v.time,
            Clock::Arrived => v.arrived,
        };
        // The time first: it takes less than the names.
        let ours = if begun(from, at, edges) && not_over(to, at, edges) {
            let source = v.source.as_str();
            let known = match last {
                Some((name, ours)) => {
                    if name == source {
                        Some(ours)
                    } else {
                        None
                    }
                }
                None => None,
            };
            match known {
                Some(ours) => ours,
                None => {
                    proof_with! { Ghost(names_of(*names)) }
                    let ours = is_one(&wanted, source);
                    last = Some((source, ours));
                    ours
                }
            }
        } else {
            false
        };
        if ours {
            proof_decl! { let ghost was = out@; }
            let new = line(seen);
            proof! { assert(lines_of(was.push(new)) =~= lines_of(was).push(line_of(new))); }
            out.push(new);
        }
        proof! { assert(lines_of(out@) =~= of(all.take(i + 1))); }
        i += 1;
    }
    proof! { assert(all.take(i as int) =~= all); }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::budget::DEFAULT_BUDGET;

    fn event(n: i64) -> Event {
        Event {
            id: format!("e{n}"),
            source: "events".to_owned(),
            time: n,
            arrived: n,
            fields: vec![("a".to_owned(), Value::Str("x".to_owned()))],
        }
    }

    /// Where several runs read a trace, each event's row is made once for all
    /// of them, up to [`MOST_SHARED`] bytes; a single run makes its own.
    #[test]
    fn the_rows_of_a_trace_are_shared_by_the_runs_that_read_it() {
        let trace = Trace {
            times: vec![3],
            events: vec![event(1), event(2)],
        };
        for (runs, shares) in [(0, false), (1, false), (2, true), (3, true)] {
            let budget = Budget::new(DEFAULT_BUDGET);
            let Ok(all) = shared(&trace, runs, &budget) else {
                panic!("{runs} runs: the rows are refused");
            };
            assert_eq!(all.len(), 2, "{runs} runs");
            for (shared, event) in all.iter().zip(&trace.events) {
                assert_eq!(shared.row.is_some(), shares, "{runs} runs");
                if let Some(row) = &shared.row {
                    assert_eq!(row.len(), made_row(event).len());
                }
            }
        }
    }
}
