//! What is known of the rows between two stages.
//!
//! What is proved: the term that reads a field has the value that
//! `meaning::field` says the field holds, and what is said of a column is what
//! `meaning::known_of` says of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, column as column_at, one as alone};
use vstd::prelude::*;

use super::columns::Columns;
#[cfg(verus_keep_ghost)]
use super::columns::texts_of;
#[cfg(verus_keep_ghost)]
use super::mapped::{lemma_maps, maps, no_names, sets};
#[cfg(verus_keep_ghost)]
use super::meaning::{self, Layout};
#[cfg(verus_keep_ghost)]
use super::windowed::{plain_source, source_alike};
#[cfg(verus_keep_ghost)]
use crate::cast::as_kind;
pub(super) use crate::cast::{moment, number, seconds};
use crate::esql::value::stored;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Choice, Constant, Order, Plan, Term};
#[cfg(verus_keep_ghost)]
use crate::made::nodes::{is_node, lemma_reach, lemma_source_plain, lemma_source_windowed};
#[cfg(verus_keep_ghost)]
use crate::made::{plainly, says, says_plan, says_term};
use crate::profile::Profile;
#[cfg(verus_keep_ghost)]
use crate::told::applied::no_names;
#[cfg(verus_keep_ghost)]
use crate::told::{gives, lemma_constant_worth, lemma_plain_gives, worth};
use crate::words::{Dir, Place};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;

/// What a value is, as far as the search's text says.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Kind {
    /// A field of an event: a text, read as a number where it is one.
    Text,
    /// A number.
    Num,
    /// A time of the module's, which Splunk has as seconds.
    Time,
    /// A text that something made.
    Str,
}

/// A column.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Column {
    pub kind: Kind,
    /// Whether it may have several values.
    pub list: bool,
    /// Whether `eval` made it: `nomv` puts a line feed between the values of
    /// such a list, and what the command that made it says between others'.
    pub evaluated: bool,
}

verus! {

/// Of a field nothing is known.
pub open spec fn any_text() -> Column {
    Column { kind: Kind::Text, list: true, evaluated: false }
}

/// One value of a kind.
pub open spec fn one_of(kind: Kind) -> Column {
    Column { kind, list: false, evaluated: false }
}

impl Table {
    /// What it says of the columns, where these names stand for elements.
    pub open spec fn layout(self, elements: Map<Text, Text>) -> Layout {
        Layout {
            known: self.columns.known(),
            closed: self.closed,
            clock: self.clock,
            arrival: self.arrival,
            elements,
        }
    }
}

/// The time that a column of a kind holds: a number is one of seconds.
pub open spec fn time_in(kind: Kind, v: Value) -> Value {
    if kind is Time {
        v
    } else {
        as_kind(v, crate::words::Kind::Time, Some(1_000_000_000int))
    }
}

/// Whether a term reads this column of the row, wherever it stands.
pub open spec fn reads(of: Term, name: Text) -> bool {
    &&& plainly(of.formal())
    &&& forall|w: World, at: Scope| #[trigger]
        worth(w, of, at, alone(column_at(Value::Map(at.row), name)))
}

/// The column that `all_known` sets of the event's own time of indexing.
pub(super) open spec fn arrived_set() -> Seq<(Text, opentide_semantics::json::Json)> {
    seq![("_indextime"@, super::pins::field_json("$arrived"@))]
}

/// What is said of the columns and the plan when these names of a table have been made columns.
pub(super) open spec fn named_so_far(from: Table, names: Seq<Text>, to: Table) -> bool {
    let (was, now) = (from.columns.known(), to.columns.known());
    let cols = from.layout(Map::empty());
    &&& forall|n: Text| #[trigger] now.contains_key(n) <==> was.contains_key(n) || names.contains(n)
    &&& forall|n: Text| #[trigger]
        now.contains_key(n) ==> now[n] == (if was.contains_key(n) {
            was[n]
        } else if meaning::is_arrival(cols, n) {
            one_of(Kind::Time)
        } else {
            any_text()
        })
    &&& if meaning::is_arrival(cols, "_indextime"@) && names.contains("_indextime"@) {
        maps(to.plan.formal(), from.plan.formal(), arrived_set(), None, no_names())
    } else {
        to.plan == from.plan
    }
}

/// The table with each listed name a column, and no other: a time where the name is the event's
/// own time of indexing, which is read from there.
pub(super) open spec fn all_named(from: Table, listed: Seq<String>, to: Table) -> bool {
    &&& to.closed && !to.arrival && to.listed is None
    &&& to.clock == from.clock && to.order == from.order
    &&& named_so_far(from, texts_of(listed), to)
}

proof fn lemma_one_more(of: Seq<Text>, more: Text)
    ensures
        forall|x: Text| #[trigger] of.push(more).contains(x) <==> of.contains(x) || x == more,
{
    let all = of.push(more);
    assert(all[of.len() as int] == more);
    assert forall|x: Text| #[trigger] of.contains(x) implies all.contains(x) by {
        let i = choose|i: int| 0 <= i < of.len() && of[i] == x;
        assert(all[i] == x);
    }
}

} // verus!
#[verus_verify]
impl Column {
    /// Of a field nothing is known.
    #[verus_spec(ensures Self::TEXT == any_text())]
    pub(super) const TEXT: Self = Self {
        kind: Kind::Text,
        list: true,
        evaluated: false,
    };
    #[verus_spec(r => ensures r == one_of(kind))]
    pub(super) const fn one(kind: Kind) -> Self {
        Self {
            kind,
            list: false,
            evaluated: false,
        }
    }
}

/// What `_time` is.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Clock {
    /// The event's own.
    Own,
    /// A column, if there is one.
    Column,
    /// Not there.
    Gone,
}

/// The order rows run in.
#[verus_verify]
pub enum Running {
    /// By these keys; `true` is descending.
    By(Vec<(Term, bool)>),
    /// Nobody says.
    Unknown,
}

/// The rows after a stage.
#[verus_verify]
pub struct Table {
    pub plan: Plan,
    pub columns: Columns,
    /// Whether it has no other column.
    pub closed: bool,
    pub clock: Clock,
    /// Whether `_indextime` is the event's own: no stage has set it or taken it away.
    pub arrival: bool,
    pub order: Running,
    /// Where it may have other columns, but only such as begin with `_`: the names of the rest.
    pub listed: Option<Box<[String]>>,
}

#[verus_verify]
impl Table {
    /// Before the first stage.
    #[verus_spec(r =>
        ensures
            r.columns.known() == Map::<Text, Column>::empty(),
            r.closed && r.clock is Gone && !r.arrival && r.order is Unknown,
    )]
    pub(super) fn nothing() -> Self {
        Self {
            plan: Plan::values(Vec::new(), Vec::new()),
            columns: Columns::new(),
            closed: true,
            clock: Clock::Gone,
            arrival: false,
            order: Running::Unknown,
            listed: None,
        }
    }

    /// The events of a source, newest first.
    #[verus_spec(r =>
        ensures
            r.plan == plan && r.columns.known() == Map::<Text, Column>::empty(),
            !r.closed && r.clock is Own && r.arrival,
            r.order matches Running::By(keys) && keys@.len() == 1 && keys@[0].1 && reads(keys@[0].0, "$time"@) && keys@[0].0.formal() == super::pins::field_json("$time"@),
    )]
    pub(super) fn events(plan: Plan) -> Self {
        Self {
            plan,
            columns: Columns::new(),
            closed: false,
            clock: Clock::Own,
            arrival: true,
            order: Running::By(vec![(read_column("$time"), true)]),
            listed: None,
        }
    }

    /// Rows of which nothing is known.
    #[verus_spec(r =>
        ensures
            r.plan == plan && r.columns.known() == Map::<Text, Column>::empty(),
            !r.closed && r.clock is Column && !r.arrival && r.order is Unknown,
    )]
    pub(super) fn unknown(plan: Plan) -> Self {
        Self {
            plan,
            columns: Columns::new(),
            closed: false,
            clock: Clock::Column,
            arrival: false,
            order: Running::Unknown,
            listed: None,
        }
    }

    /// Rows with these columns.
    #[verus_spec(r =>
        ensures
            r.plan == plan && r.columns == columns && r.order == order && r.closed && !r.arrival,
            r.clock == if columns.known().contains_key("_time"@) { Clock::Column } else { Clock::Gone },
    )]
    pub(super) fn of(plan: Plan, columns: Columns, order: Running) -> Self {
        let clock = if columns.contains_key("_time") {
            Clock::Column
        } else {
            Clock::Gone
        };
        Self {
            plan,
            columns,
            closed: true,
            clock,
            arrival: false,
            order,
            listed: None,
        }
    }

    /// The same, with another plan.
    #[verus_spec(r =>
        requires
            call_requires(make, (self.plan,)),
        ensures
            call_ensures(make, (self.plan,), r.plan),
            r.columns == self.columns && r.closed == self.closed && r.clock == self.clock && r.arrival == self.arrival && r.order == self.order && r.listed == self.listed,
    )]
    pub(super) fn with(self, make: impl FnOnce(Plan) -> Plan) -> Self {
        Self {
            plan: make(self.plan),
            ..self
        }
    }

    /// The rows that a predicate keeps, with the columns as they were.
    #[verus_spec(r =>
        ensures
            r.columns == self.columns && r.closed == self.closed && r.clock == self.clock && r.arrival == self.arrival && r.order == self.order && r.listed == self.listed,
            forall|p: means::Plan| #[trigger] says_plan(r.plan.formal(), p) ==> (
                p matches means::Plan::Filter { input, condition }
                    && says_plan(self.plan.formal(), *input) && says(meets.formal(), condition)),
    )]
    pub(super) fn filtered(self, meets: crate::form::Predicate) -> Self {
        Self {
            plan: self.plan.filter(meets),
            ..self
        }
    }

    /// The events of a source, read through a window of its own: from a time, included, to one,
    /// excluded.
    #[verus_spec(r =>
        requires
            plain_source(self.plan.formal()),
        ensures
            r.columns == self.columns && r.closed == self.closed && r.clock == self.clock && r.arrival == self.arrival && r.order == self.order && r.listed == self.listed,
            forall|p: means::Plan, q: means::Plan| #![trigger says_plan(r.plan.formal(), p), says_plan(self.plan.formal(), q)] says_plan(r.plan.formal(), p) && says_plan(self.plan.formal(), q) ==> {
                &&& source_alike(p, q)
                &&& p->Source_window matches means::Reach::Between(x, y)
                &&& says_term(from.formal(), x) && says_term(to.formal(), y)
            },
    )]
    pub(super) fn reached(self, from: Term, to: Term) -> Self {
        proof_decl! { let ghost (f, t) = (from, to); }
        let reach = crate::form::Reach::Between(from, to);
        proof_decl! { let ghost said = reach; }
        let r = Self {
            plan: self.plan.window_of(reach),
            ..self
        };
        proof! {
            let name = choose|name: opentide_semantics::json::Json|
                #![trigger seq![("name"@, name)]]
                is_node(self.plan.formal(), "source"@, seq![("name"@, name)]);
            assert forall|p: means::Plan, q: means::Plan|
                says_plan(r.plan.formal(), p) && says_plan(self.plan.formal(), q) implies {
                &&& source_alike(p, q)
                &&& p->Source_window matches means::Reach::Between(x, y)
                &&& says_term(f.formal(), x) && says_term(t.formal(), y)
            } by {
                assert(is_node(
                    r.plan.formal(),
                    "source"@,
                    seq![("name"@, name)] + seq![("window"@, said.says())],
                ));
                assert(seq![("name"@, name)] + seq![("window"@, said.says())]
                    =~= seq![("name"@, name), ("window"@, said.says())]);
                lemma_source_windowed(r.plan.formal(), name, said.says(), p);
                lemma_source_plain(self.plan.formal(), name, q);
                if let means::Plan::Source { window, .. } = p {
                    lemma_reach(said, window);
                }
            }
        }
        r
    }

    /// What is known of a column.
    #[verus_spec(r =>
        ensures
            r == meaning::known_of(self.layout(Map::empty()), name@),
    )]
    pub(super) fn column(&self, name: &str) -> Column {
        let own_time = name == "_time" && matches!(self.clock, Clock::Own);
        if own_time || self.is_arrival(name) {
            return Column::one(Kind::Time);
        }
        match self.columns.get(name) {
            Some(column) => column,
            None => Column::TEXT,
        }
    }

    /// Whether it is still the time at which the event was indexed.
    #[verus_spec(r =>
        ensures
            r == meaning::is_arrival(self.layout(Map::empty()), name@),
    )]
    pub(super) fn is_arrival(&self, name: &str) -> bool {
        name == "_indextime" && self.arrival && !self.closed && !self.columns.contains_key(name)
    }

    /// Whether rows may have it.
    #[verus_spec(r =>
        ensures
            r == meaning::may_have(self.layout(Map::empty()), name@),
    )]
    pub(super) fn may_have(&self, name: &str) -> bool {
        !self.closed
            || self.columns.contains_key(name)
            || (name == "_time" && matches!(self.clock, Clock::Own))
    }

    /// The term that reads a column.
    #[verus_spec(r =>
        ensures
            reads(r, meaning::place_of(self.layout(Map::empty()), name@)),
            r.formal() == super::pins::field_json(meaning::place_of(self.layout(Map::empty()), name@)),
    )]
    pub(super) fn read(&self, name: &str) -> Term {
        if name == "_time" && matches!(self.clock, Clock::Own) {
            read_column("$time")
        } else if self.is_arrival(name) {
            read_column("$arrived")
        } else {
            read_column(&own(name))
        }
    }

    /// The time a row has, for what goes by time.
    #[verus_spec(r =>
        ensures
            match r {
                Some(time) => match self.clock {
                    Clock::Own => reads(time, "$time"@),
                    Clock::Column => plainly(time.formal()) && forall|w: World, at: Scope| #[trigger] worth(w, time, at, time_in(meaning::known_of(self.layout(Map::empty()), "_time"@).kind, alone(column_at(Value::Map(at.row), "_time"@)))),
                    Clock::Gone => false,
                },
                None => self.clock is Gone,
            },
    )]
    pub(super) fn time(&self) -> Option<Term> {
        match self.clock {
            Clock::Own => Some(read_column("$time")),
            Clock::Column => {
                let read = read_column("_time");
                let known = self.column("_time");
                proof_decl! { let ghost column = read; }
                let time = if matches!(known.kind, Kind::Time) {
                    read
                } else {
                    moment(read)
                };
                proof! {
                    assert forall|w: World, at: Scope| #[trigger] worth(w, time, at, time_in(known.kind, alone(column_at(Value::Map(at.row), "_time"@)))) by {
                        assert(worth(w, column, at, alone(column_at(Value::Map(at.row), "_time"@))));
                    }
                }
                Some(time)
            }
            Clock::Gone => None,
        }
    }

    /// A column a stage sets.
    #[verus_spec(
        ensures
            final(self).plan == old(self).plan && final(self).order == old(self).order && final(self).closed == old(self).closed,
            final(self).columns.known() == old(self).columns.known().insert(name@, column),
            final(self).clock == if name@ == "_time"@ { Clock::Column } else { old(self).clock },
            final(self).arrival == (old(self).arrival && name@ != "_indextime"@),
    )]
    pub(super) fn set(&mut self, name: &str, column: Column) {
        if name == "_time" {
            self.clock = Clock::Column;
        }
        if name == "_indextime" {
            self.arrival = false;
        }
        if let Some(listed) = self.listed.take() {
            self.listed = Some(super::names::with_name(listed, name));
        }
        self.columns.insert(name, column);
    }

    /// A column a stage takes away.
    #[verus_spec(
        ensures
            final(self).plan == old(self).plan && final(self).order == old(self).order && final(self).closed == old(self).closed,
            final(self).columns.known() == old(self).columns.known().remove(name@),
            final(self).clock == if name@ == "_time"@ { Clock::Gone } else { old(self).clock },
            final(self).arrival == (old(self).arrival && name@ != "_indextime"@),
    )]
    pub(super) fn unset(&mut self, name: &str) {
        if name == "_time" {
            self.clock = Clock::Gone;
        }
        if name == "_indextime" {
            self.arrival = false;
        }
        if let Some(listed) = self.listed.take() {
            self.listed = Some(super::names::without_name(listed, name));
        }
        self.columns.remove(name);
    }
}

#[verus_verify]
impl Table {
    /// The table where every column but those that begin with `_` is known by name, as one with
    /// no other column: for the commands that go through all of them. `_raw` is one of them, and
    /// so is another that begins with `_` where `fields` names it.
    #[verus_spec(r =>
        ensures
            self.closed || self.listed is None ==> r == self,
            !self.closed && self.listed is Some ==> all_named(self, self.listed->0@, r),
    )]
    pub(super) fn all_known(self) -> Self {
        if self.closed {
            return self;
        }
        let mut table = self;
        let Some(listed) = table.listed.take() else {
            return table;
        };
        let listed = super::flattened::as_slice(&listed);
        let mut i = 0;
        proof! {
            assert(texts_of(listed@.take(0)) =~= Seq::empty());
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= listed@.len(),
                !self.closed,
                !table.closed && table.listed is None,
                table.arrival == self.arrival && table.clock == self.clock && table.order == self.order,
                named_so_far(self, texts_of(listed@.take(i as int)), table),
            decreases listed@.len() - i,
        ))]
        while i < listed.len() {
            let name = listed[i].as_str();
            proof_decl! { let ghost (before, done) = (table, texts_of(listed@.take(i as int))); }
            proof! {
                assert(texts_of(listed@.take(i + 1)) =~= done.push(name@));
                lemma_one_more(done, name@);
            }
            if table.is_arrival(name) {
                let read = table.read(name);
                let arrived = vec![(listed[i].clone(), read)];
                proof_decl! { let ghost made = arrived@; }
                table.plan = table.plan.map(arrived);
                table.columns.insert(name, Column::one(Kind::Time));
                proof! {
                    lemma_maps(table.plan.formal(), before.plan.formal(), made);
                    assert(sets(made) =~= arrived_set());
                }
            } else if !table.columns.contains_key(name) {
                table.columns.insert(name, Column::TEXT);
            }
            i += 1;
        }
        table.closed = true;
        table.arrival = false;
        proof! { assert(listed@.take(listed@.len() as int) =~= listed@); }
        table
    }

    /// Whether every column is known by name, but for some that begin with `_`.
    #[verus_spec(r =>
        ensures
            r == (self.closed || self.listed is Some),
    )]
    pub(super) fn is_known(&self) -> bool {
        self.closed || self.listed.is_some()
    }

    /// Whether it is known that it has this column: a search lists it, or the table has no other
    /// columns than those it knows, and this is one.
    #[verus_spec(r =>
        ensures
            r == match self.listed {
                Some(listed) => exists|i: int| 0 <= i < listed@.len() && (#[trigger] listed@[i])@ == name@,
                None => self.closed && self.columns.known().contains_key(name@),
            },
    )]
    pub(super) fn knows(&self, name: &str) -> bool {
        let Some(listed) = &self.listed else {
            return self.closed && self.columns.contains_key(name);
        };
        let listed = super::flattened::as_slice(listed);
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= listed@.len(),
                self.listed matches Some(all) && all@ == listed@,
                forall|k: int| 0 <= k < i ==> (#[trigger] listed@[k])@ != name@,
            decreases listed@.len() - i,
        ))]
        while i < listed.len() {
            if listed[i].as_str() == name {
                proof! { assert(listed@[i as int]@ == name@); }
                return true;
            }
            i += 1;
        }
        false
    }

    /// The order it runs in, for the node that reads it.
    #[verus_spec(r =>
        ensures
            self.order matches Running::By(keys) ==> runs_by(r.formal(), keys@),
    )]
    pub(super) fn running(&self, profile: &Profile) -> Choice<Order> {
        match &self.order {
            Running::By(keys) => {
                let again = keys_again(keys.as_slice());
                proof_decl! { let ghost all = again@; }
                let order = ordered(again);
                proof_decl! { let ghost made = order; }
                let r = Choice::of(order);
                proof! {
                    assert(made.formal() == r.formal());
                    assert forall|i: int| 0 <= i < keys@.len() implies #[trigger] key_alike(made.0@[i], keys@[i]) by {
                        assert(in_order(made.0@[i], all[i]));
                        assert(all[i].0.formal() == keys@[i].0.formal());
                    }
                }
                r
            }
            Running::Unknown => Choice::any(&profile.unknown("order")),
        }
    }
}

/// The keys of an order once more.
#[verus_spec(r =>
    ensures
        r@.len() == keys@.len(),
        forall|i: int| 0 <= i < keys@.len() ==> (#[trigger] r@[i]).0.formal() == keys@[i].0.formal() && r@[i].1 == keys@[i].1,
)]
fn keys_again(keys: &[(Term, bool)]) -> Vec<(Term, bool)> {
    let mut out: Vec<(Term, bool)> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= keys@.len(),
            out@.len() == i,
            forall|k: int| 0 <= k < i ==> (#[trigger] out@[k]).0.formal() == keys@[k].0.formal() && out@[k].1 == keys@[k].1,
        decreases keys@.len() - i,
    ))]
    while i < keys.len() {
        let key = &keys[i];
        out.push((key.0.again(), key.1));
        i += 1;
    }
    out
}

/// The term that reads a column of the row.
#[verus_spec(r =>
    ensures
        reads(r, name@),
        r.formal() == super::pins::field_json(name@),
)]
pub(super) fn read_column(name: &str) -> Term {
    let r = Term::field(name, None);
    proof! {
        assert forall|w: World, at: Scope| #[trigger] worth(w, r, at, alone(column_at(Value::Map(at.row), name@))) by {
            let v = alone(column_at(Value::Map(at.row), name@));
            assert forall|x: opentide_semantics::module::Term| #[trigger] says_term(r.formal(), x) implies gives(w, x, at, v) by {
                lemma_plain_gives(w, x, at, v);
            }
        }
    }
    r
}

/// A field's name as a module writes it: a `$` at its start is twice there.
#[verus_spec(r => ensures r@ == meaning::column_of(name@))]
pub(super) fn own(name: &str) -> String {
    stored(name)
}

/// An order with what lacks a key last; the second of a key is whether it goes down.
#[verus_spec(r =>
    ensures
        r.0@.len() == keys@.len(),
        forall|i: int| 0 <= i < keys@.len() ==> #[trigger] in_order(r.0@[i], keys@[i]),
)]
pub(super) fn ordered(keys: Vec<(Term, bool)>) -> Order {
    let mut out: Vec<(Term, Choice<Dir>, Choice<Place>)> = Vec::new();
    proof_decl! { let ghost all = keys@; }
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            iter.seq() == all,
            out@.len() == iter.index(),
            forall|i: int| 0 <= i < out@.len() ==> #[trigger] in_order(out@[i], all[i]),
    ))]
    for (by, down) in keys {
        let dir = if down { Dir::Desc } else { Dir::Asc };
        out.push((by, Choice::of(dir), Choice::of(Place::Last)));
    }
    Order(out)
}

verus! {

/// Whether a key of an order is this one, with what lacks it last.
pub(super) open spec fn in_order(
    made: (Term, Choice<Dir>, Choice<Place>),
    key: (Term, bool),
) -> bool {
    &&& made.0 == key.0
    &&& made.1.formal() == (if key.1 {
        Dir::Desc
    } else {
        Dir::Asc
    }).formal()
    &&& made.2.formal() == Place::Last.formal()
}

/// The keys of an order that is known.
pub(super) open spec fn keys_of(order: Running) -> Seq<(Term, bool)> {
    match order {
        Running::By(keys) => keys@,
        Running::Unknown => Seq::empty(),
    }
}

/// Whether an order that a node is given is that of some keys, each as `ordered` writes it.
pub(super) open spec fn runs_by(
    j: opentide_semantics::json::Json,
    keys: Seq<(Term, bool)>,
) -> bool {
    exists|o: Order| #[trigger]
        o.formal() == j && o.0@.len() == keys.len() && forall|i: int|
            0 <= i < keys.len() ==> #[trigger] key_alike(o.0@[i], keys[i])
}

/// Whether a key of an order says what this one does, with what lacks it last.
pub(super) open spec fn key_alike(
    made: (Term, Choice<Dir>, Choice<Place>),
    key: (Term, bool),
) -> bool {
    in_order(made, (made.0, key.1)) && made.0.formal() == key.0.formal()
}

} // verus!
/// A whole number.
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope| #[trigger] worth(w, r, at, Value::Int(of as int)),
)]
pub(super) fn whole(of: i64) -> Term {
    let r = Term::constant(Constant::Int(of));
    proof! {
        assert forall|w: World, at: Scope| #[trigger] worth(w, r, at, Value::Int(of as int)) by {
            lemma_constant_worth(w, Constant::Int(of), r, at);
        }
    }
    r
}

/// One element of a list, from its end where the number is negative.
pub(super) fn element(list: Term, at: i64) -> Term {
    Term::call("get", vec![list, whole(at)])
}
