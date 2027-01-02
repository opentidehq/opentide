//! What a condition or a value is asked of at a place of a module, also inside a list
//! function.
//!
//! [`seen`] is `held::fits` with what the proofs know of the run and of the row: the
//! vendor's answers, and fields that hold what a field may hold.
//!
//! What is proved: there, an element and a field hold one string (neither a list nor
//! a map), and so does an answer of LogScale's about the event. Every sound row is seen somewhere, and there
//! is a sound row, so what is proved of a seen row is not proved of nothing.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Ask, Env, Reply, RunId, Scope, Site};
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::{admits, an_answer, blank, may_answer, nowhere, vouched};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module::Module;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, one, own, place, value_at};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::told::answer;

#[cfg(verus_keep_ghost)]
use super::columns::lemma_field_one_string;
#[cfg(verus_keep_ghost)]
use super::held::{fits, laid_out, numeral};
#[cfg(verus_keep_ghost)]
use super::meaning::read;
#[cfg(verus_keep_ghost)]
use super::meaning::{Asked, Event, Layout, column_of, field, is_number};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module::Predicate;

verus! {

/// Whether a value is one string, as far as its shape goes: neither a list nor a
/// map. "A field holds one string" (profile, "lists"), and a test of a list would
/// look at each of its elements, which no field of LogScale's has.
pub open spec fn one_string(v: Value) -> bool {
    !(v is List) && !(v is Map)
}

/// Whether a value is one that the column of an array may be: "an array is several
/// fields" (profile, "lists").
pub open spec fn flat(v: Value) -> bool {
    !(v is Map) && (v matches Value::List(items) ==> forall|i: int|
        0 <= i < items.len() ==> !(#[trigger] items[i] is Map) && !(items[i] is List))
}

/// Whether a time, in nanoseconds since the epoch, has milliseconds that a timestamp
/// holds: "a 64-bit signed integer" (functions-format).
pub open spec fn timestamped(time: int) -> bool {
    opentide_semantics::text::fits(time / 1_000_000)
}

/// Whether a value is a time whose milliseconds are a timestamp's, or nothing.
pub open spec fn a_time(v: Value) -> bool {
    v is Missing || (v matches Value::Time(m) && timestamped(m))
}

/// What the run has for the parameter of a name: LogScale's answer for the name, so
/// two parameters of one query need not have one value.
pub open spec fn parameter_said(e: Env, name: Text) -> Value {
    answer(e, "a parameter's value"@, seq![Value::Str(name)])
}

/// What is taken for granted of LogScale's answers about one event: it always answers,
/// with one string; and a parameter's value is one text, or none (the profile's
/// `parameter_value`).
///
/// A box for which something is vouched (`holds`) is left out of the second, since it
/// may only answer what meets that, and what meets it may be a map alone. Asking for
/// both at once would leave no environment, and nothing seen.
pub open spec fn vendors(e: Env) -> bool {
    &&& estimates_counts(e)
    &&& forall|ask: Ask| #[trigger] (e.boxes)(ask) is Gives
    &&& forall|ask: Ask| #[trigger]
        (e.boxes)(ask) matches Reply::Gives(v) ==> (ask.inputs.len() == 0 && ask.call.holds is None
            ==> one_string(v))
    &&& forall|id: Text| one_string((#[trigger] (e.opened)(id)).value)
    &&& forall|name: Text|
        (#[trigger] parameter_said(e, name)) is Str || parameter_said(e, name) is Missing
}

/// What an engine estimates for a count is a number. functions-count gives deviations that it
/// measured for the different values of a field (up to about 1.5 %), and no limit of one, so
/// nothing else is taken of it.
#[verifier::opaque]
pub open spec fn estimates_counts(e: Env) -> bool {
    forall|site: Site, n: int| #[trigger]
        (e.estimates)(site, Value::Int(n)) is Int || (e.estimates)(site, Value::Int(n)) is Real
}

/// What is known of the row: its columns hold what the layout says, a field one string
/// and the column of an array its elements.
pub open spec fn sound(q: Asked) -> bool {
    &&& laid_out(q)
    &&& forall|name: Text| #[trigger] q.cols.numbers.contains(name) ==> !own(name)
    &&& forall|name: Text| !own(name) ==> flat(#[trigger] value_at(q.row, name))
    &&& forall|name: Text|
        !own(name) && !q.cols.lists.contains(name) ==> one_string(#[trigger] value_at(q.row, name))
    &&& !q.cols.changed ==> one_string(value_at(q.row, "$id"@))
    &&& a_time(value_at(q.row, "$time"@))
    &&& a_time(value_at(q.row, "$arrived"@))
}

/// Whether `q` is what something with these columns is asked of at a place of a module.
pub open spec fn seen(query: Text, cols: Layout, q: Asked, w: World, s: Scope) -> bool {
    &&& admits(w.module, w.env)
    &&& vendors(w.env)
    &&& q.query == query
    &&& q.cols == cols
    &&& fits(q, w, s)
    &&& sound(q)
    &&& forall|name: Text| #[trigger]
        cols.elements.contains_key(name) ==> one_string(q.held[cols.elements[name]])
}

/// Where a condition or a value stands: the text of the query, and what the pipeline
/// has made of the columns.
pub ghost struct Place {
    /// The text of the query.
    pub query: Text,
    /// What the pipeline has made of the columns up to this place.
    pub cols: Layout,
}

impl Place {
    /// Whether something is asked of the row at a place of a module.
    pub open spec fn sees(self, q: Asked, w: World, s: Scope) -> bool {
        seen(self.query, self.cols, q, w, s)
    }
}

/// An environment that answers each box of a module as the module allows: nothing, where
/// nothing is vouched for, else what meets it.
pub open spec fn answering(m: Module) -> Env {
    Env {
        boxes: |a: Ask|
            Reply::Gives(
                if a.call.holds is None {
                    Value::Missing
                } else {
                    an_answer(m, a.call.holds)
                },
            ),
        estimates: |site: Site, v: Value| v,
        ..blank()
    }
}

/// A module admits that environment, and the vendor's answers in it are one string each.
pub proof fn lemma_answering(m: Module)
    ensures
        admits(m, answering(m)),
        vendors(answering(m)),
{
    let e = answering(m);
    assert forall|holds: Option<Box<Predicate>>|
        may_answer(m, holds, #[trigger] an_answer(m, holds)) by {
        match holds {
            None => {
                assert(may_answer(m, holds, Value::Missing));
            },
            Some(p) => {
                if exists|v: Value| #[trigger] vouched(nowhere(m), *p, v) {
                    let v = choose|v: Value| #[trigger] vouched(nowhere(m), *p, v);
                    assert(may_answer(m, holds, v));
                } else {
                    assert(may_answer(m, holds, Value::Missing));
                }
            },
        }
    }
    assert(admits(m, e));
    assert(estimates_counts(e)) by {
        reveal(estimates_counts);
    }
    assert(vendors(e));
}

/// Every sound row is seen at its place in some run of any module, where what a list
/// function looks at is held and is one string.
pub proof fn lemma_some_place_is_seen(m: Module, q: Asked)
    requires
        sound(q),
        forall|name: Text| #[trigger]
            q.cols.elements.contains_key(name) ==> q.held.contains_key(q.cols.elements[name])
                && one_string(q.held[q.cols.elements[name]]),
    ensures
        exists|asked: Asked, w: World, s: Scope|
            w.module == m && asked.row == q.row && asked.cols == q.cols && asked.query == q.query
                && #[trigger] (Place { query: q.query, cols: q.cols }).sees(asked, w, s),
{
    let e = answering(m);
    lemma_answering(m);
    let w = World { env: e, ..nowhere(m) };
    let asked = Asked {
        env: e,
        own: m.tokenizers,
        now: w.run.now,
        start: w.run.start,
        end: w.run.end,
        ..q
    };
    let s = Scope {
        row: q.row,
        elements: q.held,
        ..Scope::empty(Site { run: RunId::Nth(0), way: Seq::empty() })
    };
    assert forall|name: Text| #[trigger] asked.cols.numbers.contains(name) implies numeral(
        read(asked, name),
    ) || read(asked, name) is Missing by {
        assert(q.cols.numbers.contains(name));
        assert(read(asked, name) == read(q, name));
    }
    assert(laid_out(asked));
    assert(sound(asked));
    assert((Place { query: q.query, cols: q.cols }).sees(asked, w, s));
}

/// There is a sound row: an event with a time, an id and a field, asked where no stage
/// has made anything.
proof fn lemma_some_row_is_sound(q: Asked)
    requires
        q.row == seq![
            ("$time"@, Value::Time(0)),
            ("$id"@, Value::Str("e"@)),
            ("a"@, Value::Str("x"@)),
        ],
        q.cols == (Layout {
            made: Set::empty(),
            numbers: Set::empty(),
            lists: Set::empty(),
            changed: false,
            no_time: false,
            event: Event::Row,
            elements: Map::empty(),
            around: Seq::empty(),
        }),
    ensures
        sound(q),
        q.cols.elements.dom() == Set::<Text>::empty(),
{
    reveal_strlit("$time");
    reveal_strlit("$id");
    reveal_strlit("$arrived");
    reveal_strlit("a");
    assert forall|name: Text| flat(#[trigger] value_at(q.row, name)) by {
        lemma_value_at(q.row, name);
    }
    assert forall|name: Text| one_string(#[trigger] value_at(q.row, name)) by {
        lemma_value_at(q.row, name);
    }
    assert(value_at(q.row, "$id"@) == Value::Str("e"@)) by {
        reveal_with_fuel(place, 4);
    }
    assert(value_at(q.row, "$time"@) == Value::Time(0)) by {
        reveal_with_fuel(place, 4);
    }
    assert(value_at(q.row, "$arrived"@) == Value::Missing) by {
        reveal_with_fuel(place, 4);
    }
    assert(q.cols.elements.dom() =~= Set::<Text>::empty());
}

/// What a row of three columns reads under a name is one of their values, or nothing.
proof fn lemma_value_at(row: Record, name: Text)
    requires
        row.len() == 3,
    ensures
        value_at(row, name) == row[0].1 || value_at(row, name) == row[1].1 || value_at(row, name)
            == row[2].1 || value_at(row, name) == Value::Missing,
{
    reveal_with_fuel(place, 4);
}

/// What it says of the module, the row and the answers.
pub proof fn lemma_seen(of: Place, q: Asked, w: World, s: Scope)
    requires
        of.sees(q, w, s),
    ensures
        admits(w.module, w.env),
        q.env == w.env,
        q.row == s.row,
{
}

/// An element has the value that the meaning gives its name.
pub proof fn lemma_element(of: Place, q: Asked, w: World, s: Scope, name: Text)
    requires
        of.sees(q, w, s),
        of.cols.elements.contains_key(name),
    ensures
        s.elements.contains_key(of.cols.elements[name]),
        s.elements[of.cols.elements[name]] == field(q, name),
        one_string(field(q, name)),
{
}

/// What LogScale answers of one event is one string.
pub proof fn lemma_answer_one_string(
    of: Place,
    q: Asked,
    w: World,
    s: Scope,
    name: Text,
    args: Seq<Value>,
)
    requires
        of.sees(q, w, s),
    ensures
        one_string(answer(w.env, name, args)),
        one(answer(w.env, name, args)) == answer(w.env, name, args),
{
}

/// A field, also where it is an element, holds one string.
pub proof fn lemma_field_seen(of: Place, q: Asked, w: World, s: Scope, name: Text)
    requires
        of.sees(q, w, s),
    ensures
        one_string(field(q, name)),
        is_number(q, name) ==> numeral(field(q, name)) || field(q, name) is Missing,
{
    if q.cols.elements.contains_key(name) {
        lemma_element(of, q, w, s, name);
    } else {
        lemma_field_one_string(q, name);
    }
}

} // verus!
