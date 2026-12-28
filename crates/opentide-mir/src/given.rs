//! What an environment file gives (specs/mir.md, "JSON form"), and why a part
//! of a module has no value.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Ask, Env, Fate, Pick, Reply, Site, Stop, taken};
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::{self, PartialEnv, extends, holds_open, holds_part};
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::as_keys;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::part::{Opens, Part, open_in, open_of};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{Asks, read_pattern};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value as Means};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Case, Dialect, Word};

use crate::came::Came;
use crate::compared::same_text;
use crate::keyed::{again, same_keys};
use crate::module::Module;
use crate::read::characters;
use crate::value::Value;
#[cfg(verus_keep_ghost)]
use crate::value::{record_of, value_of, values_of};
#[cfg(verus_keep_ghost)]
use crate::view::{first_at, lemma_first_at, module_of, named};

/// A row of a table: its columns' names and values.
pub type Row = Vec<(String, Value)>;

/// The answer for an open value.
#[verus_verify]
pub enum Answer {
    /// The candidate with this number, from 0.
    Nth(u64),
    /// A value, for one of which no candidate is known. It is given as what its
    /// key takes: a duration as [`Value::Duration`], not as its text. An open
    /// predicate or order takes no value.
    Is(Value),
}

/// What a box answers.
#[verus_verify]
pub struct Answers {
    /// Arguments, and the answer for them.
    pub cases: Vec<(Vec<Value>, Value)>,
    /// The answer for any others.
    pub otherwise: Option<Value>,
}

/// Which row an engine picks "among tied or unordered rows".
#[verus_verify]
#[derive(Clone, Copy)]
pub enum Picks {
    /// The first of them.
    First,
    /// The last.
    Last,
    /// That of a shuffle with this seed.
    Shuffled(u64),
}

/// "An **environment** fixes what neither the query nor the trace does." What
/// it leaves out is not guessed.
#[verus_verify]
pub struct Environment {
    /// The rows of each `reference`, by name.
    pub references: Vec<(String, Vec<Row>)>,
    /// "The answers of each box, by name."
    pub boxes: Vec<(String, Answers)>,
    /// "The answer of each open value, by `id`."
    pub open: Vec<(String, Answer)>,
    /// Whom the engine picks.
    pub pick: Option<Picks>,
    /// Whether an estimate is taken for the exact value.
    pub exact: bool,
    /// How many steps an evaluation may take: [`DEFAULT_BUDGET`](crate::DEFAULT_BUDGET)
    /// when left out.
    pub budget: Option<u64>,
}

/// What is given, and the module it is given for: none where a function is
/// computed by itself.
#[verus_verify]
#[derive(Clone, Copy)]
pub struct Given<'a> {
    /// The environment.
    pub env: &'a Environment,
    /// The module.
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(dead_code, reason = "only the proofs read it")
    )]
    pub module: Option<&'a Module>,
    /// The events of the trace in their order; none where a function is computed
    /// by itself.
    pub came: Option<&'a Came<'a>>,
}

/// A function of this spec that has no proved kernel yet.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[verus_verify]
pub enum Kernel {
    /// Roots, logarithms and trigonometry.
    RealFunction,
}

/// "It names what it lacks." An open value, a box or a table that it names is
/// one that the module asks for. Of the others only what the environment or the
/// data of this crate leaves out is proved, not that the module needs it.
#[verus_verify]
pub enum Lacks {
    /// The answer for the open value with this `id`.
    Open(String),
    /// An answer for the open value with this `id` that is one of its option:
    /// the one given is not.
    Fit(String),
    /// The answer of the box of this name for some arguments.
    Box(String),
    /// The reference table of this name.
    Reference(String),
    /// Whom the engine picks. It is asked for wherever a node picks or orders
    /// among rows that can tie, also where this trace has no two that do.
    Pick,
    /// What an engine estimates.
    Estimate,
    /// How the open order with this `id` places a row, no candidate being
    /// known for it.
    Order(String),
    /// A time zone of this name: the database has none.
    Zone(String),
    /// A function.
    Function(Kernel),
    /// How to read this regular expression: it is none that is read, or engines
    /// don't agree on what it matches.
    Pattern(String),
    /// Room for something that nests this deep: a text read as JSON, or a
    /// module's plans, terms and tests, each inside the next,
    /// or lists and maps ([`MOST_NESTED`](crate::MOST_NESTED)). A `sequence`
    /// nests as deep as the rows that one occurrence takes: each step's `times`
    /// together.
    Depth,
    /// Steps: it takes more than the budget allows.
    Budget,
    /// A time or a number that 64 bits hold: this one is past them.
    Range,
    /// A module that [`check`](crate::check) accepts: this is none.
    /// [`evaluate`](crate::evaluate) takes only one that it accepts, so it never
    /// answers this.
    Module,
}

/// Why there is no value.
#[verus_verify]
pub enum Ended {
    /// The row it was computed for goes.
    Row,
    /// The run fails.
    Run,
    /// The platform turns the rule off.
    Off,
    /// Nobody can say without more.
    Lacks(Lacks),
}

verus! {

/// The pick an answer is.
pub open spec fn pick_of(of: Answer) -> Pick {
    match of {
        Answer::Nth(n) => Pick { nth: n as nat, value: Means::Missing },
        Answer::Is(v) => Pick { nth: 0, value: value_of(v) },
    }
}

/// The answers for open values, as the definition has them.
pub open spec fn picks_of(of: Seq<(String, Answer)>) -> Seq<(Text, Pick)> {
    of.map_values(|x: (String, Answer)| (x.0@, pick_of(x.1)))
}

/// Some rows as the definition has them.
pub open spec fn rows_of(of: Seq<Row>) -> Seq<Record> {
    of.map_values(|r: Row| record_of(r))
}

/// The reference tables, as the definition has them.
pub open spec fn tables_of(of: Seq<(String, Vec<Row>)>) -> Seq<(Text, Seq<Record>)> {
    of.map_values(|x: (String, Vec<Row>)| (x.0@, rows_of(x.1@)))
}

/// The boxes' answers by their names.
pub open spec fn boxes_of(of: Seq<(String, Answers)>) -> Seq<(Text, Answers)> {
    of.map_values(|x: (String, Answers)| (x.0@, x.1))
}

/// The first case, from a place on, whose arguments are these as keys.
pub open spec fn case_for(of: Seq<(Vec<Value>, Value)>, args: Seq<Means>, i: nat) -> Option<nat>
    decreases of.len() - i,
{
    if i >= of.len() {
        None
    } else if as_keys(values_of(of[i as int].0)) == as_keys(args) {
        Some(i)
    } else {
        case_for(of, args, i + 1)
    }
}

/// What a box answers for some arguments.
pub open spec fn answer_for(of: Answers, args: Seq<Means>) -> Option<Means> {
    match case_for(of.cases@, args, 0) {
        Some(i) => Some(value_of(of.cases@[i as int].1)),
        None => match of.otherwise {
            Some(v) => Some(value_of(v)),
            None => None,
        },
    }
}

/// The order an engine that picks this way puts so many rows in.
pub open spec fn order_of(of: Picks, n: nat) -> Seq<int> {
    match of {
        Picks::First => Seq::new(n, |i: int| i),
        Picks::Last => Seq::new(n, |i: int| n - 1 - i),
        Picks::Shuffled(seed) => shuffled_by(seed as nat, Seq::new(n, |i: int| i)),
    }
}

/// Some items in the order with this number: each has its number, up to how
/// many a seed counts.
pub open spec fn shuffled_by(seed: nat, of: Seq<int>) -> Seq<int>
    decreases of.len(),
{
    if of.len() == 0 {
        of
    } else {
        let k = seed as int % of.len() as int;
        seq![of[k]] + shuffled_by(seed / of.len(), of.remove(k))
    }
}

/// "What an environment file leaves out is a `PartialEnv`."
pub open spec fn given_of(of: Environment) -> PartialEnv {
    PartialEnv {
        references: named(tables_of(of.references@)),
        opened: named(picks_of(of.open@)),
        boxes: |name: Text, args: Seq<Means>|
            if named(boxes_of(of.boxes@)).contains_key(name) {
                answer_for(named(boxes_of(of.boxes@))[name], args)
            } else {
                None
            },
        order: match of.pick {
            Some(picks) => Some(|site: Site, n: nat| order_of(picks, n)),
            None => None,
        },
        came: Seq::empty(),
        estimates_are_exact: of.exact,
    }
}

} // verus!
verus! {

/// The same, of what is given for a module.
pub open spec fn given_by(of: Given) -> PartialEnv {
    PartialEnv {
        came: match of.came {
            Some(came) => came.ids(),
            None => Seq::empty(),
        },
        ..given_of(*of.env)
    }
}

/// Whether an open value with this `id` is in the module.
#[verifier::opaque]
pub open spec fn opens_one(m: means::Module, id: Text) -> bool {
    exists|n: Option<nat>| #[trigger] holds_open(m, (id, n))
}

/// Whether an open value with this `id` and no candidates is, as an open order
/// has to be for its rows to have no place.
#[verifier::opaque]
pub open spec fn opens_order(m: means::Module, id: Text) -> bool {
    holds_open(m, (id, None::<nat>))
}

/// Whether a box of this name is.
#[verifier::opaque]
pub open spec fn calls_box(m: means::Module, name: Text) -> bool {
    exists|of: Part| #[trigger]
        holds_part(m, of) && (formed::call_of(of) matches Some(call) && call.name == name)
}

/// Whether a reference table of this name is.
#[verifier::opaque]
pub open spec fn reads_table(m: means::Module, name: Text) -> bool {
    exists|of: Part| #[trigger]
        holds_part(m, of) && (of matches Part::Plan(means::Plan::Reference { name: own, .. }) && own
            == name)
}

/// Whether what has no answer is something that the module asks for. Nothing is
/// said of the others: a limit of the evaluator, what an engine decides, or a
/// zone or a pattern, which the module may make of its data.
pub open spec fn is_part_of(m: means::Module, what: Lacks) -> bool {
    match what {
        Lacks::Open(id) | Lacks::Fit(id) => opens_one(m, id@),
        Lacks::Order(id) => opens_order(m, id@),
        Lacks::Box(name) => calls_box(m, name@),
        Lacks::Reference(name) => reads_table(m, name@),
        _ => true,
    }
}

/// Whether an environment lacks this, or has it in a form that is no answer.
pub open spec fn has_no(of: Environment, what: Lacks) -> bool {
    match what {
        Lacks::Open(id) => !given_of(of).opened.contains_key(id@),
        Lacks::Fit(id) => given_of(of).opened.contains_key(id@),
        Lacks::Box(name) => exists|args: Seq<Means>| #[trigger]
            (given_of(of).boxes)(name@, args) is None,
        Lacks::Reference(name) => !given_of(of).references.contains_key(name@),
        Lacks::Pick => of.pick is None,
        Lacks::Estimate => !of.exact,
        Lacks::Zone(zone) => !crate::zone::is_known(zone@),
        Lacks::Pattern(p) => is_unread(p@),
        Lacks::Order(_) | Lacks::Function(_) | Lacks::Depth | Lacks::Budget | Lacks::Range => true,
        Lacks::Module => false,
    }
}

/// "It names what it lacks": the module asks for it, and the environment does
/// not give it.
pub open spec fn asked(m: means::Module, of: Environment, what: Lacks) -> bool {
    has_no(of, what) && is_part_of(m, what)
}

/// The same of what is given, for its module where there is one.
pub open spec fn lacking(of: Given, what: Lacks) -> bool {
    has_no(*of.env, what) && match what {
        Lacks::Open(id) | Lacks::Fit(id) => asks_open(of, id@),
        Lacks::Order(id) => asks_order(of, id@),
        Lacks::Box(name) => asks_box(of, name@),
        Lacks::Reference(name) => asks_table(of, name@),
        _ => true,
    }
}

/// [`opens_one`], of the module where there is one.
#[verifier::opaque]
pub open spec fn asks_open(of: Given, id: Text) -> bool {
    of.module matches Some(m) ==> opens_one(module_of(*m), id)
}

/// [`opens_order`], likewise.
#[verifier::opaque]
pub open spec fn asks_order(of: Given, id: Text) -> bool {
    of.module matches Some(m) ==> opens_order(module_of(*m), id)
}

/// [`calls_box`], likewise.
#[verifier::opaque]
pub open spec fn asks_box(of: Given, name: Text) -> bool {
    of.module matches Some(m) ==> calls_box(module_of(*m), name)
}

/// [`reads_table`], likewise.
#[verifier::opaque]
pub open spec fn asks_table(of: Given, name: Text) -> bool {
    of.module matches Some(m) ==> reads_table(module_of(*m), name)
}

/// What is given for a module lacks what it asks for.
pub(crate) proof fn lemma_asked(of: Given, what: Lacks)
    requires
        lacking(of, what),
        of.module is Some,
    ensures
        asked(module_of(*of.module->Some_0), *of.env, what),
{
    reveal(asks_open);
    reveal(asks_order);
    reveal(asks_box);
    reveal(asks_table);
}

/// Whether these open values are the module's.
#[verifier::opaque]
pub open spec fn are_open(of: Given, all: Opens) -> bool {
    of.module matches Some(m) ==> forall|i: int|
        0 <= i < all.len() ==> holds_open(module_of(*m), #[trigger] all[i])
}

/// So of each of two lists.
pub(crate) broadcast proof fn lemma_open_both(of: Given, a: Opens, b: Opens)
    ensures
        #[trigger] are_open(of, a + b) <==> are_open(of, a) && are_open(of, b),
{
    reveal(are_open);
    if let Some(m) = of.module {
        let m = module_of(*m);
        if are_open(of, a + b) {
            assert forall|i: int| 0 <= i < a.len() implies holds_open(m, #[trigger] a[i]) by {
                assert((a + b)[i] == a[i]);
            }
            assert forall|i: int| 0 <= i < b.len() implies holds_open(m, #[trigger] b[i]) by {
                assert((a + b)[a.len() + i] == b[i]);
            }
        }
    }
}

/// And of each of many.
pub(crate) proof fn lemma_open_flat(of: Given, all: Seq<Opens>, k: int)
    requires
        are_open(of, all.flatten()),
        0 <= k < all.len(),
    ensures
        are_open(of, all[k]),
    decreases all.len(),
{
    broadcast use lemma_open_both;

    assert(all.flatten() == all.first() + all.drop_first().flatten());
    if k > 0 {
        lemma_open_flat(of, all.drop_first(), k - 1);
    }
}

/// None are.
pub(crate) broadcast proof fn lemma_open_none(of: Given)
    ensures
        #[trigger] are_open(of, Seq::empty()),
{
    reveal(are_open);
}

/// An open value that may stand for an option is one the module asks for.
pub(crate) broadcast proof fn lemma_asks_open<T>(of: Given, open: means::Open<T>)
    requires
        #[trigger] are_open(of, open_in(means::Choice::Open(open))),
    ensures
        asks_open(of, open.id),
        open.candidates is None ==> asks_order(of, open.id),
{
    reveal(are_open);
    reveal(asks_open);
    reveal(asks_order);
    reveal(opens_one);
    reveal(opens_order);
    reveal(open_in);
    let all = open_in(means::Choice::Open(open));
    assert(all[0] == open_of(open));
    if let Some(m) = of.module {
        assert(holds_open(module_of(*m), (open.id, open_of(open).1)));
    }
}

/// An environment that gives what is given, and `missing` or nothing else.
pub(crate) proof fn lemma_some_env(of: Given) -> (e: Env)
    ensures
        extends(e, given_by(of)),
{
    let given = given_by(of);
    Env {
        references: |name: Text|
            if given.references.contains_key(name) {
                given.references[name]
            } else {
                Seq::empty()
            },
        opened: |id: Text|
            if given.opened.contains_key(id) {
                given.opened[id]
            } else {
                Pick { nth: 0, value: Means::Missing }
            },
        orders: |id: Text, row: Record| Means::Missing,
        boxes: |a: Ask|
            match (given.boxes)(a.call.name, a.args) {
                Some(v) => Reply::Gives(v),
                None => Reply::Gives(Means::Missing),
            },
        order: match given.order {
            Some(order) => order,
            None => |site: Site, n: nat| Seq::new(n, |i: int| i),
        },
        came: given.came,
        estimates: |site: Site, v: Means| v,
    }
}

/// Whether a text is a pattern that some dialect does not read.
pub open spec fn is_unread(p: Text) -> bool {
    exists|d: Dialect, flags: Text, case: Case, asks: Asks| #[trigger]
        read_pattern(d, p, flags, case, asks) is None
}

/// Whether there is no answer only for want of steps or room, or for a pattern
/// that is not read.
pub open spec fn is_unanswered(why: Ended) -> bool {
    why matches Ended::Lacks(what) && (what is Budget || what is Depth || (
    what matches Lacks::Pattern(p) && is_unread(p@)))
}

/// Whether this is why there is no value, as the definition has it.
pub open spec fn ends(of: Given, why: Ended, stop: Stop) -> bool {
    match why {
        Ended::Row => stop is Row,
        Ended::Run => stop is Run,
        Ended::Off => stop is Off,
        Ended::Lacks(what) => lacking(of, what),
    }
}

/// Whether what was found is what the definition gives.
pub open spec fn is_fate(of: Given, r: Result<Value, Ended>, f: Fate<Means>) -> bool {
    match (r, f) {
        (Ok(v), Ok(w)) => value_of(v) == w,
        (Err(Ended::Lacks(what)), _) => lacking(of, what),
        (Err(why), Err(stop)) => ends(of, why, stop),
        _ => false,
    }
}

/// Whether an option was taken as every environment takes it that gives
/// these answers.
pub open spec fn is_taken<T: Word>(of: Given, c: means::Choice<T>, r: Result<T, Ended>) -> bool {
    match r {
        Ok(v) => forall|e: Env| #[trigger] extends(e, given_by(of)) ==> taken(e, c) == v,
        Err(Ended::Lacks(what)) => lacking(of, what),
        Err(_) => false,
    }
}

/// The name of an entry is where the definition finds it.
pub(crate) proof fn lemma_place<T>(of: Seq<(Text, T)>, name: Text, at: Option<int>)
    requires
        match at {
            Some(i) => 0 <= i < of.len() && of[i].0 == name && forall|k: int|
                0 <= k < i ==> (#[trigger] of[k]).0 != name,
            None => forall|k: int| 0 <= k < of.len() ==> (#[trigger] of[k]).0 != name,
        },
    ensures
        at matches Some(i) ==> named(of).contains_key(name) && named(of)[name] == of[i].1,
        at is None ==> !named(of).contains_key(name),
{
    lemma_first_at(of, name);
    let names = Seq::new(of.len(), |i: int| of[i].0);
    let j = first_at(of, name);
    match at {
        Some(i) => {
            assert(j == i) by {
                if j < 0 || j > i {
                    assert(of[i].0 != name);
                }
            }
            assert(names[i] == name);
        },
        None => {
            assert(!names.contains(name));
        },
    }
}

} // verus!
verus! {

/// An open term or predicate is one the module asks for.
pub(crate) proof fn lemma_open_one<T>(of: Given, open: means::Open<T>)
    requires
        are_open(of, seq![open_of(open)]),
    ensures
        asks_open(of, open.id),
{
    reveal(are_open);
    reveal(asks_open);
    reveal(opens_one);
    assert(seq![open_of(open)][0] == open_of(open));
    if let Some(m) = of.module {
        assert(holds_open(module_of(*m), (open.id, open_of(open).1)));
    }
}

} // verus!
/// What is given for no module.
#[verus_spec(r =>
    ensures
        *r.env == *env,
        r.module is None,
        r.came is None,
)]
pub(crate) fn alone(env: &Environment) -> Given<'_> {
    Given {
        env,
        module: None,
        came: None,
    }
}

/// Where a name first stands.
#[verus_spec(r =>
    ensures
        match r {
            Some(i) => i < of@.len() && of@[i as int].0@ == name@ && forall|k: int|
                0 <= k < i ==> (#[trigger] of@[k]).0@ != name@,
            None => forall|k: int| 0 <= k < of@.len() ==> (#[trigger] of@[k]).0@ != name@,
        },
)]
pub(crate) fn place_of<T>(of: &Vec<(String, T)>, name: &str) -> Option<usize> {
    let wanted = characters(name);
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            wanted@ == name@,
            forall|k: int| 0 <= k < i ==> (#[trigger] of@[k]).0@ != name@,
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        if same_text(wanted.as_slice(), of[i].0.as_str()) {
            return Some(i);
        }
        i += 1;
    }
    None
}

#[verus_verify]
impl Answers {
    /// The answer for some arguments.
    #[verus_spec(r =>
        ensures
            match r {
                Some(v) => answer_for(*self, values_of(*args)) == Some(value_of(v)),
                None => answer_for(*self, values_of(*args)) is None,
            },
    )]
    fn get(&self, args: &Vec<Value>) -> Option<Value> {
        let mut i: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= self.cases@.len(),
                case_for(self.cases@, values_of(*args), 0) == case_for(
                    self.cases@,
                    values_of(*args),
                    i as nat,
                ),
            decreases self.cases@.len() - i,
        ))]
        while i < self.cases.len() {
            if same_keys(&self.cases[i].0, args) {
                return Some(again(&self.cases[i].1));
            }
            i += 1;
        }
        match &self.otherwise {
            Some(v) => Some(again(v)),
            None => None,
        }
    }
}

#[verus_verify]
impl Given<'_> {
    /// What a box answers for some arguments.
    #[verus_spec(r =>
        requires
            asks_box(*self, name@),
        ensures
            match r {
                Ok(v) => (given_by(*self).boxes)(name@, values_of(*args)) == Some(value_of(v)),
                Err(Ended::Lacks(what)) => lacking(*self, what),
                Err(_) => false,
            },
    )]
    pub(crate) fn says(&self, name: &String, args: &Vec<Value>) -> Result<Value, Ended> {
        proof_decl! { let ghost all = boxes_of(self.env.boxes@); }
        let place = place_of(&self.env.boxes, name.as_str());
        proof! {
            match place {
                Some(i) => {
                    assert forall|k: int| 0 <= k < i implies (#[trigger] all[k]).0 != name@ by {
                        assert(self.env.boxes@[k].0@ != name@);
                    }
                    lemma_place(all, name@, Some(i as int));
                }
                None => {
                    assert forall|k: int| 0 <= k < all.len() implies (#[trigger] all[k]).0 != name@ by {
                        assert(self.env.boxes@[k].0@ != name@);
                    }
                    lemma_place(all, name@, None);
                }
            }
        }
        let found = match place {
            Some(i) => self.env.boxes[i].1.get(args),
            None => None,
        };
        match found {
            Some(v) => Ok(v),
            None => {
                proof! { assert((given_by(*self).boxes)(name@, values_of(*args)) is None); }
                Err(Ended::Lacks(Lacks::Box(name.clone())))
            }
        }
    }

    /// The rows of a reference table.
    #[verus_spec(r =>
        requires
            asks_table(*self, name@),
        ensures
            match r {
                Ok(rows) => given_by(*self).references.contains_key(name@)
                    && given_by(*self).references[name@] == rows_of(rows@),
                Err(Ended::Lacks(what)) => lacking(*self, what),
                Err(_) => false,
            },
    )]
    pub(crate) fn reference(&self, name: &String) -> Result<&Vec<Row>, Ended> {
        proof_decl! { let ghost all = tables_of(self.env.references@); }
        match place_of(&self.env.references, name.as_str()) {
            Some(i) => {
                proof! {
                    assert forall|k: int| 0 <= k < i implies (#[trigger] all[k]).0 != name@ by {
                        assert(self.env.references@[k].0@ != name@);
                    }
                    lemma_place(all, name@, Some(i as int));
                }
                Ok(&self.env.references[i].1)
            }
            None => {
                proof! {
                    assert forall|k: int| 0 <= k < all.len() implies (#[trigger] all[k]).0 != name@ by {
                        assert(self.env.references@[k].0@ != name@);
                    }
                    lemma_place(all, name@, None);
                }
                Err(Ended::Lacks(Lacks::Reference(name.clone())))
            }
        }
    }

    /// The answer for an open value.
    #[verus_spec(r =>
        ensures
            match r {
                Some(a) => given_by(*self).opened.contains_key(id@)
                    && given_by(*self).opened[id@] == pick_of(*a),
                None => !given_by(*self).opened.contains_key(id@),
            },
    )]
    fn answer(&self, id: &str) -> Option<&Answer> {
        proof_decl! { let ghost all = picks_of(self.env.open@); }
        match place_of(&self.env.open, id) {
            Some(i) => {
                proof! {
                    assert forall|k: int| 0 <= k < i implies (#[trigger] all[k]).0 != id@ by {
                        assert(self.env.open@[k].0@ != id@);
                    }
                    lemma_place(all, id@, Some(i as int));
                }
                Some(&self.env.open[i].1)
            }
            None => {
                proof! {
                    assert forall|k: int| 0 <= k < all.len() implies (#[trigger] all[k]).0 != id@ by {
                        assert(self.env.open@[k].0@ != id@);
                    }
                    lemma_place(all, id@, None);
                }
                None
            }
        }
    }

    /// Which of so many candidates an open value takes.
    #[verus_spec(r =>
        requires
            asks_open(*self, id@),
        ensures
            match r {
                Ok(i) => i < many && forall|e: Env| #[trigger] extends(e, given_by(*self)) ==> i == {
                    let nth = (e.opened)(id@).nth;
                    if nth < many { nth } else { 0 }
                },
                Err(Ended::Lacks(what)) => lacking(*self, what),
                Err(_) => false,
            },
    )]
    pub(crate) fn nth(&self, id: &String, many: usize) -> Result<usize, Ended> {
        match self.answer(id.as_str()) {
            // No module has an open value of no candidates.
            Some(_) if many == 0 => Err(Ended::Lacks(Lacks::Fit(id.clone()))),
            Some(Answer::Nth(n)) => {
                #[expect(clippy::cast_possible_truncation, reason = "it is below `many`")]
                let i = if *n < many as u64 { *n as usize } else { 0 };
                Ok(i)
            }
            Some(Answer::Is(_)) => Ok(0),
            None => Err(Ended::Lacks(Lacks::Open(id.clone()))),
        }
    }

    /// The value of an open one for which no candidate is known.
    #[verus_spec(r =>
        requires
            asks_open(*self, id@),
        ensures
            match r {
                Ok(v) => given_by(*self).opened.contains_key(id@) && forall|e: Env|
                    #[trigger] extends(e, given_by(*self)) ==> (e.opened)(id@).value == value_of(v),
                Err(Ended::Lacks(what)) => lacking(*self, what),
                Err(_) => false,
            },
    )]
    pub(crate) fn valued(&self, id: &String) -> Result<Value, Ended> {
        match self.answer(id.as_str()) {
            // The number of a candidate is no value.
            Some(Answer::Nth(_)) => Err(Ended::Lacks(Lacks::Fit(id.clone()))),
            Some(Answer::Is(v)) => Ok(again(v)),
            None => Err(Ended::Lacks(Lacks::Open(id.clone()))),
        }
    }

    /// Why an open predicate with no candidate has no value: what the module
    /// would have there is a predicate, which no [`Answer`] holds.
    #[verus_spec(r =>
        requires
            asks_open(*self, id@),
        ensures
            match r {
                Ended::Lacks(what) => lacking(*self, what),
                _ => false,
            },
    )]
    pub(crate) fn no_predicate(&self, id: &String) -> Ended {
        match self.answer(id.as_str()) {
            Some(_) => Ended::Lacks(Lacks::Fit(id.clone())),
            None => Ended::Lacks(Lacks::Open(id.clone())),
        }
    }

    /// Why an open order with no candidate places no row, likewise.
    #[verus_spec(r =>
        requires
            asks_open(*self, id@),
            asks_order(*self, id@),
        ensures
            match r {
                Ended::Lacks(what) => lacking(*self, what),
                _ => false,
            },
    )]
    pub(crate) fn no_order(&self, id: &String) -> Ended {
        match self.answer(id.as_str()) {
            Some(_) => Ended::Lacks(Lacks::Fit(id.clone())),
            None => Ended::Lacks(Lacks::Order(id.clone())),
        }
    }
}

#[verus_verify]
impl Ended {
    /// The same again.
    #[verus_spec(r =>
        ensures
            forall|of: Given, stop: Stop| #[trigger] ends(of, *self, stop) ==> ends(of, r, stop),
            self is Lacks == r is Lacks,
            match (*self, r) {
                (Ended::Lacks(a), Ended::Lacks(b)) => forall|of: Given|
                    #[trigger] lacking(of, a) ==> lacking(of, b),
                _ => true,
            },
    )]
    pub(crate) fn again(&self) -> Ended {
        match self {
            Ended::Row => Ended::Row,
            Ended::Run => Ended::Run,
            Ended::Off => Ended::Off,
            Ended::Lacks(what) => Ended::Lacks(match what {
                Lacks::Open(id) => Lacks::Open(id.clone()),
                Lacks::Fit(id) => Lacks::Fit(id.clone()),
                Lacks::Box(name) => Lacks::Box(name.clone()),
                Lacks::Reference(name) => Lacks::Reference(name.clone()),
                Lacks::Pick => Lacks::Pick,
                Lacks::Estimate => Lacks::Estimate,
                Lacks::Pattern(p) => Lacks::Pattern(p.clone()),
                Lacks::Order(id) => Lacks::Order(id.clone()),
                Lacks::Zone(zone) => Lacks::Zone(zone.clone()),
                Lacks::Function(kernel) => Lacks::Function(*kernel),
                Lacks::Depth => Lacks::Depth,
                Lacks::Budget => Lacks::Budget,
                Lacks::Range => Lacks::Range,
                Lacks::Module => Lacks::Module,
            }),
        }
    }
}
