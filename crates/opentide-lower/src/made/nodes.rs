//! What each node of a plan is read as, from what is under its names. A
//! constructor of [`crate::form`] says what it writes, `with` what it adds, and
//! the lemma of the node turns that into the plan the definition gives a
//! meaning to. An option left out is the one the definition takes for it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::{get, has_key, member};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form::{self, readers};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{
    Clash, Clock, Dir, DropKeep, Edge, JoinKind, KeepTies, ListKey, Maps, MissingKey, OnEmpty,
    PastApply, PastGroups, PastKeep, PickKind, Place, StepTies, Word,
};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::{
    Reads, each, each_pair, lemma_read_plan, lemma_there, put_in, says, says_plan, says_term,
    terms_say,
};
#[cfg(verus_keep_ghost)]
use crate::form::{Agg, Choice, From, Order, Predicate, Term, Value};

verus! {

/// Whether a value is read as an aggregate, by the readers of some depth.
#[verifier::opaque]
pub open spec fn says_aggregate(j: formal::Json, a: means::Aggregate) -> bool {
    exists|deep: nat| #[trigger] form::aggregate(readers(deep), j) == Some(a)
}

/// Whether a value is read as a step of a sequence.
#[verifier::opaque]
pub open spec fn says_step(j: formal::Json, s: means::Step) -> bool {
    exists|deep: nat| #[trigger] form::step(readers(deep), j) == Some(s)
}

/// Whether a value is read as a key of an order.
#[verifier::opaque]
pub open spec fn says_order_key(j: formal::Json, k: means::OrderKey) -> bool {
    exists|deep: nat| #[trigger] form::order_key(readers(deep), j) == Some(k)
}

/// Whether a value is read as an order, or as several nobody chooses from.
#[verifier::opaque]
pub open spec fn says_order(j: formal::Json, o: means::Choice<Seq<means::OrderKey>>) -> bool {
    exists|deep: nat| #[trigger] form::order(readers(deep), j) == Some(o)
}

/// Whether a value is read as a frame.
#[verifier::opaque]
pub open spec fn says_frame(j: formal::Json, f: means::Frame) -> bool {
    exists|deep: nat| #[trigger] form::frame(readers(deep), j) == Some(f)
}

/// Whether a value is read as the window of a source.
#[verifier::opaque]
pub open spec fn says_reach(j: formal::Json, r: means::Reach) -> bool {
    exists|deep: nat| #[trigger] form::reach(readers(deep), j) == Some(r)
}

/// Whether a value is read as a step of a `scan`.
#[verifier::opaque]
pub open spec fn says_scan_step(
    j: formal::Json,
    s: (means::Predicate, Seq<(Seq<char>, means::Term)>),
) -> bool {
    exists|deep: nat| #[trigger] form::scan_step(readers(deep), j) == Some(s)
}

/// What some readers read is what it says.
proof fn lemma_parts(r: form::Readers, deep: nat)
    requires
        r == readers(deep),
    ensures
        forall|j: formal::Json| (#[trigger] (r.plan)(j)) is Some ==> says_plan(j, (r.plan)(j)->0),
        forall|j: formal::Json| (#[trigger] (r.term)(j)) is Some ==> says_term(j, (r.term)(j)->0),
        forall|j: formal::Json|
            (#[trigger] (r.predicate)(j)) is Some ==> says(j, (r.predicate)(j)->0),
        forall|j: formal::Json|
            (#[trigger] form::aggregate(r, j)) is Some ==> says_aggregate(
                j,
                form::aggregate(r, j)->0,
            ),
        forall|j: formal::Json|
            (#[trigger] form::step(r, j)) is Some ==> says_step(j, form::step(r, j)->0),
        forall|j: formal::Json|
            (#[trigger] form::order(r, j)) is Some ==> says_order(j, form::order(r, j)->0),
        forall|j: formal::Json|
            (#[trigger] form::frame(r, j)) is Some ==> says_frame(j, form::frame(r, j)->0),
        forall|j: formal::Json|
            (#[trigger] form::reach(r, j)) is Some ==> says_reach(j, form::reach(r, j)->0),
        forall|j: formal::Json|
            (#[trigger] form::scan_step(r, j)) is Some ==> says_scan_step(
                j,
                form::scan_step(r, j)->0,
            ),
{
    reveal(says);
    reveal(says_term);
    reveal(says_plan);
    reveal(says_aggregate);
    reveal(says_step);
    reveal(says_order);
    reveal(says_frame);
    reveal(says_reach);
    reveal(says_scan_step);
}

/// A list of plans, each as it is read.
pub open spec fn plans_say(j: formal::Json, xs: Seq<means::Plan>) -> bool {
    j matches formal::Json::List(all) && all.len() == xs.len() && forall|i: int|
        0 <= i < all.len() ==> says_plan(#[trigger] all[i], xs[i])
}

/// The same of aggregates.
pub open spec fn aggregates_say(j: formal::Json, xs: Seq<means::Aggregate>) -> bool {
    j matches formal::Json::List(all) && all.len() == xs.len() && forall|i: int|
        0 <= i < all.len() ==> says_aggregate(#[trigger] all[i], xs[i])
}

/// Of steps.
pub open spec fn steps_say(j: formal::Json, xs: Seq<means::Step>) -> bool {
    j matches formal::Json::List(all) && all.len() == xs.len() && forall|i: int|
        0 <= i < all.len() ==> says_step(#[trigger] all[i], xs[i])
}

/// Of the steps of a `scan`.
pub open spec fn scan_steps_say(
    j: formal::Json,
    xs: Seq<(means::Predicate, Seq<(Seq<char>, means::Term)>)>,
) -> bool {
    j matches formal::Json::List(all) && all.len() == xs.len() && forall|i: int|
        0 <= i < all.len() ==> says_scan_step(#[trigger] all[i], xs[i])
}

/// Of rows of terms.
pub open spec fn rows_say(j: formal::Json, xs: Seq<Seq<means::Term>>) -> bool {
    j matches formal::Json::List(all) && all.len() == xs.len() && forall|i: int|
        0 <= i < all.len() ==> terms_say(#[trigger] all[i], xs[i])
}

/// Of names with a term each.
pub open spec fn pairs_say(j: formal::Json, xs: Seq<(Seq<char>, means::Term)>) -> bool {
    j matches formal::Json::List(all) && all.len() == xs.len() && forall|i: int|
        0 <= i < all.len() ==> (#[trigger] all[i] matches formal::Json::List(two) && two.len() == 2
            && two[0] == formal::Json::Str(xs[i].0) && says_term(two[1], xs[i].1))
}

/// Of pairs of terms.
pub open spec fn equals_say(j: formal::Json, xs: Seq<(means::Term, means::Term)>) -> bool {
    j matches formal::Json::List(all) && all.len() == xs.len() && forall|i: int|
        0 <= i < all.len() ==> (#[trigger] all[i] matches formal::Json::List(two) && two.len() == 2
            && says_term(two[0], xs[i].0) && says_term(two[1], xs[i].1))
}

/// A plan under a name.
pub open spec fn plan_under(j: formal::Json, key: Seq<char>, p: means::Plan) -> bool {
    get(j, key) matches Some(v) && says_plan(v, p)
}

/// A term under a name.
pub open spec fn term_under(j: formal::Json, key: Seq<char>, x: means::Term) -> bool {
    get(j, key) matches Some(v) && says_term(v, x)
}

/// A term under a name that may be left out.
pub open spec fn maybe_term_under(j: formal::Json, key: Seq<char>, x: Option<means::Term>) -> bool {
    match (get(j, key), x) {
        (Some(v), Some(x)) => says_term(v, x),
        (None, None) => true,
        _ => false,
    }
}

/// Names under a name.
pub open spec fn names_under(j: formal::Json, key: Seq<char>, of: Seq<Seq<char>>) -> bool {
    get(j, key) matches Some(v) && form::names(v) == Some(of)
}

/// Terms by name, under a name.
pub open spec fn pairs_under(
    j: formal::Json,
    key: Seq<char>,
    of: Seq<(Seq<char>, means::Term)>,
) -> bool {
    get(j, key) matches Some(v) && pairs_say(v, of)
}

/// An option under a name, and the one it is when it is left out.
pub open spec fn option_under<T: Word>(
    j: formal::Json,
    key: Seq<char>,
    default: Option<means::Choice<T>>,
    c: means::Choice<T>,
) -> bool {
    match get(j, key) {
        Some(v) => form::option::<T>(v) == Some(c),
        None => default == Some(c),
    }
}

/// An option under a name that may be left out, which then says nothing.
pub open spec fn maybe_under<T: Word>(
    j: formal::Json,
    key: Seq<char>,
    c: Option<means::Choice<T>>,
) -> bool {
    match (get(j, key), c) {
        (Some(v), Some(c)) => form::option::<T>(v) == Some(c),
        (None, None) => true,
        _ => false,
    }
}

/// A count under a name that may be left out.
pub open spec fn count_under(
    j: formal::Json,
    key: Seq<char>,
    n: Option<means::Choice<nat>>,
) -> bool {
    match (get(j, key), n) {
        (Some(v), Some(n)) => form::count(v) == Some(n),
        (None, None) => true,
        _ => false,
    }
}

/// The window a source reads: the run's when it says none.
pub open spec fn reach_under(j: formal::Json, window: means::Reach) -> bool {
    match get(j, "window"@) {
        Some(v) => says_reach(v, window),
        None => window is Run,
    }
}

/// The order a node reads its rows in.
pub open spec fn order_under(j: formal::Json, order: means::Choice<Seq<means::OrderKey>>) -> bool {
    get(j, "order"@) matches Some(v) && says_order(v, order)
}

/// The aggregates of a node.
pub open spec fn aggregates_under(j: formal::Json, aggs: Seq<means::Aggregate>) -> bool {
    get(j, "aggs"@) matches Some(v) && aggregates_say(v, aggs)
}

/// What a node does with a key that is missing, and with one that is a list.
pub open spec fn keyed_says(j: formal::Json, keys: means::Keyed) -> bool {
    &&& maybe_under::<MissingKey>(j, "missing_key"@, keys.missing)
    &&& option_under::<ListKey>(j, "list_key"@, Some(means::Choice::Set(ListKey::Whole)), keys.list)
}

/// Columns by name and by pattern; one left out names none.
pub open spec fn naming_says(
    j: formal::Json,
    exact: Seq<char>,
    like: Seq<char>,
    of: means::Naming,
) -> bool {
    &&& match get(j, exact) {
        Some(v) => form::names(v) == Some(of.names),
        None => of.names.len() == 0,
    }
    &&& match get(j, like) {
        Some(v) => form::names(v) == Some(of.like),
        None => of.like.len() == 0,
    }
}

/// Whether a value is a node with these members: under each name is what the last
/// of them with it says, and there are no others.
pub open spec fn is_node(
    j: formal::Json,
    name: Seq<char>,
    of: Seq<(Seq<char>, formal::Json)>,
) -> bool {
    j is Object && forall|k: Seq<char>| #[trigger]
        get(j, k) == member(seq![("node"@, formal::Json::Str(name))] + of, k)
}

/// Whether a node is another with more members.
pub open spec fn adds(
    j: formal::Json,
    r: formal::Json,
    more: Seq<(Seq<char>, formal::Json)>,
) -> bool {
    forall|name: Seq<char>, of: Seq<(Seq<char>, formal::Json)>| #[trigger]
        is_node(j, name, of) ==> is_node(r, name, of + more)
}

/// A node with nothing more is itself.
pub proof fn lemma_adds_none(j: formal::Json)
    ensures
        adds(j, j, Seq::empty()),
{
    assert forall|name: Seq<char>, of: Seq<(Seq<char>, formal::Json)>| #[trigger]
        is_node(j, name, of) implies is_node(j, name, of + Seq::empty()) by {
        assert(of + Seq::<(Seq<char>, formal::Json)>::empty() =~= of);
    }
}

/// What is put under a name is one member more.
pub broadcast proof fn lemma_adds_one(
    j: formal::Json,
    key: Seq<char>,
    v: formal::Json,
    r: formal::Json,
)
    requires
        #[trigger] put_in(j, key, v, r),
    ensures
        adds(j, r, seq![(key, v)]),
{
    assert forall|name: Seq<char>, of: Seq<(Seq<char>, formal::Json)>| #[trigger]
        is_node(j, name, of) implies is_node(r, name, of + seq![(key, v)]) by {
        let first = seq![("node"@, formal::Json::Str(name))] + of;
        let all = seq![("node"@, formal::Json::Str(name))] + (of + seq![(key, v)]);
        assert(all.drop_last() =~= first);
        assert(all.last() == (key, v));
        assert forall|k: Seq<char>| #[trigger] get(r, k) == member(all, k) by {
            if k != key {
                assert(get(r, k) == get(j, k));
            }
        }
    }
}

/// Two members more, one after the other.
pub proof fn lemma_adds_two(
    j: formal::Json,
    one: formal::Json,
    two: formal::Json,
    a: (Seq<char>, formal::Json),
    b: (Seq<char>, formal::Json),
)
    requires
        adds(j, one, seq![a]) || put_in(j, a.0, a.1, one),
        adds(one, two, seq![b]) || put_in(one, b.0, b.1, two),
    ensures
        adds(j, two, seq![a, b]),
{
    if put_in(j, a.0, a.1, one) {
        lemma_adds_one(j, a.0, a.1, one);
    }
    if put_in(one, b.0, b.1, two) {
        lemma_adds_one(one, b.0, b.1, two);
    }
    assert forall|name: Seq<char>, of: Seq<(Seq<char>, formal::Json)>| #[trigger]
        is_node(j, name, of) implies is_node(two, name, of + seq![a, b]) by {
        assert(is_node(one, name, of + seq![a]));
        assert(of + seq![a] + seq![b] =~= of + seq![a, b]);
    }
}

/// A key of an order.
pub open spec fn order_key(k: (Term, Choice<Dir>, Choice<Place>)) -> formal::Json {
    formal::Json::Object(
        seq![("by"@, k.0.formal()), ("dir"@, k.1.formal()), ("missing"@, k.2.formal())],
    )
}

/// The end of a frame: a distance, or none.
pub open spec fn edge(of: Option<i64>) -> formal::Json {
    match of {
        Some(n) => formal::Json::Int(n as int),
        None => formal::Json::Null,
    }
}

/// Two names.
pub open spec fn two(of: (String, String)) -> formal::Json {
    formal::Json::List(seq![formal::Json::Str(of.0@), formal::Json::Str(of.1@)])
}

/// Pairs of names.
pub open spec fn each_two(of: Seq<(String, String)>) -> formal::Json {
    formal::Json::List(of.map_values(|n: (String, String)| two(n)))
}

/// Names by name.
pub open spec fn by_name(of: Seq<(String, String)>) -> formal::Json {
    formal::Json::Object(of.map_values(|n: (String, String)| (n.0@, formal::Json::Str(n.1@))))
}

/// Rows of terms.
pub open spec fn each_row(of: Seq<Vec<Term>>) -> formal::Json {
    formal::Json::List(of.map_values(|r: Vec<Term>| each(r@)))
}

/// Two terms that must be equal.
pub open spec fn equal(of: (Term, Term)) -> formal::Json {
    formal::Json::List(seq![of.0.formal(), of.1.formal()])
}

/// The pairs of a join.
pub open spec fn each_equal(of: Seq<(Term, Term)>) -> formal::Json {
    formal::Json::List(of.map_values(|e: (Term, Term)| equal(e)))
}

/// A step of a `scan`.
pub open spec fn update(of: (Predicate, Vec<(String, Term)>)) -> formal::Json {
    formal::Json::Object(seq![("when"@, of.0.formal()), ("set"@, each_pair(of.1@))])
}

/// Its steps.
pub open spec fn each_update(of: Seq<(Predicate, Vec<(String, Term)>)>) -> formal::Json {
    formal::Json::List(of.map_values(|s: (Predicate, Vec<(String, Term)>)| update(s)))
}

/// An aggregate as it is made: its column, its word, what it reads and its options.
pub open spec fn aggregate_json(name: Seq<char>, agg: Agg) -> formal::Json {
    formal::Json::Object(
        seq![("name"@, formal::Json::Str(name)), ("agg"@, formal::Json::Str(agg.says().0))]
            + match agg.reads() {
            Some(of) => seq![("of"@, of.formal())],
            None => Seq::empty(),
        } + agg.says().1,
    )
}

/// What an aggregate is read as, from what is under its names.
pub open spec fn aggregate_says(j: formal::Json, a: means::Aggregate) -> bool {
    &&& get(j, "name"@) == Some(formal::Json::Str(a.name))
    &&& form::agg(j) == Some(a.agg)
    &&& maybe_term_under(j, "of"@, a.of)
    &&& match (get(j, "where"@), a.condition) {
        (Some(v), Some(of)) => says(v, of),
        (None, None) => true,
        _ => false,
    }
    &&& a.each == has_key(j, "elements"@)
    &&& option_under::<bool>(j, "skip_missing"@, Some(means::Choice::Set(true)), a.skip_missing)
    &&& a.empty == form::on_nothing(j, a.agg)
    &&& match (get(j, "order"@), a.order) {
        (Some(v), Some(of)) => says_order(v, of),
        (None, None) => true,
        _ => false,
    }
    &&& count_under(j, "max"@, a.max)
    &&& match (get(j, "estimate"@), a.estimate) {
        (Some(v), Some(of)) => form::estimate(v) == Some(of),
        (None, None) => true,
        _ => false,
    }
}

/// An aggregate is read from what is under each of its names.
pub proof fn lemma_aggregate_says(j: formal::Json, a: means::Aggregate)
    requires
        says_aggregate(j, a),
    ensures
        aggregate_says(j, a),
{
    reveal(says_aggregate);
    let deep = choose|deep: nat| #[trigger] form::aggregate(readers(deep), j) == Some(a);
    reveal(form::aggregate);
    lemma_parts(readers(deep), deep);
}

/// What a step of a sequence is read as, from what is under its names.
pub open spec fn step_says(j: formal::Json, s: means::Step) -> bool {
    &&& get(j, "name"@) == Some(formal::Json::Str(s.name))
    &&& plan_under(j, "input"@, *s.input)
    &&& get(j, "by"@) matches Some(v) && terms_say(v, s.by)
    &&& match (get(j, "where"@), s.condition) {
        (Some(v), Some(of)) => says(v, of),
        (None, None) => true,
        _ => false,
    }
    &&& match get(j, "times"@) {
        Some(v) => form::count(v) == Some(s.times),
        None => s.times == means::Choice::Set(1nat),
    }
    &&& match (get(j, "within"@), s.within) {
        (Some(v), Some(of)) => form::lasting(v) == Some(of),
        (None, None) => true,
        _ => false,
    }
    &&& maybe_under::<Edge>(j, "edge"@, s.edge)
    &&& s.forbid == has_key(j, "forbid"@)
    &&& maybe_under::<StepTies>(j, "ties"@, s.ties)
}

/// A step is read from what is under each of its names.
pub proof fn lemma_step_says(j: formal::Json, s: means::Step)
    requires
        says_step(j, s),
    ensures
        step_says(j, s),
{
    reveal(says_step);
    let deep = choose|deep: nat| #[trigger] form::step(readers(deep), j) == Some(s);
    reveal(form::step);
    lemma_parts(readers(deep), deep);
}

/// What a key of an order is read as, from what is under its names.
pub proof fn lemma_order_key(k: (Term, Choice<Dir>, Choice<Place>), o: means::OrderKey)
    requires
        says_order_key(order_key(k), o),
    ensures
        says_term(k.0.formal(), o.by),
        form::option::<Dir>(k.1.formal()) == Some(o.dir),
        form::option::<Place>(k.2.formal()) == Some(o.missing),
{
    letters!["by" "dir" "missing"];
    reveal(says_order_key);
    let j = order_key(k);
    let deep = choose|deep: nat| #[trigger] form::order_key(readers(deep), j) == Some(o);
    reveal(form::order_key);
    lemma_parts(readers(deep), deep);
    lemma_there(j->Object_0, 0);
    lemma_there(j->Object_0, 1);
    lemma_there(j->Object_0, 2);
}

/// An order that the query or its engine settles is read key by key.
pub proof fn lemma_order(of: Order, o: means::Choice<Seq<means::OrderKey>>)
    requires
        says_order(of.formal(), o),
    ensures
        o matches means::Choice::Set(keys) && keys.len() == of.0@.len() && forall|i: int|
            0 <= i < keys.len() ==> says_order_key(order_key(of.0@[i]), #[trigger] keys[i]),
{
    reveal(says_order);
    let deep = choose|deep: nat| #[trigger] form::order(readers(deep), of.formal()) == Some(o);
    reveal(form::order);
    let all = of.formal()->List_0;
    let keys = o->Set_0;
    assert forall|i: int| 0 <= i < keys.len() implies says_order_key(
        order_key(of.0@[i]),
        #[trigger] keys[i],
    ) by {
        reveal(says_order_key);
        assert(all[i] == order_key(of.0@[i]));
        assert(form::order_key(readers(deep), all[i]) == Some(keys[i]));
    }
}

/// A count that something states is read as that count, whoever states it.
pub proof fn lemma_count(n: u32, c: means::Choice<nat>)
    ensures
        form::count(n.formal()) == Some(c) ==> c == means::Choice::Set(n as nat),
        forall|who: From|
            form::count(#[trigger] by_whom(n.formal(), who)) == Some(c) ==> c == means::Choice::Set(
                n as nat,
            ),
{
    letters!["value" "from" "open"];
    reveal(form::count);
    assert forall|who: From| form::count(#[trigger] by_whom(n.formal(), who)) == Some(c) implies c
        == means::Choice::Set(n as nat) by {
        let of = by_whom(n.formal(), who)->Object_0;
        lemma_there(of, 0);
        lemma_there(of, 1);
    }
}

/// A limit with who set it, as [`Limit::by`](crate::form::Limit::by) writes it.
pub open spec fn by_whom(value: formal::Json, who: From) -> formal::Json {
    formal::Json::Object(seq![("value"@, value), ("from"@, who.formal())])
}

/// An option that is set is read as the word it was given.
pub proof fn lemma_set<T: Reads>(word: T, c: means::Choice<T>)
    requires
        form::option::<T>(word.formal()) == Some(c),
    ensures
        c == means::Choice::Set(word),
{
    word.lemma_reads();
}

/// A source: its names, its clock and the window it reads.
pub open spec fn source_says(j: formal::Json, p: means::Plan) -> bool {
    match p {
        means::Plan::Source { names, clock, window } => {
            &&& get(j, "name"@) matches Some(v) && form::one_or_more_names(v) == Some(names)
            &&& option_under::<Clock>(j, "clock"@, Some(means::Choice::Set(Clock::Time)), clock)
            &&& reach_under(j, window)
        },
        _ => false,
    }
}

/// A `source` is read from what is under each of its names.
pub proof fn lemma_source_says(j: formal::Json, p: means::Plan)
    requires
        says_plan(j, p),
        get(j, "node"@) == Some(formal::Json::Str("source"@)),
    ensures
        source_says(j, p),
{
    letters!["node" "source"];
    let deep = lemma_read_plan(j, p);
    reveal(form::plan_form);
    reveal(form::source_form);
    lemma_parts(readers(deep), deep);
}

/// A table of the environment.
pub open spec fn reference_says(j: formal::Json, p: means::Plan) -> bool {
    match p {
        means::Plan::Reference { name, columns } => {
            &&& get(j, "name"@) == Some(formal::Json::Str(name))
            &&& names_under(j, "columns"@, columns)
        },
        _ => false,
    }
}

/// A `reference` is read from what is under each of its names.
pub proof fn lemma_reference_says(j: formal::Json, p: means::Plan)
    requires
        says_plan(j, p),
        get(j, "node"@) == Some(formal::Json::Str("reference"@)),
    ensures
        reference_says(j, p),
{
    letters!["node" "source" "reference"];
    let deep = lemma_read_plan(j, p);
    reveal(form::plan_form);
    reveal(form::reference_form);
    lemma_parts(readers(deep), deep);
}

/// The alerts of a rule.
pub open spec fn alerts_says(j: formal::Json, p: means::Plan) -> bool {
    match p {
        means::Plan::Alerts { rule, clock, window } => {
            &&& get(j, "rule"@) == Some(formal::Json::Str(rule))
            &&& option_under::<Clock>(j, "clock"@, Some(means::Choice::Set(Clock::Time)), clock)
            &&& reach_under(j, window)
        },
        _ => false,
    }
}

/// A `alerts` is read from what is under each of its names.
pub proof fn lemma_alerts_says(j: formal::Json, p: means::Plan)
    requires
        says_plan(j, p),
        get(j, "node"@) == Some(formal::Json::Str("alerts"@)),
    ensures
        alerts_says(j, p),
{
    letters!["node" "source" "reference" "alerts"];
    let deep = lemma_read_plan(j, p);
    reveal(form::plan_form);
    reveal(form::alerts_form);
    lemma_parts(readers(deep), deep);
}

/// Rows that are written.
pub open spec fn values_says(j: formal::Json, p: means::Plan) -> bool {
    match p {
        means::Plan::Values { columns, rows } => {
            &&& names_under(j, "columns"@, columns)
            &&& get(j, "rows"@) matches Some(v) && rows_say(v, rows)
        },
        _ => false,
    }
}

/// A `values` is read from what is under each of its names.
pub proof fn lemma_values_says(j: formal::Json, p: means::Plan)
    requires
        says_plan(j, p),
        get(j, "node"@) == Some(formal::Json::Str("values"@)),
    ensures
        values_says(j, p),
{
    letters!["node" "source" "reference" "alerts" "values"];
    let deep = lemma_read_plan(j, p);
    reveal(form::plan_form);
    reveal(form::values_form);
    lemma_parts(readers(deep), deep);
}

/// A plan by its name.
pub open spec fn ref_says(j: formal::Json, p: means::Plan) -> bool {
    match p {
        means::Plan::Ref { plan } => { &&& get(j, "plan"@) == Some(formal::Json::Str(plan)) },
        _ => false,
    }
}

/// A `ref` is read from what is under each of its names.
pub proof fn lemma_ref_says(j: formal::Json, p: means::Plan)
    requires
        says_plan(j, p),
        get(j, "node"@) == Some(formal::Json::Str("ref"@)),
    ensures
        ref_says(j, p),
{
    letters!["node" "source" "reference" "alerts" "values" "ref"];
    let deep = lemma_read_plan(j, p);
    reveal(form::plan_form);
    reveal(form::ref_form);
    lemma_parts(readers(deep), deep);
}

/// A filter, also one that something else than the query sets.
pub open spec fn filter_says(j: formal::Json, p: means::Plan) -> bool {
    match p {
        means::Plan::Filter { input, condition } => {
            &&& plan_under(j, "input"@, *input)
            &&& get(j, "where"@) matches Some(v) && says(v, condition)
        },
        _ => false,
    }
}

/// A `filter` is read from what is under each of its names.
pub proof fn lemma_filter_says(j: formal::Json, p: means::Plan)
    requires
        says_plan(j, p),
        get(j, "node"@) == Some(formal::Json::Str("filter"@)),
    ensures
        filter_says(j, p),
{
    letters!["node" "source" "reference" "alerts" "values" "ref" "filter"];
    let deep = lemma_read_plan(j, p);
    reveal(form::plan_form);
    reveal(form::filter_form);
    lemma_parts(readers(deep), deep);
}

/// New columns, and which of the row's own stay.
pub open spec fn map_says(j: formal::Json, p: means::Plan) -> bool {
    match p {
        means::Plan::Map { input, set, keep, drop } => {
            &&& plan_under(j, "input"@, *input)
            &&& pairs_under(j, "set"@, set)
            &&& (keep is Some) == (get(j, "keep"@) is Some || get(j, "keep_like"@) is Some)
            &&& keep matches Some(of) ==> naming_says(j, "keep"@, "keep_like"@, of)
            &&& naming_says(j, "drop"@, "drop_like"@, drop)
        },
        _ => false,
    }
}

/// A `map` is read from what is under each of its names.
pub proof fn lemma_map_says(j: formal::Json, p: means::Plan)
    requires
        says_plan(j, p),
        get(j, "node"@) == Some(formal::Json::Str("map"@)),
    ensures
        map_says(j, p),
{
    letters!["node" "source" "reference" "alerts" "values" "ref" "filter" "map"];
    let deep = lemma_read_plan(j, p);
    reveal(form::plan_form);
    reveal(form::map_form);
    lemma_parts(readers(deep), deep);
}

/// A row for each element.
pub open spec fn expand_says(j: formal::Json, p: means::Plan) -> bool {
    match p {
        means::Plan::Expand { input, columns, index, missing, empty, maps } => {
            &&& plan_under(j, "input"@, *input)
            &&& get(j, "columns"@) matches Some(v) && form::two_names(v) == Some(columns)
            &&& match index {
                Some(name) => get(j, "index"@) == Some(formal::Json::Str(name)),
                None => get(j, "index"@) is None,
            }
            &&& option_under::<DropKeep>(j, "missing"@, None, missing)
            &&& option_under::<DropKeep>(j, "empty"@, None, empty)
            &&& option_under::<Maps>(j, "maps"@, Some(means::Choice::Set(Maps::One)), maps)
        },
        _ => false,
    }
}

/// A `expand` is read from what is under each of its names.
pub proof fn lemma_expand_says(j: formal::Json, p: means::Plan)
    requires
        says_plan(j, p),
        get(j, "node"@) == Some(formal::Json::Str("expand"@)),
    ensures
        expand_says(j, p),
{
    letters!["node" "source" "reference" "alerts" "values" "ref" "filter" "map" "expand"];
    let deep = lemma_read_plan(j, p);
    reveal(form::plan_form);
    reveal(form::expand_form);
    lemma_parts(readers(deep), deep);
}

/// A row for each window that holds its time.
pub open spec fn hop_says(j: formal::Json, p: means::Plan) -> bool {
    match p {
        means::Plan::Hop { input, time, size, step, origin, partial, start, end } => {
            &&& plan_under(j, "input"@, *input)
            &&& term_under(j, "time"@, time)
            &&& get(j, "size"@) matches Some(v) && form::lasting(v) == Some(size)
            &&& get(j, "step"@) matches Some(v) && form::lasting(v) == Some(step)
            &&& maybe_term_under(j, "origin"@, origin)
            &&& option_under::<DropKeep>(
                j,
                "partial"@,
                Some(means::Choice::Set(DropKeep::Keep)),
                partial,
            )
            &&& (exists|ends: Seq<Seq<char>>| #[trigger]
                names_under(j, "as"@, ends) && ends.len() == 2 && ends[0] == start && ends[1]
                    == end)
        },
        _ => false,
    }
}

/// A `hop` is read from what is under each of its names.
pub proof fn lemma_hop_says(j: formal::Json, p: means::Plan)
    requires
        says_plan(j, p),
        get(j, "node"@) == Some(formal::Json::Str("hop"@)),
    ensures
        hop_says(j, p),
{
    letters!["node" "source" "reference" "alerts" "values" "ref" "filter" "map" "expand" "hop"];
    let deep = lemma_read_plan(j, p);
    reveal(form::plan_form);
    reveal(form::hop_form);
    lemma_parts(readers(deep), deep);
    assert(names_under(j, "as"@, form::names(get(j, "as"@)->0)->0));
}

/// Every row of every table.
pub open spec fn union_says(j: formal::Json, p: means::Plan) -> bool {
    match p {
        means::Plan::Union { inputs, tag } => {
            &&& get(j, "inputs"@) matches Some(v) && plans_say(v, inputs)
            &&& match tag {
                Some(name) => get(j, "tag"@) == Some(formal::Json::Str(name)),
                None => get(j, "tag"@) is None,
            }
        },
        _ => false,
    }
}

/// A `union` is read from what is under each of its names.
pub proof fn lemma_union_says(j: formal::Json, p: means::Plan)
    requires
        says_plan(j, p),
        get(j, "node"@) == Some(formal::Json::Str("union"@)),
    ensures
        union_says(j, p),
{
    letters!["node" "source" "reference" "alerts" "values" "ref" "filter" "map" "expand" "hop" "union"];
    let deep = lemma_read_plan(j, p);
    reveal(form::plan_form);
    reveal(form::union_form);
    lemma_parts(readers(deep), deep);
}

/// A row for each combination of keys.
pub open spec fn group_says(j: formal::Json, p: means::Plan) -> bool {
    match p {
        means::Plan::Group { input, names, keys, aggs, max_groups, past, on_empty } => {
            &&& plan_under(j, "input"@, *input)
            &&& names.len() == keys.terms.len()
            &&& pairs_under(j, "keys"@, names.zip_with(keys.terms))
            &&& keyed_says(j, keys)
            &&& aggregates_under(j, aggs)
            &&& count_under(j, "max_groups"@, max_groups)
            &&& maybe_under::<PastGroups>(j, "past"@, past)
            &&& maybe_under::<OnEmpty>(j, "on_empty"@, on_empty)
        },
        _ => false,
    }
}

/// A `group` is read from what is under each of its names.
pub proof fn lemma_group_says(j: formal::Json, p: means::Plan)
    requires
        says_plan(j, p),
        get(j, "node"@) == Some(formal::Json::Str("group"@)),
    ensures
        group_says(j, p),
{
    letters!["node" "source" "reference" "alerts" "values" "ref" "filter" "map" "expand" "hop" "union" "group"];
    let deep = lemma_read_plan(j, p);
    reveal(form::plan_form);
    reveal(form::group_form);
    lemma_parts(readers(deep), deep);
    let of = form::pairs(get(j, "keys"@)->0, readers(deep).term)->0;
    assert(p->Group_names.zip_with(p->Group_keys.terms) =~= of);
    assert(aggregates_under(j, p->Group_aggs));
}

/// Each row with aggregates over its frame.
pub open spec fn window_says(j: formal::Json, p: means::Plan) -> bool {
    match p {
        means::Plan::Window { input, partition, order, frame, before, after, aggs } => {
            &&& plan_under(j, "input"@, *input)
            &&& get(j, "partition"@) matches Some(v) && terms_say(v, partition.terms)
            &&& keyed_says(j, partition)
            &&& order_under(j, order)
            &&& get(j, "frame"@) matches Some(v) && says_frame(v, frame)
            &&& get(j, "reset"@) is None ==> before is None && after is None
            &&& aggregates_under(j, aggs)
        },
        _ => false,
    }
}

/// A `window` is read from what is under each of its names.
pub proof fn lemma_window_says(j: formal::Json, p: means::Plan)
    requires
        says_plan(j, p),
        get(j, "node"@) == Some(formal::Json::Str("window"@)),
    ensures
        window_says(j, p),
{
    letters!["node" "source" "reference" "alerts" "values" "ref" "filter" "map" "expand" "hop" "union" "group" "window"];
    let deep = lemma_read_plan(j, p);
    reveal(form::plan_form);
    reveal(form::window_form);
    lemma_parts(readers(deep), deep);
    reveal(form::keyed_by);
}

/// Rows that update a state.
pub open spec fn scan_says(j: formal::Json, p: means::Plan) -> bool {
    match p {
        means::Plan::Scan { input, partition, order, state, steps, emit } => {
            &&& plan_under(j, "input"@, *input)
            &&& get(j, "partition"@) matches Some(v) && terms_say(v, partition.terms)
            &&& keyed_says(j, partition)
            &&& order_under(j, order)
            &&& pairs_under(j, "state"@, state)
            &&& get(j, "steps"@) matches Some(v) && scan_steps_say(v, steps)
            &&& get(j, "emit"@) matches Some(v) && says(v, emit)
        },
        _ => false,
    }
}

/// A `scan` is read from what is under each of its names.
pub proof fn lemma_scan_says(j: formal::Json, p: means::Plan)
    requires
        says_plan(j, p),
        get(j, "node"@) == Some(formal::Json::Str("scan"@)),
    ensures
        scan_says(j, p),
{
    letters!["node" "source" "reference" "alerts" "values" "ref" "filter" "map" "expand" "hop" "union" "group" "window" "session" "scan"];
    let deep = lemma_read_plan(j, p);
    reveal(form::plan_form);
    reveal(form::scan_form);
    lemma_parts(readers(deep), deep);
    reveal(form::keyed_by);
    assert(scan_steps_say(get(j, "steps"@)->0, p->Scan_steps));
    assert(pairs_under(j, "state"@, p->Scan_state));
}

/// A row for every point that has none.
pub open spec fn fill_says(j: formal::Json, p: means::Plan) -> bool {
    match p {
        means::Plan::Fill { input, keys, axis, from, to, step, set, on_empty } => {
            &&& plan_under(j, "input"@, *input)
            &&& names_under(j, "keys"@, keys)
            &&& get(j, "axis"@) == Some(formal::Json::Str(axis))
            &&& term_under(j, "from"@, from)
            &&& term_under(j, "to"@, to)
            &&& get(j, "step"@) matches Some(v) && form::amount(v) == Some(step)
            &&& pairs_under(j, "set"@, set)
            &&& maybe_under::<OnEmpty>(j, "on_empty"@, on_empty)
        },
        _ => false,
    }
}

/// A `fill` is read from what is under each of its names.
pub proof fn lemma_fill_says(j: formal::Json, p: means::Plan)
    requires
        says_plan(j, p),
        get(j, "node"@) == Some(formal::Json::Str("fill"@)),
    ensures
        fill_says(j, p),
{
    letters!["node" "source" "reference" "alerts" "values" "ref" "filter" "map" "expand" "hop" "union" "group" "window" "session" "scan" "fill"];
    let deep = lemma_read_plan(j, p);
    reveal(form::plan_form);
    reveal(form::fill_form);
    lemma_parts(readers(deep), deep);
}

/// The first rows of each group, in an order.
pub open spec fn keep_says(j: formal::Json, p: means::Plan) -> bool {
    match p {
        means::Plan::Keep { input, n, per, order, ties, past } => {
            &&& plan_under(j, "input"@, *input)
            &&& count_under(j, "n"@, Some(n))
            &&& match get(j, "per"@) {
                Some(v) => terms_say(v, per.terms),
                None => per.terms.len() == 0,
            }
            &&& keyed_says(j, per)
            &&& order_under(j, order)
            &&& option_under::<KeepTies>(j, "ties"@, Some(means::Choice::Set(KeepTies::Pick)), ties)
            &&& option_under::<PastKeep>(j, "past"@, Some(means::Choice::Set(PastKeep::Cut)), past)
        },
        _ => false,
    }
}

/// A `keep` is read from what is under each of its names.
pub proof fn lemma_keep_says(j: formal::Json, p: means::Plan)
    requires
        says_plan(j, p),
        get(j, "node"@) == Some(formal::Json::Str("keep"@)),
    ensures
        keep_says(j, p),
{
    letters!["node" "source" "reference" "alerts" "values" "ref" "filter" "map" "expand" "hop" "union" "group" "window" "session" "scan" "fill" "keep"];
    let deep = lemma_read_plan(j, p);
    reveal(form::plan_form);
    reveal(form::keep_form);
    lemma_parts(readers(deep), deep);
    assert(keyed_says(j, p->Keep_per));
}

/// Pairs of rows with equal keys.
pub open spec fn join_says(j: formal::Json, p: means::Plan) -> bool {
    match p {
        means::Plan::Join { kind, left, right, on, missing, list, condition, names, clash } => {
            &&& get(j, "kind"@) matches Some(v) && form::word_of::<JoinKind>(v) == Some(kind)
            &&& plan_under(j, "left"@, *left)
            &&& plan_under(j, "right"@, *right)
            &&& get(j, "on"@) matches Some(v) && equals_say(v, on)
            &&& maybe_under::<MissingKey>(j, "missing_key"@, missing)
            &&& option_under::<ListKey>(
                j,
                "list_key"@,
                Some(means::Choice::Set(ListKey::Whole)),
                list,
            )
            &&& match (get(j, "where"@), condition) {
                (Some(v), Some(of)) => says(v, of),
                (None, None) => true,
                _ => false,
            }
            &&& match get(j, "names"@) {
                Some(v) => form::names_by_name(v) == Some(names),
                None => names == Map::<Seq<char>, Seq<char>>::empty(),
            }
            &&& option_under::<Clash>(j, "clash"@, Some(means::Choice::Set(Clash::Left)), clash)
        },
        _ => false,
    }
}

/// A `join` is read from what is under each of its names.
pub proof fn lemma_join_says(j: formal::Json, p: means::Plan)
    requires
        says_plan(j, p),
        get(j, "node"@) == Some(formal::Json::Str("join"@)),
    ensures
        join_says(j, p),
{
    letters!["node" "source" "reference" "alerts" "values" "ref" "filter" "map" "expand" "hop" "union" "group" "window" "session" "scan" "fill" "keep" "join"];
    let deep = lemma_read_plan(j, p);
    reveal(form::plan_form);
    reveal(form::join_form);
    lemma_parts(readers(deep), deep);
    assert(equals_say(get(j, "on"@)->0, p->Join_on));
}

/// Steps that happen in their order.
pub open spec fn sequence_says(j: formal::Json, p: means::Plan) -> bool {
    match p {
        means::Plan::Sequence {
            steps,
            order,
            in_order,
            reuse,
            ties,
            within,
            edge,
            until,
            settled,
            pick,
            missing,
            list,
        } => {
            &&& get(j, "steps"@) matches Some(v) && steps_say(v, steps)
            &&& order_under(j, order)
            &&& option_under::<bool>(j, "in_order"@, Some(means::Choice::Set(true)), in_order)
            &&& option_under::<bool>(j, "reuse"@, Some(means::Choice::Set(false)), reuse)
            &&& option_under::<StepTies>(j, "ties"@, None, ties)
            &&& get(j, "within"@) matches Some(v) && match within {
                Some(of) => !(v is Null) && form::lasting(v) == Some(of),
                None => v is Null,
            }
            &&& maybe_under::<Edge>(j, "edge"@, edge)
            &&& (until is Some) == (get(j, "until"@) is Some)
            &&& maybe_under::<bool>(j, "settled"@, settled)
            &&& option_under::<PickKind>(j, "pick"@, None, pick)
            &&& maybe_under::<MissingKey>(j, "missing_key"@, missing)
            &&& option_under::<ListKey>(
                j,
                "list_key"@,
                Some(means::Choice::Set(ListKey::Whole)),
                list,
            )
        },
        _ => false,
    }
}

/// A `sequence` is read from what is under each of its names.
pub proof fn lemma_sequence_says(j: formal::Json, p: means::Plan)
    requires
        says_plan(j, p),
        get(j, "node"@) == Some(formal::Json::Str("sequence"@)),
    ensures
        sequence_says(j, p),
{
    letters!["node" "source" "reference" "alerts" "values" "ref" "filter" "map" "expand" "hop" "union" "group" "window" "session" "scan" "fill" "keep" "join" "sequence"];
    let deep = lemma_read_plan(j, p);
    reveal(form::plan_form);
    reveal(form::sequence_form);
    lemma_parts(readers(deep), deep);
    assert(steps_say(get(j, "steps"@)->0, p->Sequence_steps));
}

/// A plan run for each row.
pub open spec fn apply_says(j: formal::Json, p: means::Plan) -> bool {
    match p {
        means::Plan::Apply { input, params, plan, left, max, past } => {
            &&& plan_under(j, "input"@, *input)
            &&& pairs_under(j, "params"@, params)
            &&& plan_under(j, "plan"@, *plan)
            &&& get(j, "kind"@) matches Some(v) && form::word_of::<JoinKind>(v) == Some(
                if left {
                    JoinKind::Left
                } else {
                    JoinKind::Inner
                },
            )
            &&& count_under(j, "max"@, max)
            &&& maybe_under::<PastApply>(j, "past"@, past)
        },
        _ => false,
    }
}

/// A `apply` is read from what is under each of its names.
pub proof fn lemma_apply_says(j: formal::Json, p: means::Plan)
    requires
        says_plan(j, p),
        get(j, "node"@) == Some(formal::Json::Str("apply"@)),
    ensures
        apply_says(j, p),
{
    letters!["node" "source" "reference" "alerts" "values" "ref" "filter" "map" "expand" "hop" "union" "group" "window" "session" "scan" "fill" "keep" "join" "sequence" "path" "apply"];
    let deep = lemma_read_plan(j, p);
    reveal(form::plan_form);
    reveal(form::apply_form);
    lemma_parts(readers(deep), deep);
}

/// Rows that are also sent elsewhere.
pub open spec fn write_says(j: formal::Json, p: means::Plan) -> bool {
    match p {
        means::Plan::Write { input, target } => {
            &&& plan_under(j, "input"@, *input)
            &&& get(j, "target"@) == Some(formal::Json::Str(target))
        },
        _ => false,
    }
}

/// A `write` is read from what is under each of its names.
pub proof fn lemma_write_says(j: formal::Json, p: means::Plan)
    requires
        says_plan(j, p),
        get(j, "node"@) == Some(formal::Json::Str("write"@)),
    ensures
        write_says(j, p),
{
    letters!["node" "source" "reference" "alerts" "values" "ref" "filter" "map" "expand" "hop" "union" "group" "window" "session" "scan" "fill" "keep" "join" "sequence" "path" "apply" "box" "write"];
    let deep = lemma_read_plan(j, p);
    reveal(form::plan_form);
    reveal(form::write_form);
    lemma_parts(readers(deep), deep);
}

} // verus!
