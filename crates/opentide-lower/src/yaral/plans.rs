//! The plan of a query made of what was read: zero value filters, joins,
//! windows, the group and what comes after it.
//!
//! What is proved: the `group` has the keys of `match` and the bounds of its window behind them,
//! with the aggregates (`summed`), and the columns of `outcome` and the filters of `condition`
//! stand over it, or over the joined rows, in their order (`over_rows`); the counts that
//! `condition` reads are behind the aggregates of `outcome` (`gathered`), and an absent event reads
//! its zeros (`zeros_above`). Behind them stand the steps that come after, in their order
//! (`steps_behind`, `behind`). `materialize` gives a box, or a plan that is made of these
//! (`whole::is_whole`) by the lowering that it leaves, with the box for the windows without
//! events only where `condition` may hold of one (`whole::is_beside`), of which `whole` says what
//! the rows are. Where the joins are plain (`whole::joins_plainly`), its joined rows are the joins
//! of all inputs, or the rows of the one that it has, by the lines that it is given
//! (`whole::is_joined_up`), and where they are plain
//! but for events that may be absent, the left joins of those over the joins of the others
//! (`apart::is_up_apart`), and a rule that says nothing
//! behind its `condition` has no steps of its own there (`steps_said`); the steps of one that
//! says some are `tail`'s (`tail::tail_gives`). Events that may all be missing are joined only
//! where they share what [`joined_on_either`] says (`joins_either`), and a placeholder that
//! `from_function` of the meaning takes for a function's is one here, and no other (`is_function`).
//!
//! Verus: proved in #5246
use std::collections::BTreeSet;

use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_mir::json;
#[cfg(verus_keep_ghost)]
use opentide_semantics::{
    env::Scope,
    json as formal,
    meaning::World,
    module as means,
    value::{Text, Value},
};
use opentide_yaral::reading::{Kind, Line, Part, Query, Says, Setting, Sign};
use vstd::prelude::*;

use super::Placeholder;
#[cfg(verus_keep_ghost)]
use super::apart::{UpApart, is_up_apart, joins_apart, lemma_up_stands, stands_up};
#[cfg(verus_only)]
use super::boxes::lemma_grows_on;
#[cfg(verus_keep_ghost)]
use super::carried::above;
use super::carried::under;
#[cfg(verus_keep_ghost)]
use super::chained::{all_covered, all_put, is_chain, lines_of};
use super::coded::or_else;
use super::columns::spares_all;
#[cfg(verus_keep_ghost)]
use super::columns::{lemma_placed, none_optional, reads};
#[cfg(verus_keep_ghost)]
use super::conditions::{is_sifted, tests_of};
#[cfg(verus_keep_ghost)]
use super::exists::denies_none;
use super::exists::{ROW, may_hold_of_none};
#[cfg(verus_keep_ghost)]
use super::expr::lemma_placed_worth;
use super::fields::Input;
use super::fields::{self, Source};
#[cfg(verus_keep_ghost)]
use super::fits::{count_column, grows, has_own, proved_in, read_term};
#[cfg(verus_keep_ghost)]
use super::found::{lemma_sifted_alike, sets_of, stands_over};
use super::funcs::duration;
#[cfg(verus_keep_ghost)]
use super::grouping::{adds_bounds, groups_by, is_summed, lemma_groups_by};
#[cfg(verus_keep_ghost)]
use super::having::keeps_matched;
#[cfg(verus_keep_ghost)]
use super::joins::is_timed;
#[cfg(verus_keep_ghost)]
use super::joins::{Apart, events_at, input_over, is_order, joined_apart_as, joined_as, may_time};
#[cfg(verus_keep_ghost)]
use super::keyed::are_ids;
#[cfg(verus_keep_ghost)]
use super::meaning::stages::groups::{allows_zero, from_function, gives_call};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::reads::parts_of as stage_parts;
#[cfg(verus_keep_ghost)]
use super::meaning::stages::reads::sides;
#[cfg(verus_keep_ghost)]
use super::named::Names;
#[cfg(verus_keep_ghost)]
use super::own::zero_value;
#[cfg(verus_keep_ghost)]
use super::paired::{Link, spine};
use super::parts::parts_of;
#[cfg(verus_keep_ghost)]
use super::parts::preorder;
#[cfg(verus_keep_ghost)]
use super::parts::{children, lemma_child_below, pointed};
use super::query::{
    Conditions, Events, Outcomes, Rest, Window, WindowKind, assignment, bare_variable,
};
#[cfg(verus_keep_ghost)]
use super::shape::is_a_box;
use super::shape::{INPUTS, filtered, is_tall, mapped, stages, too_tall, whole_box};
#[cfg(verus_keep_ghost)]
use super::sifted::sets_turned;
use super::sliding::far_end;
use super::sorting::filtered_on;
#[cfg(verus_keep_ghost)]
use super::sorting::{lemma_times, times};
#[cfg(verus_keep_ghost)]
use super::steps::{is_over, is_step, same_keys, set_members};
#[cfg(verus_keep_ghost)]
use super::stood::is_joined;
use super::tail::{After, has_column, is_true};
#[cfg(verus_keep_ghost)]
use super::tail::{lemma_option_written, option_said};
#[cfg(verus_keep_ghost)]
use super::tail::{named_apart, tail_gives};
use super::variables::column_named;
#[cfg(verus_keep_ghost)]
use super::whole::{
    Joining, Whole, asks_a_value, is_beside, is_joined_up, is_whole, joins_plainly, lone_as,
    of_a_column, of_count, says_values, taken_by,
};
use super::{Ctx, Lowering};
use crate::form::{
    Aggregate, Boxed, Choice, Constant, From, Keys, Op, Order, Plan, Predicate, Term,
};
#[cfg(verus_keep_ghost)]
use crate::form::{Chosen as _, Value as _};
#[cfg(verus_keep_ghost)]
use crate::made::{call_json, compares, each, one, put_in};
#[cfg(verus_keep_ghost)]
use crate::made::{dressed, lemma_dressed_term, nodes::is_node, plainly, says_plan, says_term};
#[cfg(verus_keep_ghost)]
use crate::told::{gives, worth};
use crate::words::{BoxRows, MissingKey, OnEmpty, Truth};
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::get;
#[cfg(verus_keep_ghost)]
use opentide_semantics::{text::fold, words::Case};

verus! {

/// Whether `options` keeps what has a zero value: the last value that it gives
/// `allow_zero_values` is `true`, in any case of its letters. The meaning's `allows_zero` holds
/// then. It takes any `true`: two settings are a box ([`Lowering::refused_events`]), whose rows
/// are the vendor's.
pub(super) open spec fn zeros_kept(query: Query) -> bool {
    option_said(query.options@, "allow_zero_values"@) matches Some(v) && fold(Case::Ascii, v.1@)
        == "true"@
}

/// Whether a placeholder of `match` has a zero value that its filter compares with, or
/// one that is a value at all.
pub(super) open spec fn has_zero_filter(l: Lowering, name: Text) -> bool {
    l.placeholders.at(name) matches Some(found) && !found.made && (found.zero matches Some(zero)
        && !(zero is Message))
}

/// Whether a test is that one value is not the zero value of a type.
pub(super) open spec fn is_other_than(
    l: Lowering,
    zero: fields::Zero,
    column: Term,
    compared: Predicate,
    test: Predicate,
) -> bool {
    exists|value: Term, made: Term|
        {
            &&& #[trigger] dressed(value.formal(), made.formal())
            &&& l.profile.says().language == "yaral"@ ==> forall|w: World, s: Scope| #[trigger]
                worth(w, made, s, zero_value(w, zero))
            &&& compares(
                compared.formal(),
                column.formal(),
                Op::Eq(None),
                each(seq![value]),
                Truth::False.chosen(),
            )
            &&& put_in(compared.formal(), "negated"@, formal::Json::Bool(true), test.formal())
        }
}

/// Whether a test is another with who wrote it and where.
pub(super) open spec fn is_by_engine(of: Predicate, marked: Predicate, test: Predicate) -> bool {
    &&& put_in(of.formal(), "from"@, From::Engine.formal(), marked.formal())
    &&& dressed(test.formal(), marked.formal())
}

/// Whether a test reads the column of a placeholder and is that it is not the zero value of
/// its type: for an enumeration whose values are not listed, that it has a value.
pub(super) open spec fn is_filter_of(
    l: Lowering,
    name: Text,
    zero: fields::Zero,
    bare: Term,
    column: Term,
    unmarked: Predicate,
    test: Predicate,
) -> bool {
    &&& get(bare.formal(), "field"@) == Some(formal::Json::Str("$ph."@ + name))
    &&& dressed(column.formal(), bare.formal())
    &&& reads(column, means::Term::Field("$ph."@ + name, None))
    &&& if zero is EnumOpen {
        unmarked.formal() == one("present"@, column.formal()) && dressed(
            test.formal(),
            unmarked.formal(),
        )
    } else {
        &&& exists|marked: Predicate| #[trigger] is_by_engine(unmarked, marked, test)
        &&& exists|compared: Predicate| #[trigger]
            is_other_than(l, zero, column, compared, unmarked)
    }
}

/// Whether a filter, with the inputs that it stands on, is that of a placeholder.
pub(super) open spec fn is_zero_filter(
    l: Lowering,
    name: Text,
    filter: (Vec<usize>, Predicate),
) -> bool {
    &&& has_zero_filter(l, name)
    &&& {
        let found = l.placeholders.at(name)->Some_0;
        &&& forall|i: usize| #[trigger] filter.0@.contains(i) ==> found.inputs@.contains(i)
        &&& found.inputs@.len() > 0 ==> filter.0@.len() > 0
        &&& exists|bare: Term, column: Term, unmarked: Predicate| #[trigger]
            is_filter_of(l, name, found.zero->Some_0, bare, column, unmarked, filter.1)
    }
}

/// Whether some filters are those of the placeholders among the first `n` names: one for
/// each that has one, in the order of the names, and no other.
pub(super) open spec fn filtered_to(
    l: Lowering,
    keys: Seq<String>,
    by: Seq<int>,
    tests: Seq<(Vec<usize>, Predicate)>,
    n: int,
) -> bool {
    &&& by.len() == tests.len()
    &&& forall|j: int|
        0 <= j < by.len() ==> 0 <= #[trigger] by[j] < n && is_zero_filter(l, keys[by[j]]@, tests[j])
    &&& forall|i: int, j: int| 0 <= i < j < by.len() ==> #[trigger] by[i] < #[trigger] by[j]
    &&& forall|k: int| 0 <= k < n && has_zero_filter(l, (#[trigger] keys[k])@) ==> by.contains(k)
}

/// What `match_tests` gives: nothing in a search or where zero values are kept, else the
/// filters of the placeholders of `match`.
pub(super) open spec fn zero_filters_of(
    l: Lowering,
    query: Query,
    keys: Seq<String>,
    by: Seq<int>,
    tests: Seq<(Vec<usize>, Predicate)>,
) -> bool {
    &&& forall|name: Seq<char>| #[trigger]
        l.keys.has(name) == exists|k: int| 0 <= k < keys.len() && (#[trigger] keys[k])@ == name
    &&& if l.search || zeros_kept(query) || query.matched@.len() == 0 {
        tests.len() == 0 && by.len() == 0
    } else {
        filtered_to(l, keys, by, tests, keys.len() as int)
    }
}

/// A filter of a placeholder is one, from what is known of it.
proof fn lemma_is_zero_filter(
    l: Lowering,
    name: Text,
    found: Placeholder,
    filter: (Vec<usize>, Predicate),
    bare: Term,
    column: Term,
    unmarked: Predicate,
)
    requires
        l.placeholders.at(name) == Some(found),
        !found.made,
        found.zero is Some,
        !(found.zero->Some_0 is Message),
        forall|i: usize| #[trigger] filter.0@.contains(i) ==> found.inputs@.contains(i),
        found.inputs@.len() > 0 ==> filter.0@.len() > 0,
        is_filter_of(l, name, found.zero->Some_0, bare, column, unmarked, filter.1),
    ensures
        is_zero_filter(l, name, filter),
{
}

/// A name without a filter keeps the filters right.
proof fn lemma_none_filtered(
    l: Lowering,
    keys: Seq<String>,
    by: Seq<int>,
    tests: Seq<(Vec<usize>, Predicate)>,
    n: int,
)
    requires
        filtered_to(l, keys, by, tests, n),
        !has_zero_filter(l, keys[n]@),
    ensures
        filtered_to(l, keys, by, tests, n + 1),
{
}

/// So does a name with its filter behind the others.
proof fn lemma_one_filtered(
    l: Lowering,
    keys: Seq<String>,
    by: Seq<int>,
    tests: Seq<(Vec<usize>, Predicate)>,
    n: int,
    filter: (Vec<usize>, Predicate),
)
    requires
        0 <= n,
        filtered_to(l, keys, by, tests, n),
        is_zero_filter(l, keys[n]@, filter),
    ensures
        filtered_to(l, keys, by.push(n), tests.push(filter), n + 1),
{
    let (more, all) = (by.push(n), tests.push(filter));
    assert forall|k: int|
        0 <= k < n + 1 && has_zero_filter(l, (#[trigger] keys[k])@) implies more.contains(k) by {
        if k < n {
            let j = choose|j: int| 0 <= j < by.len() && by[j] == k;
            assert(more[j] == k);
        } else {
            assert(more[by.len() as int] == k);
        }
    }
    assert forall|j: int| 0 <= j < more.len() implies 0 <= #[trigger] more[j] < n + 1
        && is_zero_filter(l, keys[more[j]]@, all[j]) by {
        if j < by.len() {
            assert(0 <= by[j] < n);
        }
    }
}

/// Whether a query says nothing after its `condition`, and has no option.
pub(super) open spec fn ends_there(query: Query) -> bool {
    &&& query.dedup@.len() == 0
    &&& query.order@.len() == 0
    &&& query.limit@.len() == 0
    &&& query.select@.len() == 0
    &&& query.unselect@.len() == 0
    &&& query.export@.len() == 0
    &&& query.options@.len() == 0
}

/// Whether each input has the filters that it had, at their places, and maybe more behind them,
/// and nothing else of the lines has changed.
pub(super) open spec fn only_filters(was: Events, is: Events) -> bool {
    &&& is == (Events { filters: is.filters, ..was })
    &&& is.filters@.len() == was.filters@.len()
    &&& forall|k: int|
        #![trigger is.filters@[k]]
        #![trigger was.filters@[k]]
        0 <= k < was.filters@.len() ==> was.filters@[k]@.is_prefix_of(is.filters@[k]@)
}

/// Whether the filters that each input has more are those of the tests that stand on it, each
/// there, and no other.
pub(super) open spec fn put_on(
    was: Events,
    is: Events,
    tests: Seq<(Vec<usize>, Predicate)>,
    n: int,
) -> bool {
    &&& none_else(was, is, tests, n)
    &&& each_put(was, is, tests, n)
}

/// Whether the inputs have the filters of the zero values that `match` asks for
/// ([`zero_filters_of`]), each on those that it stands on, and no other more.
pub(super) open spec fn zeros_put(l: Lowering, query: Query, was: Events, is: Events) -> bool {
    &&& query.matched@.len() == 0 ==> is == was
    &&& query.matched@.len() > 0 ==> exists|
        keys: Seq<String>,
        by: Seq<int>,
        tests: Seq<(Vec<usize>, Predicate)>,
    | #[trigger]
        zero_filters_of(l, query, keys, by, tests) && put_on(was, is, tests, tests.len() as int)
}

/// Whether a filter of an input is the one of a test that stands on it.
pub(super) open spec fn is_put(
    tests: Seq<(Vec<usize>, Predicate)>,
    n: int,
    k: int,
    filter: Predicate,
) -> bool {
    exists|j: int|
        0 <= j < n && (#[trigger] tests[j]).0@.contains(k as usize) && filter.formal()
            == tests[j].1.formal()
}

/// Whether each filter that an input has more is the one of a test that stands on it.
pub(super) open spec fn none_else(
    was: Events,
    is: Events,
    tests: Seq<(Vec<usize>, Predicate)>,
    n: int,
) -> bool {
    forall|k: int, g: int|
        #![trigger is.filters@[k]@[g]]
        0 <= k < was.filters@.len() && was.filters@[k]@.len() <= g < is.filters@[k]@.len()
            ==> is_put(tests, n, k, is.filters@[k]@[g])
}

/// Whether an input has among its filters from `from` on the test.
pub(super) open spec fn has_filter(filters: Seq<Predicate>, from: int, test: Predicate) -> bool {
    exists|g: int| from <= g < filters.len() && (#[trigger] filters[g]).formal() == test.formal()
}

/// Whether each test is among the filters of each input that it stands on.
pub(super) open spec fn each_put(
    was: Events,
    is: Events,
    tests: Seq<(Vec<usize>, Predicate)>,
    n: int,
) -> bool {
    forall|j: int, k: int|
        #![trigger tests[j].0@.contains(k as usize)]
        0 <= j < n && 0 <= k < was.filters@.len() && tests[j].0@.contains(k as usize)
            ==> has_filter(is.filters@[k]@, was.filters@[k]@.len() as int, tests[j].1)
}

/// Whether the inputs have one test more than they had, as often as it names each.
spec fn adds_one(had: Events, is: Events, one: (Vec<usize>, Predicate)) -> bool {
    &&& is.filters@.len() == had.filters@.len()
    &&& forall|k: int|
        #![trigger is.filters@[k]]
        0 <= k < had.filters@.len() ==> {
            &&& is.filters@[k]@.len() == had.filters@[k]@.len() + times(
                one.0@,
                k,
                one.0@.len() as int,
            )
            &&& had.filters@[k]@.is_prefix_of(is.filters@[k]@)
            &&& forall|g: int|
                had.filters@[k]@.len() <= g < is.filters@[k]@.len() ==> (
                #[trigger] is.filters@[k]@[g]).formal() == one.1.formal()
        }
}

/// A test is put on an input just where it names it.
proof fn lemma_named_once(on: Seq<usize>, k: int)
    requires
        0 <= k <= usize::MAX,
    ensures
        times(on, k, on.len() as int) > 0 <==> on.contains(k as usize),
{
    lemma_times(on, k, on.len() as int);
    if on.contains(k as usize) {
        let m = choose|m: int| 0 <= m < on.len() && on[m] == k as usize;
        assert(on[m] == k);
    }
    if exists|m: int| 0 <= m < on.len() && #[trigger] on[m] == k {
        let m = choose|m: int| 0 <= m < on.len() && #[trigger] on[m] == k;
        assert(on[m] == k as usize);
    }
}

/// With one test more, a filter that an input has more is still that of a test.
proof fn lemma_none_else_on(
    was: Events,
    had: Events,
    is: Events,
    tests: Seq<(Vec<usize>, Predicate)>,
    n: int,
    k: int,
    g: int,
)
    requires
        0 <= n < tests.len(),
        only_filters(was, had),
        none_else(was, had, tests, n),
        adds_one(had, is, tests[n]),
        0 <= k < was.filters@.len() <= usize::MAX,
        was.filters@[k]@.len() <= g < is.filters@[k]@.len(),
    ensures
        is_put(tests, n + 1, k, is.filters@[k]@[g]),
{
    let filter = is.filters@[k]@[g];
    assert(had.filters@[k]@.is_prefix_of(is.filters@[k]@));
    if g < had.filters@[k]@.len() {
        assert(filter == had.filters@[k]@[g]);
        assert(is_put(tests, n, k, had.filters@[k]@[g]));
        let j = choose|j: int|
            0 <= j < n && (#[trigger] tests[j]).0@.contains(k as usize) && filter.formal()
                == tests[j].1.formal();
        assert(tests[j].0@.contains(k as usize));
    } else {
        lemma_named_once(tests[n].0@, k);
        assert(tests[n].0@.contains(k as usize));
    }
}

/// With one test more, each is still on the inputs that it names.
proof fn lemma_each_put_on(
    was: Events,
    had: Events,
    is: Events,
    tests: Seq<(Vec<usize>, Predicate)>,
    n: int,
    j: int,
    k: int,
)
    requires
        0 <= j <= n < tests.len(),
        only_filters(was, had),
        each_put(was, had, tests, n),
        adds_one(had, is, tests[n]),
        0 <= k < was.filters@.len() <= usize::MAX,
        tests[j].0@.contains(k as usize),
    ensures
        has_filter(is.filters@[k]@, was.filters@[k]@.len() as int, tests[j].1),
{
    assert(had.filters@[k]@.is_prefix_of(is.filters@[k]@));
    assert(was.filters@[k]@.is_prefix_of(had.filters@[k]@));
    if j < n {
        assert(has_filter(had.filters@[k]@, was.filters@[k]@.len() as int, tests[j].1));
        let g = choose|g: int|
            was.filters@[k]@.len() <= g < had.filters@[k]@.len() && (
            #[trigger] had.filters@[k]@[g]).formal() == tests[j].1.formal();
        assert(is.filters@[k]@[g] == had.filters@[k]@[g]);
    } else {
        lemma_named_once(tests[n].0@, k);
        let g = had.filters@[k]@.len() as int;
        assert(is.filters@[k]@[g].formal() == tests[n].1.formal());
    }
}

/// One test more, put on its inputs.
#[verifier::spinoff_prover]
proof fn lemma_put_on(
    was: Events,
    had: Events,
    is: Events,
    tests: Seq<(Vec<usize>, Predicate)>,
    n: int,
)
    requires
        0 <= n < tests.len(),
        only_filters(was, had),
        put_on(was, had, tests, n),
        was.filters@.len() <= usize::MAX,
        adds_one(had, is, tests[n]),
    ensures
        put_on(was, is, tests, n + 1),
{
    assert forall|k: int, g: int|
        #![trigger is.filters@[k]@[g]]
        0 <= k < was.filters@.len() && was.filters@[k]@.len() <= g
            < is.filters@[k]@.len() implies is_put(tests, n + 1, k, is.filters@[k]@[g]) by {
        lemma_none_else_on(was, had, is, tests, n, k, g);
    }
    assert forall|j: int, k: int|
        #![trigger tests[j].0@.contains(k as usize)]
        0 <= j < n + 1 && 0 <= k < was.filters@.len() && tests[j].0@.contains(
            k as usize,
        ) implies has_filter(is.filters@[k]@, was.filters@[k]@.len() as int, tests[j].1) by {
        lemma_each_put_on(was, had, is, tests, n, j, k);
    }
}

} // verus!
/// Whether a query says nothing after its `condition`.
#[verus_spec(r =>
    ensures
        r == ends_there(*query),
)]
pub(super) fn says_nothing_after(query: &Query) -> bool {
    query.dedup.is_empty()
        && query.order.is_empty()
        && query.limit.is_empty()
        && query.select.is_empty()
        && query.unselect.is_empty()
        && query.export.is_empty()
        && query.options.is_empty()
}

#[verus_verify]
impl Lowering<'_, '_> {
    /// The zero value filters of the match variables.
    #[verus_spec(
        ensures
            only_filters(*old(events), *final(events)),
            parts.matched@.len() == 0 ==> *final(events) == *old(events),
            parts.matched@.len() > 0 ==> exists|keys: Seq<String>, by: Seq<int>, tests: Seq<(Vec<usize>, Predicate)>|
                #[trigger] zero_filters_of(*self, *parts, keys, by, tests) && put_on(
                    *old(events),
                    *final(events),
                    tests,
                    tests.len() as int,
                ),
    )]
    pub(super) fn zero_filters(&self, parts: &Query, events: &mut Events) {
        let tests = self.zero_tests(parts);
        let mut n = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n <= tests@.len(),
                only_filters(*old(events), *events),
                tests@.len() == 0 ==> *events == *old(events),
                put_on(*old(events), *events, tests@, n as int),
            decreases tests@.len() - n,
        ))]
        while n < tests.len() {
            proof_decl! { let ghost before = *events; }
            filtered_on(&mut events.filters, tests[n].0.as_slice(), &tests[n].1);
            proof! {
                assert forall|k: int|
                    #![trigger events.filters@[k]]
                    #![trigger old(events).filters@[k]]
                    0 <= k < old(events).filters@.len() implies old(events).filters@[k]@.is_prefix_of(
                    events.filters@[k]@) by {
                    assert(before.filters@[k]@.is_prefix_of(events.filters@[k]@));
                    assert(old(events).filters@[k]@.is_prefix_of(before.filters@[k]@));
                }
                assert(old(events).filters@.len() == old(events).filters.len());
                lemma_put_on(*old(events), before, *events, tests@, n as int);
            }
            n += 1;
        }
    }

    /// The test of each match variable that its value is not the zero value, with the inputs
    /// that it is a filter of.
    #[verus_spec(r =>
        ensures
            parts.matched@.len() == 0 ==> r@.len() == 0,
            parts.matched@.len() > 0 ==> exists|keys: Seq<String>, by: Seq<int>| #[trigger]
                zero_filters_of(*self, *parts, keys, by, r@),
    )]
    fn zero_tests(&self, parts: &Query) -> Vec<(Vec<usize>, Predicate)> {
        if parts.matched.is_empty() {
            return Vec::new();
        }
        self.match_tests(parts)
    }

    /// The same where there is a `match`: a filter for each placeholder of it
    /// that has a zero value to compare with.
    #[verus_spec(r =>
        ensures
            exists|keys: Seq<String>, by: Seq<int>| #[trigger]
                zero_filters_of(*self, *parts, keys, by, r@),
    )]
    fn match_tests(&self, parts: &Query) -> Vec<(Vec<usize>, Predicate)> {
        let mut tests = Vec::new();
        let keys = self.keys.listed();
        if self.search || self.keeps_zeros(parts) {
            proof! { assert(zero_filters_of(*self, *parts, keys@, Seq::empty(), tests@)); }
            return tests;
        }
        let Some(clause) = parts.matched.first() else {
            proof! { assert(zero_filters_of(*self, *parts, keys@, Seq::empty(), tests@)); }
            return tests;
        };
        let place = self.session.place(clause.at);
        proof_decl! { let ghost mut by = Seq::<int>::empty(); }
        let mut n = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n <= keys@.len(),
                filtered_to(*self, keys@, by, tests@, n as int),
            decreases keys@.len() - n,
        ))]
        while n < keys.len() {
            let name = keys[n].as_str();
            proof_decl! { let ghost k = n as int; }
            n += 1;
            let Some(found) = self.placeholders.get(name) else {
                proof! { lemma_none_filtered(*self, keys@, by, tests@, k); }
                continue;
            };
            let (false, Some(zero)) = (found.made, &found.zero) else {
                proof! { lemma_none_filtered(*self, keys@, by, tests@, k); }
                continue;
            };
            // What is joined with one that has a value has that value too.
            let on = joined_on(&found.inputs, &self.optional);
            let column = Term::field(&column_named(name), None);
            proof_decl! { let ghost bare = column; }
            let column = column.at(place, &[]);
            proof_decl! { let ghost said = column; }
            proof! {
                assert forall|x: means::Term| #[trigger] says_term(said.formal(), x) implies x
                    == means::Term::Field("$ph."@ + name@, None) by {
                    lemma_dressed_term(said.formal(), bare.formal(), x);
                }
            }
            proof_decl! { let ghost mut unmarked: Predicate = arbitrary(); }
            let test = match (zero, zero.term(self.profile)) {
                (_, Some(value)) => {
                    proof_decl! { let ghost made = value; }
                    let value = value.at(place, &[]);
                    let values = vec![value];
                    proof! { assert(values@ =~= seq![values@[0]]); }
                    proof_decl! { let ghost held = values@[0]; }
                    let same = Predicate::test(column, Op::Eq(None), values, Truth::False);
                    proof_decl! { let ghost compared = same; }
                    let test = same.negated();
                    proof! {
                        unmarked = test;
                        assert(dressed(held.formal(), made.formal()));
                        assert(is_other_than(*self, *zero, said, compared, test));
                    }
                    test.from(From::Engine)
                }
                // Only a comparison says who wrote it.
                (fields::Zero::EnumOpen(_), None) => {
                    let test = Predicate::present(column);
                    proof! { unmarked = test; }
                    test
                }
                _ => {
                    proof! { lemma_none_filtered(*self, keys@, by, tests@, k); }
                    continue;
                }
            };
            proof_decl! { let ghost marked = test; }
            let test = test.at(place, &[]);
            proof! {
                assert(!(zero is EnumOpen) ==> is_by_engine(unmarked, marked, test));
                assert(is_filter_of(*self, name@, *zero, bare, said, unmarked, test));
                lemma_is_zero_filter(*self, name@, *found, (on, test), bare, said, unmarked);
                lemma_one_filtered(*self, keys@, by, tests@, k, (on, test));
                by = by.push(k);
            }
            tests.push((on, test));
        }
        proof! { assert(zero_filters_of(*self, *parts, keys@, by, tests@)); }
        tests
    }

    /// The tests of a rule that each match variable has a value, of those that
    /// [`Self::zero_tests`] has none for: a field whose zero is no value, as a whole time, and the
    /// column of a data table, or what arithmetic or an `if` gives, which may also be a zero value.
    #[verus_spec(r =>
        ensures
            r@.len() > 0 ==> says_values(*self, *parts),
    )]
    fn value_tests(&self, parts: &Query, at: ByteSpan) -> Vec<Predicate> {
        let mut tests = Vec::new();
        if self.search || self.keeps_zeros(parts) {
            return tests;
        }
        let keys = self.keys.listed();
        let mut n = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n <= keys@.len(),
                forall|name: Seq<char>| #[trigger]
                    self.keys.has(name) == exists|k: int| 0 <= k < keys@.len() && (#[trigger] keys@[k])@ == name,
                tests@.len() > 0 ==> says_values(*self, *parts),
            decreases keys@.len() - n,
        ))]
        while n < keys.len() {
            let name = keys[n].as_str();
            proof! { assert(self.keys.has(keys@[n as int]@)); }
            n += 1;
            let Some(found) = self.placeholders.get(name) else {
                continue;
            };
            // "if a placeholder is assigned to a function, queries don't" filter it.
            if is_function(parts, name) {
                continue;
            }
            let untyped = is_column(parts, name);
            let plain = matches!(found.zero, None | Some(fields::Zero::Message));
            if !(untyped || found.made || plain) {
                continue;
            }
            proof! { assert(asks_a_value(*self, *parts, name@)); }
            let value = self.placeholder_key(name, at);
            if untyped || found.made {
                tests.push(is_other(&value, Term::text(""), at));
                tests.push(is_other(&value, Term::constant(Constant::Int(0)), at));
            }
            tests.push(Predicate::present(value).at(at, &[]));
        }
        tests
    }

    /// Whether a query keeps what has a zero value.
    #[verus_spec(r =>
        ensures
            r == zeros_kept(*parts),
            r ==> allows_zero(*parts),
    )]
    fn keeps_zeros(&self, parts: &Query) -> bool {
        let kept = match self.option(parts, "allow_zero_values") {
            Some(value) => is_true(value),
            None => false,
        };
        proof! {
            if kept {
                lemma_option_written(parts.options@, "allow_zero_values"@);
            }
        }
        kept
    }
}

/// The inputs that a filter of a placeholder stands on: the first of those that
/// have to have an event, else all of them.
#[verus_spec(r =>
    ensures
        forall|i: usize| #[trigger] r@.contains(i) ==> inputs@.contains(i),
        inputs@.len() > 0 ==> r@.len() > 0,
)]
fn joined_on(inputs: &[usize], optional: &BTreeSet<usize>) -> Vec<usize> {
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= inputs@.len(),
        decreases inputs@.len() - n,
    ))]
    while n < inputs.len() {
        if !optional.contains(&inputs[n]) {
            let one = vec![inputs[n]];
            proof! {
                assert forall|i: usize| #[trigger] one@.contains(i) implies inputs@.contains(i) by {
                    assert(i == inputs@[n as int]);
                }
            }
            return one;
        }
        n += 1;
    }
    let mut all: Vec<usize> = Vec::new();
    while_all(inputs, &mut all);
    all
}

/// Puts every input behind a list.
#[verus_spec(
    requires
        old(all)@.len() == 0,
    ensures
        final(all)@ == inputs@,
)]
fn while_all(inputs: &[usize], all: &mut Vec<usize>) {
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= inputs@.len(),
            all@ == inputs@.take(n as int),
        decreases inputs@.len() - n,
    ))]
    while n < inputs.len() {
        all.push(inputs[n]);
        proof! { assert(all@ =~= inputs@.take(n + 1)); }
        n += 1;
    }
    proof! { assert(all@ =~= inputs@); }
}

/// That a value is not a zero value.
#[verus_verify]
fn is_other(value: &Term, zero: Term, at: ByteSpan) -> Predicate {
    let same = Predicate::test(
        value.again(),
        Op::Eq(None),
        vec![zero.at(at, &[])],
        Truth::False,
    );
    same.negated().at(at, &[])
}

#[verus_verify]
impl Lowering<'_, '_> {
    /// What tells the event or the row of an input from every other one, also in
    /// its copies.
    #[verus_spec(r =>
        ensures
            plainly(r.formal()),
            reads(
                r,
                read_term(
                    *self,
                    input as int,
                    if input < self.inputs@.len() && !has_own(self.inputs@[input as int].source) {
                        ROW@
                    } else {
                        "$id"@
                    },
                    Ctx::Above,
                ),
            ),
    )]
    pub(super) fn identity(&self, input: usize) -> Term {
        let name = if self.has_no_id(input) { ROW } else { "$id" };
        self.named(input, name, Ctx::Above)
    }
}

verus! {

/// The columns of a joined row that say its window, by the kind of the window of `match`.
pub(super) open spec fn window_names(window: Option<Window>) -> Seq<Seq<char>> {
    match window {
        Some(w) => match w.kind {
            WindowKind::Tumbling => seq!["$ws"@],
            WindowKind::Hop => seq!["$ws"@, "$we"@],
            _ => Seq::empty(),
        },
        None => Seq::empty(),
    }
}

/// Whether a column is that of a window name under the variable of the input `first`: the first of
/// the values of that name of `first` and of `input` that is there.
pub(super) open spec fn either_column(
    l: Lowering,
    first: usize,
    input: usize,
    name: Seq<char>,
    column: (String, Term),
) -> bool {
    &&& column.0@ == (if first < l.inputs@.len() {
        l.inputs@[first as int].shown@
    } else {
        Seq::empty()
    }) + "."@ + name
    &&& exists|a: Term, b: Term| #[trigger]
        coalesced(column.1, a, b) && reads(a, read_term(l, first as int, name, Ctx::Above))
            && reads(b, read_term(l, input as int, name, Ctx::Above))
}

/// Whether a term is `coalesce` of two others.
pub(super) open spec fn coalesced(term: Term, a: Term, b: Term) -> bool {
    dressed(term.formal(), call_json("coalesce"@, each(seq![a, b])))
}

/// Whether some rows are others with the window of either side: the same where the window is no
/// column, else with one column for each of [`window_names`], in one step.
pub(super) open spec fn either_said(
    l: Lowering,
    first: usize,
    input: usize,
    window: Option<Window>,
    j: formal::Json,
    from: formal::Json,
) -> bool {
    if window_names(window).len() == 0 {
        j == from
    } else {
        exists|set: Seq<(String, Term)>| #[trigger]
            are_either(l, first, input, window_names(window), set) && is_step(
                j,
                "map"@,
                set_members(from, set),
            )
    }
}

/// Whether some columns are those of some window names, in their order.
pub(super) open spec fn are_either(
    l: Lowering,
    first: usize,
    input: usize,
    names: Seq<Seq<char>>,
    set: Seq<(String, Term)>,
) -> bool {
    set.len() == names.len() && forall|k: int|
        0 <= k < set.len() ==> either_column(l, first, input, names[k], #[trigger] set[k])
}

} // verus!
#[verus_verify]
impl Lowering<'_, '_> {
    /// The window of a joined row of which either side may have no event ([`either_said`]).
    #[verus_spec(r =>
        ensures
            either_said(
                *self,
                first,
                input,
                match window {
                    Some(w) => Some(*w),
                    None => None,
                },
                r.formal(),
                plan.formal(),
            ),
    )]
    pub(super) fn either_window(
        &self,
        plan: Plan,
        first: usize,
        input: usize,
        window: Option<&Window>,
        at: ByteSpan,
    ) -> Plan {
        proof_decl! {
            let ghost of = match window {
                Some(w) => Some(*w),
                None => None,
            };
        }
        let (start, end) = match window {
            Some(w) => (
                matches!(w.kind, WindowKind::Tumbling | WindowKind::Hop),
                matches!(w.kind, WindowKind::Hop),
            ),
            None => (false, false),
        };
        if !start {
            return plan;
        }
        let mut set: Vec<(String, Term)> = Vec::new();
        set.push(self.either_column(first, input, "$ws", at));
        if end {
            set.push(self.either_column(first, input, "$we", at));
        }
        proof_decl! { let ghost (columns, from) = (set@, plan.formal()); }
        let made = plan.map(set);
        proof_decl! { let ghost bare = made.formal(); }
        let r = made.at(at, &[]);
        proof! {
            assert(is_node(bare, "map"@, set_members(from, columns)));
            assert(dressed(r.formal(), bare));
            assert(are_either(*self, first, input, window_names(of), columns));
        }
        r
    }

    /// One column of [`Self::either_window`].
    #[verus_spec(r =>
        ensures
            either_column(*self, first, input, name@, r),
    )]
    fn either_column(
        &self,
        first: usize,
        input: usize,
        name: &str,
        at: ByteSpan,
    ) -> (String, Term) {
        let one = self.named(first, name, Ctx::Above);
        let other = self.named(input, name, Ctx::Above);
        let (a, b) = (one.again().at(at, &[]), other.again().at(at, &[]));
        proof! {
            lemma_placed(a, one, read_term(*self, first as int, name@, Ctx::Above));
            lemma_placed(b, other, read_term(*self, input as int, name@, Ctx::Above));
        }
        proof_decl! { let ghost (x, y) = (a, b); }
        let sides = vec![a, b];
        proof_decl! { let ghost of = sides@; }
        let bare = Term::call("coalesce", sides);
        proof_decl! { let ghost called = bare.formal(); }
        let value = bare.at(at, &[]);
        let mut column = if first < self.inputs.len() {
            self.inputs[first].shown.as_str().to_owned()
        } else {
            String::new()
        };
        column.push('.');
        column.push_str(name);
        let r = (column, value);
        proof! {
            reveal_strlit(".");
            assert(of =~= seq![x, y]);
            assert(r.0@ =~= (if first < self.inputs@.len() {
                self.inputs@[first as int].shown@
            } else {
                Seq::empty()
            }) + "."@ + name@);
            assert(coalesced(r.1, x, y));
        }
        r
    }
}

impl Lowering<'_, '_> {
    /// Whether events of which each may be missing are joined by what they
    /// share alone, so that a row of either side has its keys and its window.
    #[verus_spec(r =>
        ensures
            r == joined_on_either(*self, *events, window),
    )]
    fn joins_either(&self, events: &Events, window: Option<&Window>) -> bool {
        let inputs = self.inputs.len();
        if !events.pairs.is_empty() || !events.wheres.is_empty() {
            return false;
        }
        let keys = self.keys.listed();
        if keys.is_empty() {
            proof! {
                assert forall|name: Text| !#[trigger] self.keys.has(name) by {}
            }
            return false;
        }
        proof! { assert(self.keys.has(keys@[0]@)); }
        let mut n = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n <= keys@.len(),
                inputs == self.inputs@.len(),
                forall|name: Text| #[trigger]
                    self.keys.has(name) == exists|k: int| 0 <= k < keys@.len() && (#[trigger] keys@[k])@ == name,
                forall|k: int| 0 <= k < n ==> shared_by_all(*self, (#[trigger] keys@[k])@),
            decreases keys@.len() - n,
        ))]
        while n < keys.len() {
            proof! { assert(self.keys.has(keys@[n as int]@)); }
            if !self.is_shared_by_all(keys[n].as_str()) {
                return false;
            }
            n += 1;
        }
        let held = self.placeholders.all();
        let mut n = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n <= held@.len(),
                held@ == self.placeholders.entries(),
                inputs == self.inputs@.len(),
                forall|k: int| 0 <= k < n ==> (#[trigger] held@[k]).1.inputs@.len() == 1
                    || shared_by_all(*self, held@[k].0@),
            decreases held@.len() - n,
        ))]
        while n < held.len() {
            if held[n].1.inputs.len() != 1 && !self.is_shared_by_all(held[n].0.as_str()) {
                return false;
            }
            n += 1;
        }
        let mut input = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                input <= inputs,
                inputs == self.inputs@.len(),
                forall|i: int| 0 <= i < input ==> #[trigger] is_timed(*self, i),
            decreases inputs - input,
        ))]
        while input < inputs {
            if !self.has_time(input) {
                return false;
            }
            input += 1;
        }
        proof! {
            assert forall|name: Text| #[trigger] self.keys.has(name) implies shared_by_all(*self, name) by {
                let k = choose|k: int| 0 <= k < keys@.len() && (#[trigger] keys@[k])@ == name;
                assert(shared_by_all(*self, keys@[k]@));
            }
        }
        match window {
            Some(window) => !matches!(window.kind, WindowKind::After(_) | WindowKind::Before(_)),
            None => true,
        }
    }

    /// Whether every input has a placeholder of this name.
    #[verus_spec(r =>
        ensures
            r == shared_by_all(*self, name@),
    )]
    fn is_shared_by_all(&self, name: &str) -> bool {
        let Some(found) = self.placeholders.get(name) else {
            return false;
        };
        let mut input = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                input <= self.inputs@.len(),
                self.placeholders.at(name@) == Some(*found),
                forall|i: usize| i < input ==> #[trigger] found.inputs@.contains(i),
            decreases self.inputs@.len() - input,
        ))]
        while input < self.inputs.len() {
            if !has_input(found, input) {
                return false;
            }
            input += 1;
        }
        true
    }
}

verus! {

/// Whether every input has the placeholder of a name.
pub(super) open spec fn shared_by_all(l: Lowering, name: Text) -> bool {
    l.placeholders.at(name) matches Some(found) && forall|i: usize|
        i < l.inputs@.len() ==> #[trigger] found.inputs@.contains(i)
}

/// Whether events of which each may be missing are joined by what they share alone: no two sides
/// are a key by a condition of their own and no condition waits for a join, `match` has a key,
/// every input has each key, a placeholder is one input's or every input's, every input has a
/// time, and no window is a sliding one.
pub(super) open spec fn joined_on_either(
    l: Lowering,
    events: Events,
    window: Option<&Window>,
) -> bool {
    &&& events.pairs@.len() == 0
    &&& events.wheres@.len() == 0
    &&& exists|name: Text| #[trigger] l.keys.has(name)
    &&& forall|name: Text| #[trigger] l.keys.has(name) ==> shared_by_all(l, name)
    &&& forall|k: int|
        0 <= k < l.placeholders.entries().len() ==> {
            ||| (#[trigger] l.placeholders.entries()[k]).1.inputs@.len() == 1
            ||| shared_by_all(l, l.placeholders.entries()[k].0@)
        }
    &&& forall|i: int| 0 <= i < l.inputs@.len() ==> #[trigger] is_timed(l, i)
    &&& !(window matches Some(window) && (window.kind is After || window.kind is Before))
}

} // verus!
/// Whether a placeholder is on an input.
#[verus_spec(r =>
    ensures
        r == found.inputs@.contains(input),
)]
fn has_input(found: &Placeholder, input: usize) -> bool {
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= found.inputs@.len(),
            forall|k: int| 0 <= k < n ==> #[trigger] found.inputs@[k] != input,
        decreases found.inputs@.len() - n,
    ))]
    while n < found.inputs.len() {
        if found.inputs[n] == input {
            return true;
        }
        n += 1;
    }
    false
}

#[verus_verify]
impl Lowering<'_, '_> {
    /// The name of the box that a whole query is and what it says, where a part of the query says
    /// what nothing here has. Only a `select` is read for that.
    #[verus_spec(
        ensures
            parts.select@.len() == 0 ==> *final(self) == *old(self),
    )]
    fn refused(
        &mut self,
        parts: &Query,
        events: &Events,
        window: Option<&Window>,
        grouped: bool,
    ) -> Option<(&'static str, &'static str)> {
        let first = self.refused_events(parts, events, window);
        if first.is_some() {
            return first;
        }
        if !self.staged && !parts.select.is_empty() && self.shows_twice(parts, grouped) {
            return Some(("yaral.select", "a column selected twice"));
        }
        self.refused_outcome(parts, window)
    }

    /// Whether a `select` has a column twice.
    #[verus_spec(r =>
        ensures
            *final(self) == *old(self),
            r ==> parts.select@.len() > 0,
            !r ==> forall|k: int| 0 <= k < parts.select@.len() ==> named_apart(
                *old(self),
                (#[trigger] parts.select@[k]).of@,
            ),
    )]
    fn shows_twice(&mut self, parts: &Query, grouped: bool) -> bool {
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= parts.select@.len(),
                *self == *old(self),
                forall|k: int| 0 <= k < i ==> named_apart(*old(self), (#[trigger] parts.select@[k]).of@),
            decreases parts.select@.len() - i,
        ))]
        while i < parts.select.len() {
            if self.selects_twice(&parts.select[i].of, grouped) {
                return true;
            }
            i += 1;
        }
        false
    }

    /// The same of the events and the sections after them.
    #[verus_spec(r =>
        ensures
            has_outer(*parts) <==> r == Some(
                ("yaral.outer_join", "a `left join` or `right join`"),
            ),
            r is None ==> !has_outer(*parts) && !mixes_bare(self.inputs@)
                && parts.matched@.len() <= 1 && parts.dedup@.len() <= 1
                && parts.limit@.len() + (if parts.limit_unsaid { 1int } else { 0 }) <= 1
                && (!self.staged ==> parts.select@.len() + parts.unselect@.len() <= 1)
                && !stands_twice(option_names(parts.options@)),
    )]
    fn refused_events(
        &self,
        parts: &Query,
        events: &Events,
        window: Option<&Window>,
    ) -> Option<(&'static str, &'static str)> {
        let pivot = match window {
            Some(Window {
                kind: WindowKind::After(p) | WindowKind::Before(p),
                ..
            }) => Some(*p),
            _ => None,
        };
        // Outside the events a join is an error of the check: it is no inner join either.
        let found = if outer_join(&parts.events)
            || outer_join(&parts.outcome)
            || outer_join(&parts.condition)
        {
            ("yaral.outer_join", "a `left join` or `right join`")
        } else if matches!(pivot, Some(p) if self.optional.contains(&p))
            || (self.all_optional() && !self.joins_either(events, window))
        {
            ("yaral.condition", "an event absent in one branch")
        } else if let Some(what) = self.unjoined(events, &self.join_order(events, window)) {
            ("yaral.condition", what)
        } else if bare_among_several(&self.inputs) {
            // No page says whether a bare field is of the event a variable
            // names or of one more.
            ("yaral.bare_field", "fields with and without a variable")
        } else if parts.matched.len() > 1 {
            ("yaral.match", "several `match` sections")
        } else if !self.staged
            && (parts.select.len() > 1
                || parts.unselect.len() > 1
                || (!parts.select.is_empty() && !parts.unselect.is_empty()))
        {
            ("yaral.select", "several `select` or `unselect` sections")
        } else if parts.limit.len() > 1 || (!parts.limit.is_empty() && parts.limit_unsaid) {
            // No page says which of them counts.
            ("yaral.limit", "several `limit` sections")
        } else if parts.dedup.len() > 1 {
            ("yaral.dedup", "several `dedup` sections")
        } else if twice(&options_named(&parts.options)) {
            // No page says which of them counts.
            ("yaral.options", "an option given twice")
        } else {
            return None;
        };
        Some(found)
    }

    /// The same of `outcome`.
    #[verus_spec(r =>
        ensures
            r == outcome_refused(*parts, self.keys, window is Some),
    )]
    fn refused_outcome(
        &self,
        parts: &Query,
        window: Option<&Window>,
    ) -> Option<(&'static str, &'static str)> {
        let mut names: Vec<String> = Vec::new();
        let mut unsaid = false;
        let mut clash = false;
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= parts.outcome@.len(),
                unsaid == exists|k: int| 0 <= k < i && !is_comparison(#[trigger] parts.outcome@[k]),
                names@.map_values(|n: String| n@) == names_assigned(parts.outcome@.take(i as int)),
                clash == exists|k: int| 0 <= k < names@.len() && taken(
                    self.keys,
                    window is Some,
                    (#[trigger] names@[k])@,
                ),
            decreases parts.outcome@.len() - i,
        ))]
        while i < parts.outcome.len() {
            let line = &parts.outcome[i];
            if assignment(line).is_none() {
                unsaid = true;
            }
            proof! {
                // Each way of `assignment` says whether the line is a comparison.
                assert(unsaid == exists|k: int|
                    0 <= k < i + 1 && !is_comparison(#[trigger] parts.outcome@[k]));
            }
            proof! {
                assert(parts.outcome@.take(i + 1).drop_last() =~= parts.outcome@.take(i as int));
            }
            proof_decl! {
                let ghost before = names@;
                let ghost clashed = clash;
            }
            if let Some(name) = assigned(line) {
                let here = self.keys.contains(name.as_str())
                    || (window.is_some() && is_bound(name.as_str()));
                clash = clash || here;
                names.push(name);
                proof! {
                    assert(names@.map_values(|n: String| n@) =~= before.map_values(|n: String| n@).push(
                        names@.last()@,
                    ));
                    assert forall|k: int| 0 <= k < before.len() implies #[trigger] names@[k] == before[k] by {}
                    if here {
                        assert(taken(self.keys, window is Some, names@[before.len() as int]@));
                    }
                    if clashed {
                        let k = choose|k: int| 0 <= k < before.len() && taken(
                            self.keys,
                            window is Some,
                            (#[trigger] before[k])@,
                        );
                        assert(taken(self.keys, window is Some, names@[k]@));
                    }
                    assert forall|k: int| 0 <= k < names@.len() && taken(
                        self.keys,
                        window is Some,
                        (#[trigger] names@[k])@,
                    ) implies clashed || here by {
                        if k < before.len() {
                            assert(names@[k] == before[k]);
                        }
                    }
                }
            }
            i += 1;
        }
        proof! {
            assert(parts.outcome@.take(i as int) =~= parts.outcome@);
            let all = names_assigned(parts.outcome@);
            if clash {
                let k = choose|k: int| 0 <= k < names@.len() && taken(
                    self.keys,
                    window is Some,
                    (#[trigger] names@[k])@,
                );
                assert(all[k] == names@[k]@);
            } else {
                assert forall|k: int| 0 <= k < all.len() implies !taken(
                    self.keys,
                    window is Some,
                    #[trigger] all[k],
                ) by {
                    assert(all[k] == names@[k]@);
                }
            }
        }
        let found = if unsaid {
            // Such as one in parentheses, which the page's form does not have.
            ("yaral.outcome", "a line that assigns no outcome variable")
        } else if twice(&names) {
            ("yaral.outcome", "an outcome variable assigned twice")
        } else if clash {
            // The result would have two columns of one name.
            (
                "yaral.outcome",
                "an outcome variable named as another column",
            )
        } else {
            return None;
        };
        Some(found)
    }

    /// The zero value filters, as [`Self::zero_filters`] adds them to `events`.
    #[verus_spec(r =>
        ensures
            only_filters(events, r),
            zeros_put(*self, *parts, events, r),
    )]
    fn with_zeros<'p>(&self, parts: &Query, mut events: Events<'p>) -> Events<'p> {
        self.zero_filters(parts, &mut events);
        events
    }

    /// The steps that the query says after its `condition`: none of a rule that says nothing there.
    #[verus_spec(r =>
        ensures
            !old(self).search && ends_there(*parts) ==> r@.len() == 0 && *final(self) == *old(self),
    )]
    fn steps_said(&mut self, parts: &Query, grouped: bool) -> Vec<(After, ByteSpan)> {
        if says_nothing_after(parts) && !self.search {
            return Vec::new();
        }
        self.sections_said(parts, grouped)
    }

    /// The same of a query that says something there, and of a search.
    #[verus_spec(r =>
        ensures
            tail_gives(*old(self), *final(self), *parts, grouped, r@),
    )]
    fn sections_said(&mut self, parts: &Query, grouped: bool) -> Vec<(After, ByteSpan)> {
        self.tail(parts, grouped)
    }

    /// The box of the windows without events, where the condition may hold of one.
    #[verus_spec(r =>
        ensures
            denies_none(*parts) ==> r is None,
    )]
    fn windows_of_none(&self, parts: &Query) -> Option<Boxed> {
        if may_hold_of_none(parts) {
            Some(self.empty_windows())
        } else {
            None
        }
    }

    /// Whether one choice of events may have several joined rows: there are several inputs, or
    /// one whose events are copied.
    #[verus_spec(r =>
        ensures
            r == has_copies(*self),
    )]
    fn may_repeat(&self) -> bool {
        if self.inputs.len() > 1 {
            return true;
        }
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= self.inputs@.len(),
                self.inputs@.len() <= 1,
                forall|k: int| 0 <= k < i ==> !(#[trigger] self.inputs@[k]).unnests_some(),
            decreases self.inputs@.len() - i,
        ))]
        while i < self.inputs.len() {
            if self.inputs[i].unnests() {
                return true;
            }
            i += 1;
        }
        false
    }

    /// The joined rows that are in a group of `match`: those with an event for each thing of it,
    /// and in a rule with a value of each.
    #[verus_spec(r =>
        ensures
            self.optional@.is_empty() ==> r == plan || says_values(*self, *parts),
            !self.optional@.is_empty() ==> exists|m: formal::Json| #[trigger]
                keeps_matched(m, plan.formal(), *self, *parts) && (r.formal() == m || says_values(*self, *parts)),
    )]
    fn grouped_rows(&self, parts: &Query, plan: Plan, at: ByteSpan) -> Plan {
        let plan = if self.optional.is_empty() {
            plan
        } else {
            self.with_match_events(parts, plan, at)
        };
        let mut valued = self.value_tests(parts, at);
        if valued.is_empty() {
            return plan;
        }
        let all = if valued.len() == 1 {
            valued.swap_remove(0)
        } else {
            Predicate::all(valued).at(at, &[])
        };
        plan.filter(all).at(at, &[])
    }

    /// Puts the whole query together: over its joined rows what [`Self::gathered`] makes of them,
    /// and over that the steps behind.
    #[verus_spec(r =>
        ensures
            is_a_box(r.formal()) || exists|of: Whole| #[trigger] is_whole(
                of,
                r.formal(),
                taken_by(grouped, rest.keys@),
                rest.window,
                outcomes,
                condition.filters@,
            ) && of.then == *final(self) && is_beside(of, rest.window, *parts) && (joins_plainly(
                *old(self), events, *parts, rest.window) ==> exists|join: Joining| #[trigger]
                is_joined_up(of, join, *old(self), events, *parts, rest.window, grouped))
                && stands_up(of, *old(self), events, *parts, rest.window, grouped),
    )]
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(
            clippy::manual_map,
            clippy::too_many_lines,
            reason = "Verus does not read what a closure gives, and most of the lines are the proof"
        )
    )]
    pub(super) fn materialize(
        &mut self,
        parts: &Query,
        events: Events,
        rest: Rest,
        outcomes: Outcomes,
        condition: Conditions,
        grouped: bool,
    ) -> Plan {
        proof_decl! {
            let ghost (said, made, tests) = (rest, outcomes, condition.filters@);
            let ghost mut of: Whole = arbitrary();
            let ghost (was, given) = (*self, events);
            let ghost plain = joins_plainly(was, given, *parts, said.window);
            let ghost lacking = joins_apart(was, given, *parts, said.window);
        }
        let at = self.session.place(parts.at);
        let Rest {
            keys,
            window,
            at: group_at,
        } = rest;
        if let Some((name, what)) = self.refused(parts, &events, window.as_ref(), grouped) {
            return whole_box(name, what, at);
        }
        if self.inputs.len() > INPUTS {
            return too_tall(at);
        }
        let events = self.with_zeros(parts, events);
        // All that the query reads is read before the plan of an input is made,
        // which has the columns that were read and no other.
        let order = self.join_order(&events, window.as_ref());
        proof! { if plain { lemma_no_wheres(was, events, order@); } }
        let joins = self.chains(&events, order.as_slice());
        proof_decl! { let ghost chained = *self; }
        proof! {
            broadcast use vstd::std_specs::btree::group_btree_axioms, vstd::laws_cmp::group_laws_cmp;
        }
        // Neither happens to a query that was read from a text.
        if self.optional.is_empty() && !self.lay_anew(parts) {
            return whole_box("yaral.field", "a column that is no field of the query", at);
        }
        if !spares_all(self.inputs.as_slice()) {
            return whole_box("yaral.field", "a field named as a column of the plan", at);
        }
        let tail = self.steps_said(parts, grouped);
        proof_decl! { let ghost at_joins = *self; }
        proof_decl! {
            let ghost chain = joins@[0]@[0]@;
            let ghost mut up: UpApart = arbitrary();
        }
        proof! {
            up.last = events;
            up.order = order@;
            up.joins = joins@;
            if lacking {
                lemma_up_stands(was, given, *parts, said.window, order@, joins@);
                assert(*self == was && tail@.len() == 0);
            }
        }
        proof! {
            if plain {
                assert(is_order(order@, was.inputs@.len() as int));
                assert(is_chain(was, chained, events, order@, chain));
                assert(grows(was, chained));
                lemma_grows_on(was, chained, at_joins);
                assert(is_chain(was, at_joins, events, order@, chain));
                assert(grows(was, at_joins) && *self == at_joins && tail@.len() == 0);
                assert forall|k: usize| k < was.inputs@.len() implies #[trigger] is_joined(chain, k) by {
                    assert(order@.contains(k));
                    let n = order@.index_of(k);
                    assert(chain[n].0 == order@[n]);
                }
                assert(chain[0].0 == order@[0]);
            }
        }
        let plan = if self.inputs.len() == 1 {
            self.input_plan(0, &events, window.as_ref())
        } else {
            self.joined(&events, window.as_ref(), order.as_slice(), joins)
        };
        proof_decl! { let ghost mut join: Joining = arbitrary(); }
        proof! {
            join.j = plan.formal();
            join.l = at_joins;
            join.last = events;
            join.chain = chain;
            if plain && was.inputs@.len() == 1 {
                let one = at_joins.inputs@[0];
                join.links = seq![Link { var: one.var@, plan: plan.formal(), keys: Seq::empty(), tests: Seq::empty() }];
                assert(chain[0].0 == 0);
                let base = choose|base: formal::Json| #[trigger] input_over(at_joins, events, said.window, 0, plan.formal(), base);
                assert(lone_as(at_joins, events, said.window, chain, join.links));
            } else if plain {
                join.links = choose|links: Seq<Link>| #[trigger] joined_as(at_joins, events, said.window, chain, links)
                    && spine(plan.formal(), links, links.len() as int);
            }
        }
        proof! {
            up.j = plan.formal();
            if lacking {
                up.apart = choose|apart: Apart| #[trigger] joined_apart_as(was, events, said.window, up.joins, plan.formal(), apart);
            }
        }
        // Nor is anything counted that no line asks for.
        if self.optional.is_empty()
            && !self.search
            && !self.counts.is_empty()
            && !self.may_count(parts)
        {
            return whole_box("yaral.count", "a count that the query does not ask for", at);
        }
        let (counted, counts) = self.taken_counts();
        proof! {
            reveal_strlit("$count.");
            assert forall|k: int| 0 <= k < counted@.len() implies of_count((#[trigger] counted@[k])@) by {
                assert(counted@[k]@[0] == "$count."@[0]);
            }
        }
        let group_at = self.session.place(match group_at {
            Some(at) => at,
            None => parts.at,
        });
        let blocks = match &window {
            Some(w) => matches!(w.kind, WindowKind::Tumbling),
            None => false,
        };
        // The page has a row with a count of 0 for a block without events.
        let none = if blocks {
            self.windows_of_none(parts)
        } else {
            None
        };
        let bounds = match &window {
            Some(window) => Some((self.timed_first(), window)),
            None => None,
        };
        let plan = if grouped {
            self.grouped_rows(parts, plan, group_at)
        } else {
            plan
        };
        proof! {
            of.l = *self;
            of.from = plan.formal();
            if lacking && grouped {
                assert(!self.optional@.is_empty());
                up.having = choose|m: formal::Json| #[trigger] keeps_matched(m, up.j, *self, *parts)
                    && (of.from == m || says_values(*self, *parts));
            }
            of.bounds = window_of(bounds);
            of.counts = counts@;
            of.beside = none is Some;
        }
        let by = if grouped {
            Some(Grouping {
                keys,
                window: bounds,
                counts,
            })
        } else {
            None
        };
        let plan = self.gathered(plan, by, outcomes, condition, none, group_at);
        // Copies of an event, or several rows of a table that match it, are
        // one detection of the event.
        let once = !grouped && !self.search && self.may_repeat();
        // A count that is no outcome is not a column of the result.
        let counted = if grouped { counted } else { Vec::new() };
        proof! {
            of.then = *self;
            of.mid = plan.formal();
            of.tail = tail@;
            of.counted = counted@;
        }
        let steps = self.steps_behind(once, tail, counted, at);
        proof! { of.steps = steps@; }
        let plan = behind(plan, steps);
        if is_tall(&plan) {
            return too_tall(at);
        }
        proof! {
            assert(is_whole(of, plan.formal(), taken_by(grouped, said.keys@),
                said.window, made, tests));
            assert(of.then == *self);
            assert(is_beside(of, said.window, *parts));
            if plain {
                assert(is_joined_up(of, join, was, given, *parts, said.window, grouped));
            }
            if lacking {
                assert(is_up_apart(of, up, was, given, *parts, said.window, grouped));
            }
        }
        plan
    }
}

verus! {

/// Whether a line is a `left join` or a `right join`.
pub(super) open spec fn has_outer_line(lines: Seq<Line>) -> bool {
    exists|i: int| 0 <= i < lines.len() && (#[trigger] lines[i]).says is Outer
}

/// Whether a query says a `left join` or a `right join`.
pub(super) open spec fn has_outer(query: Query) -> bool {
    has_outer_line(query.events@) || has_outer_line(query.outcome@) || has_outer_line(
        query.condition@,
    )
}

/// Whether an input reads the events or the detections.
pub(super) open spec fn of_events(input: Input) -> bool {
    input.source is Events || input.source is Detections
}

/// Whether two inputs or more read events, and the fields of one of them have no variable.
pub(super) open spec fn mixes_bare(inputs: Seq<Input>) -> bool {
    &&& exists|i: int, j: int|
        0 <= i < j < inputs.len() && of_events(#[trigger] inputs[i]) && of_events(
            #[trigger] inputs[j],
        )
    &&& exists|k: int|
        0 <= k < inputs.len() && of_events(#[trigger] inputs[k]) && inputs[k].var@.len() == 0
}

/// Whether a line is a comparison with no parentheses around it: the form of an assignment.
pub(super) open spec fn is_comparison(line: Line) -> bool {
    line.says matches Says::Part(part) && part.at == line.at && part.is is Compare
}

/// The outcome variables that some lines assign, in their order.
pub(super) open spec fn names_assigned(lines: Seq<Line>) -> Seq<Seq<char>>
    decreases lines.len(),
{
    if lines.len() == 0 {
        Seq::empty()
    } else {
        let before = names_assigned(lines.drop_last());
        match super::lines::assigned(lines.last()) {
            Some((x, _)) => before.push(x),
            None => before,
        }
    }
}

/// Whether two of some names are one.
pub(super) open spec fn stands_twice(names: Seq<Seq<char>>) -> bool {
    exists|i: int, j: int| 0 <= i < j < names.len() && #[trigger] names[i] == #[trigger] names[j]
}

/// The names of some options, in their order.
pub(super) open spec fn option_names(options: Seq<Setting>) -> Seq<Seq<char>> {
    options.map_values(|option: Setting| option.name@)
}

/// The same of names as the code holds them.
pub(super) open spec fn named_twice(names: Seq<String>) -> bool {
    stands_twice(names.map_values(|n: String| n@))
}

/// Whether a name is that of another column of the result: of a thing of `match`, or of a bound
/// of the window.
pub(super) open spec fn taken(keys: Names, windowed: bool, name: Seq<char>) -> bool {
    keys.has(name) || windowed && (name == "window_start"@ || name == "window_end"@)
}

/// What `outcome` says that nothing here has.
pub(super) open spec fn outcome_refused(query: Query, keys: Names, windowed: bool) -> Option<
    (&'static str, &'static str),
> {
    let names = names_assigned(query.outcome@);
    if exists|i: int|
        0 <= i < query.outcome@.len() && !is_comparison(#[trigger] query.outcome@[i]) {
        Some(("yaral.outcome", "a line that assigns no outcome variable"))
    } else if stands_twice(names) {
        Some(("yaral.outcome", "an outcome variable assigned twice"))
    } else if exists|k: int| 0 <= k < names.len() && taken(keys, windowed, #[trigger] names[k]) {
        Some(("yaral.outcome", "an outcome variable named as another column"))
    } else {
        None
    }
}

/// Whether one side of the `=` that a part is is the variable `name`, and the other a call, or
/// (`call` false) a column of a data table.
pub(super) open spec fn equals_one(part: Part, name: Seq<char>, call: bool) -> bool {
    exists|j: int|
        0 <= j < sides(part).len() && (#[trigger] sides(part)[j]).0 == name && (if call {
            sides(part)[j].1.is is Call
        } else {
            sides(part)[j].1.is is Column
        })
}

/// Whether some part of a line, however deep, is an `=` of the variable and a column of a data
/// table.
pub(super) open spec fn equals_in_line(line: Line, name: Seq<char>) -> bool {
    line.says matches Says::Part(part) && exists|m: int|
        0 <= m < preorder(part).len() && equals_one(#[trigger] preorder(part)[m], name, false)
}

/// The same of some line of `events`.
pub(super) open spec fn equals_in_events(query: Query, name: Seq<char>) -> bool {
    exists|k: int| 0 <= k < query.events@.len() && equals_in_line(#[trigger] query.events@[k], name)
}

/// Whether one of some lines is a `left join` or a `right join`.
#[verus_spec(r =>
    ensures
        r == has_outer_line(lines@),
)]
fn outer_join(lines: &[Line]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= lines@.len(),
            forall|k: int| 0 <= k < i ==> !((#[trigger] lines@[k]).says is Outer),
        decreases lines@.len() - i,
    ))]
    while i < lines.len() {
        if matches!(lines[i].says, Says::Outer(_)) {
            return true;
        }
        i += 1;
    }
    false
}

/// Whether two inputs or more read events, one of them by fields with no variable.
#[verus_spec(r =>
    ensures
        r == mixes_bare(inputs@),
)]
fn bare_among_several(inputs: &[Input]) -> bool {
    let mut count = 0usize;
    let mut bare = false;
    let mut i = 0;
    proof_decl! {
        let ghost mut first: int = 0;
        let ghost mut second: int = 0;
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= inputs@.len(),
            count <= i,
            count == 0 ==> forall|k: int| 0 <= k < i ==> !of_events(#[trigger] inputs@[k]),
            count >= 1 ==> 0 <= first < i && of_events(inputs@[first]),
            count == 1 ==> forall|k: int|
                0 <= k < i && k != first ==> !of_events(#[trigger] inputs@[k]),
            count >= 2 ==> first < second < i && of_events(inputs@[second]),
            bare == exists|k: int|
                0 <= k < i && of_events(#[trigger] inputs@[k]) && inputs@[k].var@.len() == 0,
        decreases inputs@.len() - i,
    ))]
    while i < inputs.len() {
        if matches!(inputs[i].source, Source::Events | Source::Detections) {
            proof! {
                if count == 0 {
                    first = i as int;
                } else {
                    second = i as int;
                }
            }
            count += 1;
            bare = bare || inputs[i].var.is_empty();
        }
        i += 1;
    }
    proof! {
        if count >= 2 {
            assert(of_events(inputs@[first]) && of_events(inputs@[second]));
        }
    }
    count > 1 && bare
}

/// Without a condition on several inputs each join has none.
proof fn lemma_no_wheres(l: Lowering, events: Events, order: Seq<usize>)
    requires
        events.wheres@.len() == 0,
        proved_in(l),
    ensures
        all_put(events),
        all_covered(l, events),
        forall|k: int| #[trigger] lines_of(events, order, k).len() == 0,
{
}

} // verus!
/// Whether some line of `events` assigns a variable what a function gives.
#[verus_spec(r =>
    ensures
        r == from_function(*parts, name@),
)]
fn is_function(parts: &Query, name: &str) -> bool {
    let lines = &parts.events;
    let mut i = 0;
    proof! { assert(lines@.take(0) =~= Seq::<Line>::empty()); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            lines@ == parts.events@,
            i <= lines@.len(),
            forall|k: int| 0 <= k < stage_parts(lines@.take(i as int)).len() ==> !gives_call(
                #[trigger] stage_parts(lines@.take(i as int))[k], name@),
        decreases lines@.len() - i,
    ))]
    while i < lines.len() {
        proof! {
            assert(lines@.take(i + 1).drop_last() =~= lines@.take(i as int));
            assert(lines@.take(i + 1).last() == lines@[i as int]);
        }
        let given = match &lines[i].says {
            Says::Part(line) => is_given_by_call(line, name),
            _ => false,
        };
        if given {
            proof! {
                let line = match lines@[i as int].says {
                    Says::Part(line) => line,
                    _ => arbitrary(),
                };
                let before = stage_parts(lines@.take(i as int));
                let upto = stage_parts(lines@.take(i + 1));
                assert(upto == before.push(line));
                lemma_parts_grow(lines@, i + 1);
                assert(stage_parts(lines@)[before.len() as int] == upto[before.len() as int]);
                assert(gives_call(stage_parts(lines@)[before.len() as int], name@));
            }
            return true;
        }
        i += 1;
    }
    proof! { assert(lines@.take(lines@.len() as int) =~= lines@); }
    false
}

/// Whether a part assigns a variable what a function gives: an `=` of the two, also as one of
/// the parts of an `and`.
#[verus_spec(r =>
    ensures
        r == gives_call(*part, name@),
    decreases *part,
)]
fn is_given_by_call(part: &Part, name: &str) -> bool {
    let Kind::And(of) = &part.is else {
        return is_equal_to(part, name, true);
    };
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            part.is == Kind::And(*of),
            forall|k: int| 0 <= k < i ==> !gives_call(#[trigger] of@[k], name@),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        proof! {
            assert(children(*part) == of@);
            lemma_child_below(*part, i as int);
        }
        if is_given_by_call(&of[i], name) {
            proof! { assert(gives_call(of@[i as int], name@)); }
            return true;
        }
        i += 1;
    }
    false
}

verus! {

/// The parts of the first lines are the first parts of the lines.
proof fn lemma_parts_grow(lines: Seq<Line>, n: int)
    requires
        0 <= n <= lines.len(),
    ensures
        stage_parts(lines.take(n)).len() <= stage_parts(lines).len(),
        forall|k: int|
            0 <= k < stage_parts(lines.take(n)).len() ==> #[trigger] stage_parts(lines)[k]
                == stage_parts(lines.take(n))[k],
    decreases lines.len(),
{
    if n == lines.len() {
        assert(lines.take(n) =~= lines);
    } else {
        lemma_parts_grow(lines.drop_last(), n);
        assert(lines.drop_last().take(n) =~= lines.take(n));
    }
}

} // verus!
/// Whether a line of `events` has a variable equal to a column of a data table.
#[verus_spec(r =>
    ensures
        r == of_a_column(*parts, name@),
)]
fn is_column(parts: &Query, name: &str) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= parts.events@.len(),
            forall|k: int| 0 <= k < i ==> !equals_in_line(#[trigger] parts.events@[k], name@),
        decreases parts.events@.len() - i,
    ))]
    while i < parts.events.len() {
        if let Says::Part(line) = &parts.events[i].says {
            let mut within: Vec<&Part> = Vec::new();
            proof! { assert(pointed(within@) =~= Seq::<Part>::empty()); }
            parts_of(line, &mut within);
            proof! { assert(pointed(within@) =~= preorder(*line)); }
            let mut n = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    i < parts.events@.len(),
                    n <= within@.len(),
                    pointed(within@) == preorder(*line),
                    parts.events@[i as int].says == Says::Part(*line),
                    forall|m: int| 0 <= m < n ==> !equals_one(
                        #[trigger] preorder(*line)[m],
                        name@,
                        false,
                    ),
                decreases within@.len() - n,
            ))]
            while n < within.len() {
                proof! { assert(pointed(within@)[n as int] == *within@[n as int]); }
                if is_equal_to(within[n], name, false) {
                    proof! {
                        assert(equals_in_line(parts.events@[i as int], name@));
                    }
                    return true;
                }
                n += 1;
            }
        }
        i += 1;
    }
    false
}

/// Whether one side of an `=` is the variable and the other a call, or a column.
#[verus_spec(r =>
    ensures
        r == equals_one(*part, name@, call),
)]
fn is_equal_to(part: &Part, name: &str, call: bool) -> bool {
    let Kind::Compare(a, Sign::Eq, b, _) = &part.is else {
        return false;
    };
    let left = is_the(a, name) && is_such(b, call);
    let right = is_the(b, name) && is_such(a, call);
    proof! {
        let all = sides(*part);
        if left {
            assert(all[0] == (name@, **b));
        }
        if right {
            let j = all.len() - 1;
            assert(all[j] == (name@, **a));
        }
    }
    left || right
}

/// Whether a part is the variable of a name.
#[verus_spec(r =>
    ensures
        r == (part.is matches Kind::Variable(of) && of@ == name@),
)]
fn is_the(part: &Part, name: &str) -> bool {
    match &part.is {
        Kind::Variable(of) => of.as_str() == name,
        _ => false,
    }
}

/// Whether a part is a call, or a column of a data table.
#[verus_spec(r =>
    ensures
        r == (if call { part.is is Call } else { part.is is Column }),
)]
fn is_such(part: &Part, call: bool) -> bool {
    match &part.is {
        Kind::Call(_) => call,
        Kind::Column(..) => !call,
        _ => false,
    }
}

/// What a query groups its joined rows by, where it does.
#[verus_verify]
struct Grouping<'w> {
    /// The things that `match` lists.
    keys: Vec<(String, Term)>,
    /// The window of `match`, and the input that its bounds are read from.
    window: Option<(usize, &'w Window)>,
    /// What `condition` counts, which the group has behind the aggregates of `outcome`.
    counts: Vec<Aggregate>,
}

verus! {

/// Whether some rows are what a query makes of its joined rows: over them a `group` by the keys
/// and the window, with the aggregates of `outcome` and then the counts, where it groups; and
/// over that, or over the joined rows, the columns of `outcome` and the filters of `condition`.
pub(super) open spec fn are_gathered(
    l: Lowering,
    j: formal::Json,
    from: formal::Json,
    by: Option<(Seq<(String, Term)>, Option<(int, WindowKind, int)>, Seq<Aggregate>)>,
    outcomes: Outcomes,
    filters: Seq<(Predicate, ByteSpan)>,
) -> bool {
    match by {
        Some((keys, window, counts)) => exists|group: formal::Json| #[trigger]
            is_summed(l, group, from, keys, window, outcomes.aggregates@ + counts) && stands_over(
                j,
                group,
                outcomes.after@,
                filters,
            ),
        None => stands_over(j, from, outcomes.rows@, filters),
    }
}

/// A window as the lemmas have it.
pub(super) open spec fn window_of(window: Option<(usize, &Window)>) -> Option<
    (int, WindowKind, int),
> {
    match window {
        Some((first, window)) => Some((first as int, window.kind, window.seconds as int)),
        None => None,
    }
}

/// Whether a column reads a zero of an input: it stands under the name of the first zero of that
/// name, and is worth what the row has there, or the zero where the row has nothing.
pub(super) open spec fn is_zeroed(one: Input, i: int, column: (String, Term)) -> bool {
    let (name, zero) = one.zeros@[i];
    &&& 0 <= i < one.zeros@.len()
    &&& column.0@ == above(one, name@)
    &&& forall|j: int| 0 <= j < i ==> above(one, (#[trigger] one.zeros@[j]).0@) != column.0@
    &&& plainly(zero.formal()) ==> forall|w: World, at: Scope, v: Value, u: Value|
        #![trigger gives(w, means::Term::Field(column.0@, None), at, v), worth(w, zero, at, u)]
        gives(w, means::Term::Field(column.0@, None), at, v) && worth(w, zero, at, u) ==> worth(
            w,
            column.1,
            at,
            if v is Missing {
                u
            } else {
                v
            },
        )
}

/// Whether a column reads one of the first `n` zeros of an input.
pub(super) open spec fn reads_zero(one: Input, n: int, column: (String, Term)) -> bool {
    exists|i: int| 0 <= i < n && #[trigger] is_zeroed(one, i, column)
}

/// Whether one of some columns has a name.
pub(super) open spec fn has_name(set: Seq<(String, Term)>, name: Text) -> bool {
    exists|k: int| 0 <= k < set.len() && (#[trigger] set[k]).0@ == name
}

/// Whether some columns are those of the first `n` zeros of an input, one for each name.
pub(super) open spec fn are_zeroed(one: Input, set: Seq<(String, Term)>, n: int) -> bool {
    &&& forall|k: int| 0 <= k < set.len() ==> reads_zero(one, n, #[trigger] set[k])
    &&& forall|i: int| 0 <= i < n ==> has_name(set, above(one, (#[trigger] one.zeros@[i]).0@))
    &&& forall|a: int, b: int|
        0 <= a < b < set.len() ==> (#[trigger] set[a]).0@ != (#[trigger] set[b]).0@
}

/// One zero more, of a name that has no column yet.
proof fn lemma_one_zero(
    one: Input,
    had: Seq<(String, Term)>,
    now: Seq<(String, Term)>,
    column: (String, Term),
    n: int,
)
    requires
        0 <= n < one.zeros@.len(),
        are_zeroed(one, had, n),
        now == had.push(column),
        is_zeroed(one, n, column),
        column.0@ == above(one, one.zeros@[n].0@),
        !has_name(had, column.0@),
    ensures
        are_zeroed(one, now, n + 1),
{
    hide(is_zeroed);
    assert forall|k: int| 0 <= k < now.len() implies reads_zero(one, n + 1, #[trigger] now[k]) by {
        if k < had.len() {
            assert(reads_zero(one, n, had[k]));
            let i = choose|i: int| 0 <= i < n && #[trigger] is_zeroed(one, i, had[k]);
            assert(is_zeroed(one, i, now[k]));
        } else {
            assert(is_zeroed(one, n, now[k]));
        }
    }
    assert forall|i: int| 0 <= i < n + 1 implies has_name(
        now,
        above(one, (#[trigger] one.zeros@[i]).0@),
    ) by {
        let name = above(one, one.zeros@[i].0@);
        if i < n {
            assert(has_name(had, name));
            let k = choose|k: int| 0 <= k < had.len() && (#[trigger] had[k]).0@ == name;
            assert(now[k].0@ == name);
        } else {
            assert(now[had.len() as int].0@ == name);
        }
    }
}

/// One zero more, of a name that has its column.
proof fn lemma_same_zeros(one: Input, had: Seq<(String, Term)>, n: int)
    requires
        0 <= n < one.zeros@.len(),
        are_zeroed(one, had, n),
        has_name(had, above(one, one.zeros@[n].0@)),
    ensures
        are_zeroed(one, had, n + 1),
{
    hide(is_zeroed);
    assert forall|k: int| 0 <= k < had.len() implies reads_zero(one, n + 1, #[trigger] had[k]) by {
        assert(reads_zero(one, n, had[k]));
        let i = choose|i: int| 0 <= i < n && #[trigger] is_zeroed(one, i, had[k]);
        assert(is_zeroed(one, i, had[k]));
    }
}

/// Whether some rows are others with the zeros of an input: the same rows where it has none,
/// else with these columns set in one step.
pub(super) open spec fn zeros_set(j: formal::Json, from: formal::Json, one: Input) -> bool {
    exists|set: Seq<(String, Term)>| #[trigger]
        are_zeroed(one, set, one.zeros@.len() as int) && if set.len() == 0 {
            j == from
        } else {
            is_step(j, "map"@, set_members(from, set))
        }
}

/// Whether a step keeps one row for each choice of events: the first of each combination of the
/// ids of the inputs whose rows have one, where a missing id is one of its own.
pub(super) open spec fn keeps_once(l: Lowering, step: After) -> bool {
    step matches After::Keep(n, per, order) && n == 1 && order.0@.len() == 0 && same_keys(per)
        && exists|keys: Seq<(String, Term)>, of: Seq<int>| #[trigger]
        are_ids(l, keys, of, l.inputs@.len()) && per.of() == keys.map_values(
            |key: (String, Term)| key.1,
        )
}

/// Whether these are the steps that stand over the rows of a query, the first below the others:
/// one row for each choice of events where `once` says so, what the query says after its
/// `condition`, and the columns of the counts taken away where there are any.
pub(super) open spec fn are_steps(
    l: Lowering,
    steps: Seq<(After, ByteSpan)>,
    once: bool,
    tail: Seq<(After, ByteSpan)>,
    counted: Seq<String>,
) -> bool {
    exists|kept: Seq<(After, ByteSpan)>, dropped: Seq<(After, ByteSpan)>|
        {
            &&& steps == #[trigger] (kept + tail + dropped)
            &&& if once {
                kept.len() == 1 && keeps_once(l, kept[0].0)
            } else {
                kept.len() == 0
            }
            &&& if counted.len() > 0 {
                dropped.len() == 1 && (dropped[0].0 matches After::Unselect(names) && names@
                    == counted)
            } else {
                dropped.len() == 0
            }
        }
}

/// Whether one choice of events may have several joined rows.
pub(super) open spec fn has_copies(l: Lowering) -> bool {
    l.inputs@.len() > 1 || exists|i: int|
        0 <= i < l.inputs@.len() && (#[trigger] l.inputs@[i]).unnests_some()
}

/// Whether some rows are others with these steps over them, the first below the others.
pub(super) open spec fn are_behind(
    j: formal::Json,
    from: formal::Json,
    steps: Seq<(After, ByteSpan)>,
) -> bool
    decreases steps.len(),
{
    if steps.len() == 0 {
        j == from
    } else {
        exists|m: formal::Json| #[trigger]
            is_over(j, steps.last().0, m) && are_behind(m, from, steps.drop_last())
    }
}

} // verus!
#[verus_verify]
impl Lowering<'_, '_> {
    /// The columns of an absent event read their zeros. A row of a data table
    /// that is not there has none: the page counts no value of it.
    #[verus_spec(r =>
        ensures
            input >= self.inputs@.len() ==> r == plan,
            input < self.inputs@.len() ==> zeros_set(r.formal(), plan.formal(), self.inputs@[input as int]),
    )]
    pub(super) fn zeros_above(&self, plan: Plan, input: usize, at: ByteSpan) -> Plan {
        if input >= self.inputs.len() {
            return plan;
        }
        let one = &self.inputs[input];
        let mut set: Vec<(String, Term)> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= one.zeros@.len(),
                are_zeroed(*one, set@, i as int),
            decreases one.zeros@.len() - i,
        ))]
        while i < one.zeros.len() {
            let (name, zero) = &one.zeros[i];
            proof_decl! { let ghost had = set@; }
            let column = under(one, name.as_str());
            proof! { assert(name@ == one.zeros@[i as int].0@ && *zero == one.zeros@[i as int].1); }
            if has_column(set.as_slice(), column.as_str()) {
                proof! {
                    assert(has_name(had, column@));
                    lemma_same_zeros(*one, had, i as int);
                }
            } else {
                let first = Term::field(column.as_str(), None);
                proof_decl! { let ghost bare = first; }
                let there = first.at(at, &[]);
                let other = zero.again().at(at, &[]);
                proof_decl! { let ghost (read, given) = (there, other); }
                let value = or_else(there, other);
                proof_decl! { let ghost made = value; }
                let value = value.at(at, &[]);
                proof_decl! { let ghost (named, set_to) = (column, value); }
                set.push((column, value));
                proof! {
                    assert forall|w: World, s: Scope, v: Value, u: Value|
                        #![trigger gives(w, means::Term::Field(named@, None), s, v), worth(w, *zero, s, u)]
                        plainly(zero.formal()) && gives(w, means::Term::Field(named@, None), s, v)
                            && worth(w, *zero, s, u) implies worth(w, set_to, s, if v is Missing { u } else { v }) by {
                        assert(worth(w, bare, s, v));
                        lemma_placed_worth(w, read, bare, s, v);
                        lemma_placed_worth(w, given, *zero, s, u);
                        lemma_placed_worth(w, set_to, made, s, if v is Missing { u } else { v });
                    }
                    assert(!has_name(had, named@));
                    assert forall|j: int| 0 <= j < i implies above(*one, (#[trigger] one.zeros@[j]).0@)
                        != named@ by {
                        assert(has_name(had, above(*one, one.zeros@[j].0@)));
                    }
                    assert(is_zeroed(*one, i as int, (named, set_to)));
                    lemma_one_zero(*one, had, set@, (named, set_to), i as int);
                }
            }
            i += 1;
        }
        if set.is_empty() {
            return plan;
        }
        proof_decl! { let ghost (from, all) = (plan.formal(), set@); }
        let node = plan.map(set);
        proof! { assert(is_node(node.formal(), "map"@, set_members(from, all))); }
        node.at(at, &[])
    }

    /// The input whose window is that of the groups: the first with a time that is there in every
    /// row, or the first that the joins gave a window.
    #[verus_spec(r =>
        ensures
            forall|i: int| 0 <= i < self.inputs@.len() && #[trigger] events_at(*self, i) ==> may_time(*self, r as int)
                && (none_optional(*self, i) ==> none_optional(*self, r as int) && r <= i),
    )]
    fn timed_first(&self) -> usize {
        let mut any: Option<usize> = None;
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= self.inputs@.len(),
                forall|k: int| 0 <= k < i && #[trigger] events_at(*self, k) ==> any is Some
                    && !none_optional(*self, k),
                any matches Some(k) ==> may_time(*self, k as int),
            decreases self.inputs@.len() - i,
        ))]
        while i < self.inputs.len() {
            if self.has_time(i) {
                proof! {
                    broadcast use vstd::std_specs::btree::group_btree_axioms, vstd::laws_cmp::group_laws_cmp;
                    assert(self.optional@.contains(i) ==> !none_optional(*self, i as int));
                }
                if !self.optional.contains(&i) {
                    return i;
                }
                if any.is_none() {
                    any = Some(i);
                }
            }
            i += 1;
        }
        any.unwrap_or(0)
    }

    /// The columns and the aggregates of what `condition` counts, in the order they were asked
    /// for. The lowering has none left.
    #[verus_spec(r =>
        ensures
            r.0@.len() == old(self).counts@.len(),
            forall|k: int| 0 <= k < r.0@.len() ==> (#[trigger] r.0@[k])@ == count_column(
                old(self).counts@[k].0@,
            ),
            r.1@ == old(self).counts@.map_values(|one: (String, Aggregate)| one.1),
            *final(self) == (Lowering { counts: final(self).counts, ..*old(self) }),
            final(self).counts@.len() == 0,
    )]
    fn taken_counts(&mut self) -> (Vec<String>, Vec<Aggregate>) {
        proof_decl! { let ghost all = self.counts@; }
        let mut counted: Vec<String> = Vec::new();
        let mut counts: Vec<Aggregate> = Vec::new();
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                counted@.len() == counts@.len(),
                counted@.len() + self.counts@.len() == all.len(),
                self.counts@ == all.skip(counted@.len() as int),
                forall|k: int| 0 <= k < counted@.len() ==> (#[trigger] counted@[k])@
                    == count_column(all[k].0@),
                forall|k: int| 0 <= k < counts@.len() ==> #[trigger] counts@[k] == all[k].1,
                *self == (Lowering { counts: self.counts, ..*old(self) }),
            decreases self.counts@.len(),
        ))]
        while !self.counts.is_empty() {
            let (name, one) = self.counts.remove(0);
            let mut column = "$count.".to_owned();
            column.push_str(name.as_str());
            counted.push(column);
            counts.push(one);
            proof! { assert(self.counts@ =~= all.skip(counted@.len() as int)); }
        }
        proof! { assert(counts@ =~= all.map_values(|one: (String, Aggregate)| one.1)); }
        (counted, counts)
    }

    /// The steps over the rows for which the condition is met: `tail` between the `keep` that
    /// leaves one row for each choice of events, where `once` says so, and the columns of
    /// `counted` taken away.
    #[verus_spec(r =>
        ensures
            are_steps(*self, r@, once, tail@, counted@),
    )]
    fn steps_behind(
        &self,
        once: bool,
        tail: Vec<(After, ByteSpan)>,
        counted: Vec<String>,
        at: ByteSpan,
    ) -> Vec<(After, ByteSpan)> {
        proof_decl! { let ghost (between, names) = (tail@, counted@); }
        let mut steps: Vec<(After, ByteSpan)> = Vec::new();
        if once {
            let ids = terms_in(self.event_ids(at));
            let per = Keys::by(ids, MissingKey::Same);
            proof! { assert(same_keys(per)); }
            steps.push((After::Keep(1, per, Order(Vec::new())), at));
            proof! { assert(keeps_once(*self, steps@[0].0)); }
        }
        proof_decl! { let ghost kept = steps@; }
        let mut tail = tail;
        steps.append(&mut tail);
        proof_decl! { let ghost mut dropped: Seq<(After, ByteSpan)> = Seq::empty(); }
        if !counted.is_empty() {
            steps.push((After::Unselect(counted), at));
            proof! { dropped = seq![steps@.last()]; }
        }
        proof! { assert(steps@ =~= kept + between + dropped); }
        steps
    }

    /// What stands over the joined rows: the `group` where the query makes one, the columns of
    /// `outcome` and the filters of `condition`. `none` is the box of the windows without events.
    #[verus_spec(r =>
        ensures
            none is None ==> are_gathered(*old(self), r.formal(), plan.formal(), match by {
                Some(by) => Some((by.keys@, window_of(by.window), by.counts@)),
                None => None,
            }, outcomes, condition.filters@),
            *final(self) == (Lowering { session: final(self).session, ..*old(self) }),
            final(self).session.keeps(old(self).session),
            final(self).session.source() == old(self).session.source(),
    )]
    fn gathered(
        &mut self,
        plan: Plan,
        by: Option<Grouping>,
        outcomes: Outcomes,
        condition: Conditions,
        none: Option<Boxed>,
        at: ByteSpan,
    ) -> Plan {
        proof_decl! {
            let ghost (made, from, tests) = (outcomes, plan.formal(), condition.filters@);
        }
        if let Some(by) = by {
            proof_decl! { let ghost all = by; }
            let mut aggs = outcomes.aggregates;
            let mut counts = by.counts;
            aggs.append(&mut counts);
            proof! { assert(aggs@ =~= made.aggregates@ + all.counts@); }
            let plan = self.summed(plan, by.keys, by.window, aggs, at);
            proof_decl! { let ghost group = plan.formal(); }
            let r = self.over_rows(
                beside_none(plan, none, at),
                outcomes.after,
                condition.filters,
            );
            proof! {
                if none is None {
                    let (keys, window, counts) = (all.keys@, window_of(all.window), all.counts@);
                    assert(is_summed(*old(self), group, from, keys, window, made.aggregates@ + counts));
                    assert(stands_over(r.formal(), group, made.after@, tests));
                    assert(are_gathered(*old(self), r.formal(), from, Some((keys, window, counts)),
                        made, tests));
                }
            }
            r
        } else {
            let r = self.over_rows(
                beside_none(plan, none, at),
                outcomes.rows,
                condition.filters,
            );
            proof! {
                if none is None {
                    assert(are_gathered(*old(self), r.formal(), from, None, made, tests));
                }
            }
            r
        }
    }

    /// The `group` of a query: by the things of `match` and the bounds of its window, which
    /// `window` has with the input that they are read from. Without either a rule has a row for
    /// each choice of events, and a search one of them all.
    #[verus_spec(r =>
        ensures
            is_summed(*self, r.formal(), plan.formal(), keys@, window_of(window), aggs@),
    )]
    fn summed(
        &self,
        plan: Plan,
        keys: Vec<(String, Term)>,
        window: Option<(usize, &Window)>,
        aggs: Vec<Aggregate>,
        at: ByteSpan,
    ) -> Plan {
        let mut keys = keys;
        if let Some((first, window)) = window {
            self.bound_keys(first, window, &mut keys);
        }
        if !keys.is_empty() {
            grouped_by(plan, keys, MissingKey::Same, aggs, at)
        } else if self.search {
            let on_empty = Choice::open(
                &self.profile.unknown("empty_search"),
                OnEmpty::Row,
                OnEmpty::None,
            );
            let r = grouped_whole(plan, aggs, on_empty, at);
            proof! { assert(keys@ =~= Seq::empty()); }
            r
        } else {
            grouped_by(plan, self.event_ids(at), MissingKey::Same, aggs, at)
        }
    }

    /// The start and end of a window, as keys, where the rows have it from this input or from the
    /// pivot. The pivot is no key itself: "one row is returned for each unique set of match
    /// variables (and for each time window)", also where two pivots are at one time.
    #[verus_spec(
        ensures
            adds_bounds(*self, first as int, window.kind, window.seconds as int, old(keys)@, final(keys)@),
    )]
    fn bound_keys(&self, first: usize, window: &Window, keys: &mut Vec<(String, Term)>) {
        proof_decl! { let ghost had = keys@; }
        let at = self.session.place(window.at);
        let width = duration(window.seconds);
        let (start, end) = match window.kind {
            WindowKind::Tumbling => {
                let start = self.key_of(first, "$ws", at);
                let end = far_end(&start, true, width, at);
                (start, end)
            }
            WindowKind::Hop => {
                let start = self.key_of(first, "$ws", at);
                let end = self.key_of(first, "$we", at);
                (start, end)
            }
            WindowKind::After(pivot) => {
                let time = self.key_of(pivot, "$time", at);
                let end = far_end(&time, true, width, at);
                (time, end)
            }
            WindowKind::Before(pivot) => {
                let time = self.key_of(pivot, "$time", at);
                let start = far_end(&time, false, width, at);
                (start, time)
            }
        };
        keys.push(("window_start".to_owned(), start));
        keys.push(("window_end".to_owned(), end));
        proof! { assert(keys@.take(had.len() as int) =~= had); }
    }

    /// A column of an input as a key.
    #[verus_spec(r =>
        ensures
            reads(r, read_term(*self, input as int, name@, Ctx::Above)),
    )]
    fn key_of(&self, input: usize, name: &str, at: ByteSpan) -> Term {
        let made = self.named(input, name, Ctx::Above);
        proof_decl! { let ghost first = made; }
        let r = made.at(at, &[]);
        proof! { lemma_placed(r, first, read_term(*self, input as int, name@, Ctx::Above)); }
        r
    }

    /// The columns of `outcome` in their order, and the filters of `condition` in theirs over
    /// them, where the query has them; each filter is a stage of it.
    #[verus_spec(r =>
        ensures
            stands_over(r.formal(), plan.formal(), columns@, filters@),
            *final(self) == (Lowering { session: final(self).session, ..*old(self) }),
            final(self).session.keeps(old(self).session),
            final(self).session.source() == old(self).session.source(),
    )]
    fn over_rows(
        &mut self,
        plan: Plan,
        columns: Vec<(String, Term, ByteSpan)>,
        filters: Vec<(Predicate, ByteSpan)>,
    ) -> Plan {
        proof_decl! {
            let ghost from = plan.formal();
            let ghost (set, tests) = (columns@, filters@);
        }
        let columns = self.placed(columns);
        let plan = mapped(plan, columns);
        proof_decl! { let ghost under = plan.formal(); }
        let filters = self.above(filters);
        proof_decl! { let ghost now = filters@; }
        let r = filtered(plan, filters);
        proof! {
            assert(sets_turned(under, from, sets_of(set)));
            assert forall|p: means::Plan| #[trigger] says_plan(r.formal(), p) implies is_sifted(
                under, tests, p) by {
                lemma_sifted_alike(under, now, tests, p);
            }
        }
        r
    }

    /// Columns with their places.
    #[verus_spec(r =>
        ensures
            sets_of(r@) == sets_of(columns@),
    )]
    fn placed(&self, columns: Vec<(String, Term, ByteSpan)>) -> Vec<(String, Term, ByteSpan)> {
        proof_decl! { let ghost all = columns@; }
        let mut columns = columns;
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= columns@.len(),
                columns@.len() == all.len(),
                forall|k: int| 0 <= k < all.len() ==> (#[trigger] columns@[k]).0 == all[k].0
                    && columns@[k].1 == all[k].1,
            decreases columns@.len() - i,
        ))]
        while i < columns.len() {
            let at = self.session.place(columns[i].2);
            columns[i].2 = at;
            i += 1;
        }
        proof! { assert(sets_of(columns@) =~= sets_of(all)); }
        columns
    }

    /// The filters of `condition` where the query has them, each a stage of it.
    #[verus_spec(r =>
        ensures
            tests_of(r@) == tests_of(filters@),
            *final(self) == (Lowering { session: final(self).session, ..*old(self) }),
            final(self).session.keeps(old(self).session),
            final(self).session.source() == old(self).session.source(),
    )]
    fn above(&mut self, filters: Vec<(Predicate, ByteSpan)>) -> Vec<(Predicate, ByteSpan)> {
        proof_decl! { let ghost all = filters@; }
        let mut written: Vec<ByteSpan> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= filters@.len(),
            decreases filters@.len() - i,
        ))]
        while i < filters.len() {
            written.push(filters[i].1);
            i += 1;
        }
        let stages = stages(written);
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= stages@.len(),
                *self == (Lowering { session: self.session, ..*old(self) }),
                self.session.keeps(old(self).session),
                self.session.source() == old(self).session.source(),
            decreases stages@.len() - i,
        ))]
        while i < stages.len() {
            self.session.stage(stages[i]);
            i += 1;
        }
        let mut filters = filters;
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= filters@.len(),
                filters@.len() == all.len(),
                forall|k: int| 0 <= k < all.len() ==> (#[trigger] filters@[k]).0 == all[k].0,
            decreases filters@.len() - i,
        ))]
        while i < filters.len() {
            let at = self.session.place(filters[i].1);
            filters[i].1 = at;
            i += 1;
        }
        proof! { assert(tests_of(filters@) =~= tests_of(all)); }
        filters
    }
}

/// The terms of some keys.
#[verus_spec(r =>
    ensures
        r@ == keys@.map_values(|key: (String, Term)| key.1),
)]
fn terms_in(keys: Vec<(String, Term)>) -> Vec<Term> {
    proof_decl! { let ghost all = keys@; }
    let mut keys = keys;
    let mut out: Vec<Term> = Vec::new();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            out@.len() + keys@.len() == all.len(),
            keys@ == all.skip(out@.len() as int),
            forall|k: int| 0 <= k < out@.len() ==> #[trigger] out@[k] == all[k].1,
        decreases keys@.len(),
    ))]
    while !keys.is_empty() {
        let (_, term) = keys.remove(0);
        out.push(term);
        proof! { assert(keys@ =~= all.skip(out@.len() as int)); }
    }
    proof! { assert(out@ =~= all.map_values(|key: (String, Term)| key.1)); }
    out
}

/// The rows of a plan after some steps, each over the one before it.
#[verus_spec(r =>
    ensures
        are_behind(r.formal(), plan.formal(), steps@),
)]
fn behind(plan: Plan, steps: Vec<(After, ByteSpan)>) -> Plan {
    proof_decl! {
        let ghost (from, all) = (plan.formal(), steps@);
        let ghost mut done: int = 0;
    }
    let mut plan = plan;
    let mut steps = steps;
    proof! { assert(all.take(0) =~= Seq::empty()); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= done <= all.len(),
            done + steps@.len() == all.len(),
            steps@ == all.skip(done),
            are_behind(plan.formal(), from, all.take(done)),
        decreases steps@.len(),
    ))]
    while !steps.is_empty() {
        proof_decl! { let ghost below = plan.formal(); }
        let (step, at) = steps.remove(0);
        plan = step.over(plan, at);
        proof! {
            let now = all.take(done + 1);
            assert(now.drop_last() =~= all.take(done));
            assert(now.last() == all[done]);
            assert(is_over(plan.formal(), now.last().0, below));
            done = done + 1;
            assert(steps@ =~= all.skip(done));
        }
    }
    proof! { assert(all.take(done) =~= all); }
    plan
}

/// A row for each combination of keys. A row without one of them is of no group, or it is like
/// any other.
#[verus_spec(r =>
    requires
        missing is Same || missing is Drop,
    ensures
        groups_by(r.formal(), plan.formal(), keys@, aggs@),
)]
fn grouped_by(
    plan: Plan,
    keys: Vec<(String, Term)>,
    missing: MissingKey,
    aggs: Vec<Aggregate>,
    at: ByteSpan,
) -> Plan {
    proof_decl! {
        let ghost (from, by, of) = (plan.formal(), keys@, aggs@);
        let ghost mut options: Seq<(Text, formal::Json)> = Seq::empty();
        let ghost mut last: Seq<(Text, formal::Json)> = Seq::empty();
    }
    let keys = Keys::by(keys, missing);
    proof! {
        options = keys.options();
        if keys is None {
            last = seq![("on_empty"@, OnEmpty::None.chosen())];
        }
    }
    let bare = plan.group(keys, aggs, OnEmpty::None);
    proof_decl! { let ghost node = bare.formal(); }
    let r = bare.at(at, &[]);
    proof! { lemma_groups_by(r.formal(), node, from, by, of, missing, options, last); }
    r
}

/// One row of all there are; whether of none too, the engine says.
#[verus_spec(r =>
    ensures
        groups_by(r.formal(), plan.formal(), Seq::empty(), aggs@),
)]
fn grouped_whole(
    plan: Plan,
    aggs: Vec<Aggregate>,
    on_empty: Choice<OnEmpty>,
    at: ByteSpan,
) -> Plan {
    proof_decl! {
        let ghost (from, of) = (plan.formal(), aggs@);
        let ghost last = seq![("on_empty"@, on_empty.formal())];
    }
    let bare = plan.group(Keys::None, aggs, on_empty);
    proof_decl! { let ghost node = bare.formal(); }
    let r = bare.at(at, &[]);
    proof! { lemma_groups_by(r.formal(), node, from, Seq::empty(), of, MissingKey::Same, Seq::empty(), last); }
    r
}

/// The rows of a plan, and of the windows without events those that a box stands for.
#[verus_spec(r =>
    ensures
        none is None ==> r == plan,
)]
fn beside_none(plan: Plan, none: Option<Boxed>, at: ByteSpan) -> Plan {
    match none {
        Some(none) => Plan::boxed(none, vec![plan], BoxRows::Any).at(at, &[]),
        None => plan,
    }
}

/// The span a part's `at` says.
#[verus_spec(r =>
    ensures
        r matches Some(span) ==> json(*of) == formal::Json::List(
            seq![formal::Json::Int(span.start as int), formal::Json::Int(span.end as int)],
        ),
)]
pub(super) fn places(of: &crate::form::Json) -> Option<ByteSpan> {
    let opentide_mir::Kind::List(items) = &of.kind else {
        return None;
    };
    if items.len() != 2 {
        return None;
    }
    let (opentide_mir::Kind::Int(a), opentide_mir::Kind::Int(b)) = (&items[0].kind, &items[1].kind)
    else {
        return None;
    };
    let (Ok(start), Ok(end)) = (usize::try_from(*a), usize::try_from(*b)) else {
        return None;
    };
    proof! {
        assert(json(*of)->List_0 =~= seq![json(items@[0]), json(items@[1])]);
    }
    Some(ByteSpan { start, end })
}

/// Whether a name is that of a column a window adds.
#[verus_spec(r =>
    ensures
        r == (name@ == "window_start"@ || name@ == "window_end"@),
)]
fn is_bound(name: &str) -> bool {
    name == "window_start" || name == "window_end"
}

/// The names of the options, in their order.
#[verus_spec(r =>
    ensures
        r@.map_values(|n: String| n@) == option_names(options@),
)]
fn options_named(options: &[Setting]) -> Vec<String> {
    let mut names: Vec<String> = Vec::new();
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= options@.len(),
            names@.len() == n,
            forall|k: int| 0 <= k < n ==> (#[trigger] names@[k])@ == options@[k].name@,
        decreases options@.len() - n,
    ))]
    while n < options.len() {
        names.push(options[n].name.clone());
        n += 1;
    }
    proof! { assert(names@.map_values(|n: String| n@) =~= option_names(options@)); }
    names
}

/// Whether a name stands twice.
#[verus_spec(r =>
    ensures
        r == named_twice(names@),
)]
pub(super) fn twice(names: &[String]) -> bool {
    let mut j = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            j <= names@.len(),
            forall|a: int, b: int| 0 <= a < b < j ==> (#[trigger] names@[a])@ != (#[trigger] names@[b])@,
        decreases names@.len() - j,
    ))]
    while j < names.len() {
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= j < names@.len(),
                forall|a: int| 0 <= a < i ==> (#[trigger] names@[a])@ != names@[j as int]@,
            decreases j - i,
        ))]
        while i < j {
            if names[i].as_str() == names[j].as_str() {
                proof! {
                    let all = names@.map_values(|n: String| n@);
                    assert(all[i as int] == all[j as int]);
                }
                return true;
            }
            i += 1;
        }
        j += 1;
    }
    proof! {
        let all = names@.map_values(|n: String| n@);
        assert forall|a: int, b: int| 0 <= a < b < all.len() implies #[trigger] all[a]
            != #[trigger] all[b] by {
            assert(names@[a]@ != names@[b]@);
        }
    }
    false
}

/// The variable an outcome statement assigns.
#[verus_spec(r =>
    ensures
        match r {
            Some(name) => super::lines::assigned(*statement) matches Some((x, _)) && name@ == x,
            None => super::lines::assigned(*statement) is None,
        },
)]
fn assigned(statement: &Line) -> Option<String> {
    let (left, sign, _) = assignment(statement)?;
    if !matches!(sign, Sign::Eq) {
        return None;
    }
    bare_variable(left)
}
