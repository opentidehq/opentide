//! What a node holds besides plans, predicates and terms reads the same in the
//! canonical form: orders, frames, aggregates and steps.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::alike::*;
#[cfg(verus_keep_ghost)]
use crate::canonical::*;
#[cfg(verus_keep_ghost)]
use crate::defaults as word;
#[cfg(verus_keep_ghost)]
use crate::form::*;
use crate::json::Json;
#[cfg(verus_keep_ghost)]
use crate::kept::*;
#[cfg(verus_keep_ghost)]
use crate::module::{Choice, Plan, Predicate, Term};
#[cfg(verus_keep_ghost)]
use crate::same::{lemma_parts, same};
#[cfg(verus_keep_ghost)]
use crate::same_term::{lemma_constant_kept, lemma_only_any};
use crate::value::Text;
use crate::words::*;

/// The names of keys, letter by letter.
#[cfg(verus_keep_ghost)]
macro_rules! letters {
    ($($name:literal)*) => {
        verus_proof_expr! {{ $( reveal_strlit($name); )* }}
    };
}

verus! {

/// Readers that agree so deep do in what a value that nests so deep holds.
pub proof fn lemma_agree_less(r: Readers, q: Readers, deep: nat, j: Json)
    requires
        agree(r, q, deep),
        fits_in(j, deep),
    ensures
        agree(r, q, below(j)),
{
    reveal_with_fuel(depth, 1);
    let less = below(j);
    assert(less <= deep);
    assert forall|v: Json| fits_in(v, less) implies #[trigger] fits_in(v, deep) by {}
}

/// Each of the two is `null` or alike.
proof fn lemma_two_ends<T>(j: Json, read: spec_fn(Json) -> Option<T>, deep: nat)
    requires
        fits_in(j, deep),
        carries(read, read, deep),
        ends(j, read) is Some,
    ensures
        ends(canonical(j), read) == ends(j, read),
{
    let end = |v: Json| or_null(v, read);
    assert(carries(end, end, deep)) by {
        assert forall|v: Json| fits_in(v, deep) && (#[trigger] end(v)) is Some implies end(
            canonical(v),
        ) == end(v) by {
            lemma_or_null(v, read, read, deep);
        }
    }
    lemma_two(j, end, end, end, end, deep);
}

/// `times` of 1 is once.
proof fn lemma_once()
    ensures
        count(Json::Int(1)) == Some(Choice::Set(1nat)),
{
    reveal(count);
}

/// A canonical form has no more members than its object.
proof fn lemma_no_more(j: Json)
    ensures
        j matches Json::Object(of) ==> canonical(j) matches Json::Object(all) && all.len()
            <= of.len(),
{
    if j is Object {
        let all = canonical_members(j);
        lemma_said_len(j, all);
        crate::ordered::lemma_by_name(said(j, all));
    }
}

/// Leaving some out leaves no more.
proof fn lemma_said_len(j: Json, of: Seq<(Text, Json)>)
    ensures
        said(j, of).len() <= of.len(),
    decreases of.len(),
{
    if of.len() > 0 {
        lemma_said_len(j, of.drop_last());
    }
}

/// Orders of rows.
pub proof fn lemma_orders(r: Readers, q: Readers, deep: nat)
    requires
        agree(r, q, deep),
    ensures
        forall|v: Json|
            #![trigger order(q, canonical(v))]
            fits_in(v, deep) && order(r, v) is Some ==> order(q, canonical(v)) == order(r, v),
{
    let key = |k: Json| order_key(r, k);
    let key_again = |k: Json| order_key(q, k);
    assert(carries(key, key_again, deep)) by {
        assert forall|v: Json| fits_in(v, deep) && (#[trigger] key(v)) is Some implies key_again(
            canonical(v),
        ) == key(v) by {
            lemma_agree_less(r, q, deep, v);
            lemma_order_key(r, q, v);
        }
    }
    let keys = |of: Json| order_keys(r, of);
    let keys_again = |of: Json| order_keys(q, of);
    assert(carries(keys, keys_again, deep)) by {
        assert forall|v: Json| fits_in(v, deep) && (#[trigger] keys(v)) is Some implies keys_again(
            canonical(v),
        ) == keys(v) by {
            lemma_all(v, key, key_again, deep);
        }
    }
    assert forall|v: Json|
        #![trigger order(q, canonical(v))]
        fits_in(v, deep) && order(r, v) is Some implies order(q, canonical(v)) == order(r, v) by {
        lemma_choice(v, keys, keys_again, deep);
    }
}

/// What a vendor says of an estimate, wherever it stands.
proof fn lemma_estimates()
    ensures
        forall|v: Json|
            is_plain(v) && estimate(v) is Some ==> #[trigger] estimate(canonical(v)) == estimate(v),
{
    assert forall|v: Json| is_plain(v) && estimate(v) is Some implies #[trigger] estimate(
        canonical(v),
    ) == estimate(v) by {
        let none = Readers {
            plan: |j: Json| None,
            predicate: |j: Json| None,
            term: |j: Json| None,
        };
        lemma_estimate(none, none, v);
    }
}

/// What an aggregate gives of nothing.
#[verifier::spinoff_prover]
proof fn lemma_on_nothing(j: Json)
    requires
        is_plain(j),
        !has_key(j, "test"@),
        agg(j) is Some,
    ensures
        on_nothing(canonical(j), agg(j)->0) == on_nothing(j, agg(j)->0),
{
    letters!["const" "at" "via" "written" "reason" "clock" "window" "list_key" "maps" "partial"
        "ties" "past" "per" "clash" "in_order" "reuse" "missing" "no_match" "on_fail" "fraction"
        "empty_list" "skip_missing" "one" "empty" "reads" "same_answer" "rows" "times" "trigger"
        "edges" "match" "elements" "negated" "case" "flags" "wildcards" "list" "set" "count" "distinct" "sum" "avg" "min" "max" "stdev" "variance" "percentile" "first" "last" "any" "row_number" "rank" "lag" "lead"];
    reveal(agg);
    lemma_constant_kept(j, "empty"@);
    if get(j, "empty"@) is Some {
        let v = get(j, "empty"@)->0;
        crate::records::lemma_same_value(v);
    }
}

/// The options that stand on the aggregate they are for still do: the canonical
/// form writes no key more.
#[verifier::spinoff_prover]
proof fn lemma_options_fit(j: Json)
    requires
        is_plain(j),
        !has_key(j, "test"@),
        agg(j) is Some,
        maybe(j, "estimate"@, |v: Json| estimate(v)) is Some,
        options_fit(j, agg(j)->0),
    ensures
        options_fit(canonical(j), agg(j)->0),
{
    letters!["const" "at" "via" "written" "reason" "agg" "clock" "window" "list_key" "maps" "partial"
        "ties" "past" "per" "clash" "in_order" "reuse" "missing" "no_match" "on_fail" "fraction"
        "empty_list" "skip_missing" "one" "empty" "reads" "same_answer" "rows" "times" "trigger"
        "edges" "match" "elements" "negated" "case" "flags" "wildcards" "list" "test"];
    reveal(free_3);
    reveal(free_6);
    lemma_skip_missing(j);
    assert(has_key(j, "agg"@)) by {
        reveal(agg);
    }
    lemma_constant_kept(j, "empty"@);
    if get(j, "empty"@) is Some {
        lemma_kind(get(j, "empty"@)->0);
    }
    lemma_free(j, "estimate"@);
    if get(j, "estimate"@) is Some {
        let v = get(j, "estimate"@)->0;
        lemma_free(v, "rank_within"@);
    }
}

} // verus!

same! {
    /// A key of an order.
    lemma_order_key(r, q, j) of [order_key(r, j)] => [order_key(q, canonical(j))],
    when [true],
    keys ["by" "dir"],
    words [Dir Place],
    {
        reveal(order_key);
        letters!["by" "call" "dir" "missing"];
        lemma_only_any(j);
        lemma_lacks(j, seq!["by"@, "dir"@, "missing"@], "call"@);
        lemma_missing(j);
    }
}

same! {
    /// Which events a node reads.
    lemma_reach(r, q, j) of [reach(r, j)] => [reach(q, canonical(j))],
    when [true],
    keys ["from" "to"],
    words [],
    {
        reveal(reach);
        lemma_only_any(j);
        lemma_kind(j);
    }
}

same! {
    /// What starts a frame again.
    lemma_resets(r, q, j) of [resets(r, j)] => [resets(q, canonical(j))],
    when [true],
    keys ["before" "after"],
    words [],
    {
        reveal(resets);
        lemma_only_any(j);
    }
}

same! {
    /// A frame.
    #[verifier::rlimit(40)]
    lemma_frame(r, q, j) of [frame(r, j)] => [frame(q, canonical(j))],
    when [true],
    keys ["span" "of"],
    words [Edges],
    {
        reveal(frame);
        letters!["box" "edges" "lookback" "of" "rows" "span" "stream"];
        lemma_only_any(j);
        lemma_kind(j);
        lemma_simple();
        let whole = |n: Json| whole_number(n);
        let far = |n: Json| number_or_duration(n);
        lemma_rows(j);
        if get(j, "rows"@) is Some && ends(get(j, "rows"@)->0, whole) is Some {
            lemma_two_ends(get(j, "rows"@)->0, whole, below(j));
        }
        if get(j, "span"@) is Some && ends(get(j, "span"@)->0, far) is Some {
            lemma_two_ends(get(j, "span"@)->0, far, below(j));
        }
        lemma_edges(j);
        if j != Json::Str("all"@) {
            if exactly(j, seq!["rows"@]) {
                lemma_lacks(j, seq!["rows"@], "box"@);
            } else {
                lemma_lacks(j, seq!["span"@, "of"@, "edges"@, "rows"@], "box"@);
                lemma_lacks(j, seq!["span"@, "of"@, "edges"@, "rows"@], "stream"@);
                lemma_lacks(j, seq!["span"@, "of"@, "edges"@, "rows"@], "lookback"@);
                if exactly(canonical(j), seq!["rows"@]) {
                    lemma_lacks(canonical(j), seq!["rows"@], "span"@);
                }
            }
        }
    }
}

same! {
    /// A step of a `scan`.
    lemma_scan_step(r, q, j) of [scan_step(r, j)] => [scan_step(q, canonical(j))],
    when [true],
    keys ["when" "set"],
    words [],
    {
        reveal(scan_step);
        lemma_only_any(j);
    }
}

same! {
    /// What ends a sequence.
    lemma_until(r, q, j) of [until(r, j)] => [until(q, canonical(j))],
    when [true],
    keys ["input" "by"],
    words [Edges],
    {
        reveal(until);
        letters!["by" "edges" "input" "lookback" "stream"];
        lemma_only_any(j);
        lemma_lacks(j, seq!["input"@, "by"@, "edges"@], "stream"@);
        lemma_lacks(j, seq!["input"@, "by"@, "edges"@], "lookback"@);
        lemma_edges(j);
    }
}

same! {
    /// A step of a sequence.
    #[verifier::rlimit(40)]
    lemma_step(r, q, j) of [step(r, j)] => [step(q, canonical(j))],
    when [true],
    keys ["by" "edge" "forbid" "input" "name" "where" "within"],
    words [Edge StepTies],
    {
        reveal(step);
        letters!["by" "edge" "forbid" "input" "name" "node" "ties" "times" "where" "within"];
        lemma_only_any(j);
        lemma_lacks(j, seq!["name"@, "input"@, "by"@, "where"@, "times"@, "within"@, "edge"@, "forbid"@, "ties"@], "node"@);
        lemma_ties(j);
        lemma_times(j);
        lemma_once();
        if get(j, "forbid"@) is Some {
            lemma_kind(get(j, "forbid"@)->0);
        }
    }
}

same! {
    /// What a vendor says of an estimate.
    lemma_estimate(r, q, j) of [estimate(j)] => [estimate(canonical(j))],
    when [true],
    keys ["exact_up_to" "close_up_to" "rank_within" "typical" "side"],
    words [],
    {
        reveal(estimate);
        lemma_only_any(j);
        lemma_no_more(j);
        if get(j, "side"@) is Some {
            lemma_kind(get(j, "side"@)->0);
        }
    }
}

same! {
    /// Which aggregate.
    #[verifier::rlimit(40)]
    lemma_agg(r, q, j) of [agg(j)] => [agg(canonical(j))],
    when [true],
    keys ["agg" "method" "offset" "over" "p"],
    words [Method OfOne Over],
    {
        reveal(agg);
        lemma_one(j);
        word::lemma_of_one();
        lemma_kind(get(j, "agg"@)->0);
    }
}

same! {
    /// An aggregate.
    #[verifier::rlimit(80)]
    lemma_aggregate(r, q, j) of [aggregate(r, j)] => [aggregate(q, canonical(j))],
    when [true],
    keys ["agg" "estimate" "max" "method" "name" "of" "offset" "order" "over" "p" "where"],
    words [Method OfOne Over bool],
    {
        reveal(aggregate);
        letters!["agg" "elements" "empty" "estimate" "max" "method" "name" "of" "offset" "one" "order" "over" "p" "skip_missing" "test" "where"];
        lemma_only_any(j);
        lemma_lacks(j, seq!["name"@, "agg"@, "of"@, "where"@, "elements"@, "skip_missing"@, "empty"@, "over"@, "one"@, "p"@, "method"@, "order"@, "max"@, "offset"@, "estimate"@], "test"@);
        lemma_agg(r, q, j);
        lemma_on_nothing(j);
        lemma_options_fit(j);
        lemma_one(j);
        lemma_skip_missing(j);
        lemma_elements(j);
        word::lemma_bool(true);
        lemma_orders(r, q, below(j));
        lemma_estimates();
        if get(j, "elements"@) is Some {
            lemma_kind(get(j, "elements"@)->0);
        }
    }
}
