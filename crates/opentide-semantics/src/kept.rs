//! What is under a key of a canonical form, for every key that a module may
//! have: what the canonical form makes of it, unless that is the key's
//! default.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::canonical::*;
#[cfg(verus_keep_ghost)]
use crate::form::{deepest, depth, exactly, is_plain, only, width};
use crate::json::Json;
#[cfg(verus_keep_ghost)]
use crate::still::{lemma_kept, lemma_not_kept, lemma_plain_parts};
use crate::value::Text;

#[cfg(verus_keep_ghost)]
/// The names of keys, letter by letter.
macro_rules! letters {
    ($($name:literal)*) => {
        verus_proof_expr! {{ $( reveal_strlit($name); )* }}
    };
}

#[cfg(verus_keep_ghost)]
/// The names that a key with a default may have, those that hold names or a
/// constant, and those that say nothing.
macro_rules! special_letters {
    () => {
        letters![
            "clock" "window" "list_key" "maps" "partial" "ties" "past" "per" "clash" "in_order"
            "reuse" "missing" "no_match" "on_fail" "fraction" "empty_list" "skip_missing" "one"
            "empty" "reads" "same_answer" "rows" "times" "trigger" "edges" "match" "elements"
            "negated" "case" "flags" "wildcards" "at" "via" "written" "reason" "plans"
            "tokenizers" "names" "const" "example"
        ]
    };
}

verus! {

/// Keys that have no default, whatever object they stand in (1 of 9).
#[verifier::opaque]
pub open spec fn free_1(name: Text) -> bool {
    ||| name == "active"@
    ||| name == "after"@
    ||| name == "agg"@
    ||| name == "aggs"@
    ||| name == "alert"@
    ||| name == "algorithm"@
    ||| name == "all"@
    ||| name == "any"@
    ||| name == "args"@
    ||| name == "as"@
    ||| name == "at_most"@
    ||| name == "axis"@
    ||| name == "base"@
    ||| name == "before"@
    ||| name == "bool"@
    ||| name == "both_missing"@
    ||| name == "bounds"@
    ||| name == "box"@
    ||| name == "by"@
    ||| name == "call"@
}

/// They stay.
#[verifier::spinoff_prover]
proof fn lemma_free_1(j: Json, name: Text)
    requires
        free_1(name),
    ensures
        default_of(j, name) is None,
        !says_nothing(name),
        !holds_names(name),
        !holds_a_constant(j, name),
{
    reveal(free_1);
    special_letters!();
    letters![
        "active" "after" "agg" "aggs" "alert" "algorithm" "all" "any" "args" "as" "at_most"
        "axis" "base" "before" "bool" "both_missing" "bounds" "box" "by" "call"
    ];
}

/// Keys that have no default, whatever object they stand in (2 of 9).
#[verifier::opaque]
pub open spec fn free_2(name: Text) -> bool {
    ||| name == "cap"@
    ||| name == "chars"@
    ||| name == "charset"@
    ||| name == "choose"@
    ||| name == "close_up_to"@
    ||| name == "column"@
    ||| name == "columns"@
    ||| name == "consumes"@
    ||| name == "context"@
    ||| name == "count"@
    ||| name == "days"@
    ||| name == "decimals"@
    ||| name == "dedup"@
    ||| name == "delay"@
    ||| name == "dialect"@
    ||| name == "digits"@
    ||| name == "dir"@
    ||| name == "do"@
    ||| name == "drop"@
    ||| name == "edge"@
}

/// They stay.
#[verifier::spinoff_prover]
proof fn lemma_free_2(j: Json, name: Text)
    requires
        free_2(name),
    ensures
        default_of(j, name) is None,
        !says_nothing(name),
        !holds_names(name),
        !holds_a_constant(j, name),
{
    reveal(free_2);
    special_letters!();
    letters![
        "cap" "chars" "charset" "choose" "close_up_to" "column" "columns" "consumes" "context"
        "count" "days" "decimals" "dedup" "delay" "dialect" "digits" "dir" "do" "drop" "edge"
    ];
}

/// Keys that have no default, whatever object they stand in (3 of 9).
#[verifier::opaque]
pub open spec fn free_3(name: Text) -> bool {
    ||| name == "element"@
    ||| name == "else"@
    ||| name == "emit"@
    ||| name == "end"@
    ||| name == "ends"@
    ||| name == "estimate"@
    ||| name == "every"@
    ||| name == "exact_up_to"@
    ||| name == "field"@
    ||| name == "first"@
    ||| name == "for"@
    ||| name == "forbid"@
    ||| name == "format"@
    ||| name == "frame"@
    ||| name == "from"@
    ||| name == "group"@
    ||| name == "group_by"@
    ||| name == "guardrails"@
    ||| name == "half"@
    ||| name == "held"@
    ||| name == "holds"@
}

/// They stay.
#[verifier::spinoff_prover]
proof fn lemma_free_3(j: Json, name: Text)
    requires
        free_3(name),
    ensures
        default_of(j, name) is None,
        !says_nothing(name),
        !holds_names(name),
        !holds_a_constant(j, name),
{
    reveal(free_3);
    special_letters!();
    letters![
        "element" "else" "emit" "end" "ends" "estimate" "every" "exact_up_to" "field" "first"
        "for" "forbid" "format" "frame" "from" "group" "group_by" "guardrails" "half" "held" "holds"
    ];
}

/// Keys that have no default, whatever object they stand in (4 of 9).
#[verifier::opaque]
pub open spec fn free_4(name: Text) -> bool {
    ||| name == "id"@
    ||| name == "index"@
    ||| name == "input"@
    ||| name == "inputs"@
    ||| name == "keep"@
    ||| name == "keys"@
    ||| name == "kind"@
    ||| name == "language"@
    ||| name == "left"@
    ||| name == "link"@
    ||| name == "lists"@
    ||| name == "lit"@
    ||| name == "lookback"@
    ||| name == "max"@
    ||| name == "max_gap"@
    ||| name == "max_groups"@
    ||| name == "max_rows"@
    ||| name == "max_span"@
    ||| name == "method"@
    ||| name == "min"@
}

/// They stay.
#[verifier::spinoff_prover]
proof fn lemma_free_4(j: Json, name: Text)
    requires
        free_4(name),
    ensures
        default_of(j, name) is None,
        !says_nothing(name),
        !holds_names(name),
        !holds_a_constant(j, name),
{
    reveal(free_4);
    special_letters!();
    letters![
        "id" "index" "input" "inputs" "keep" "keys" "kind" "language" "left" "link" "lists"
        "lit" "lookback" "max" "max_gap" "max_groups" "max_rows" "max_span" "method" "min"
    ];
}

/// Keys that have no default, whatever object they stand in (5 of 9).
#[verifier::opaque]
pub open spec fn free_5(name: Text) -> bool {
    ||| name == "mir"@
    ||| name == "missing_key"@
    ||| name == "n"@
    ||| name == "name"@
    ||| name == "negative"@
    ||| name == "node"@
    ||| name == "not"@
    ||| name == "of"@
    ||| name == "offset"@
    ||| name == "on"@
    ||| name == "on_empty"@
    ||| name == "on_failure"@
    ||| name == "once"@
    ||| name == "op"@
    ||| name == "open"@
    ||| name == "open_for"@
    ||| name == "order"@
    ||| name == "origin"@
    ||| name == "over"@
    ||| name == "p"@
}

/// They stay.
#[verifier::spinoff_prover]
proof fn lemma_free_5(j: Json, name: Text)
    requires
        free_5(name),
    ensures
        default_of(j, name) is None,
        !says_nothing(name),
        !holds_names(name),
        !holds_a_constant(j, name),
{
    reveal(free_5);
    special_letters!();
    letters![
        "mir" "missing_key" "n" "name" "negative" "node" "not" "of" "offset" "on" "on_empty"
        "on_failure" "once" "op" "open" "open_for" "order" "origin" "over" "p"
    ];
}

/// Keys that have no default, whatever object they stand in (6 of 9).
#[verifier::opaque]
pub open spec fn free_6(name: Text) -> bool {
    ||| name == "param"@
    ||| name == "params"@
    ||| name == "part"@
    ||| name == "partition"@
    ||| name == "pattern"@
    ||| name == "payload"@
    ||| name == "pick"@
    ||| name == "plan"@
    ||| name == "plus"@
    ||| name == "present"@
    ||| name == "profile"@
    ||| name == "rank_within"@
    ||| name == "reruns"@
    ||| name == "reset"@
    ||| name == "result"@
    ||| name == "right"@
    ||| name == "row"@
    ||| name == "rule"@
    ||| name == "run"@
    ||| name == "scalar"@
}

/// They stay.
#[verifier::spinoff_prover]
proof fn lemma_free_6(j: Json, name: Text)
    requires
        free_6(name),
    ensures
        default_of(j, name) is None,
        !says_nothing(name),
        !holds_names(name),
        !holds_a_constant(j, name),
{
    reveal(free_6);
    special_letters!();
    letters![
        "param" "params" "part" "partition" "pattern" "payload" "pick" "plan" "plus" "present"
        "profile" "rank_within" "reruns" "reset" "result" "right" "row" "rule" "run" "scalar"
    ];
}

/// Keys that have no default, whatever object they stand in (7 of 9).
#[verifier::opaque]
pub open spec fn free_7(name: Text) -> bool {
    ||| name == "schedule"@
    ||| name == "separator"@
    ||| name == "set"@
    ||| name == "sets"@
    ||| name == "settle"@
    ||| name == "settled"@
    ||| name == "side"@
    ||| name == "size"@
    ||| name == "snap"@
    ||| name == "some"@
    ||| name == "span"@
    ||| name == "start"@
    ||| name == "starts"@
    ||| name == "state"@
    ||| name == "step"@
    ||| name == "steps"@
    ||| name == "stream"@
    ||| name == "suppression"@
    ||| name == "tag"@
    ||| name == "target"@
}

/// They stay.
#[verifier::spinoff_prover]
proof fn lemma_free_7(j: Json, name: Text)
    requires
        free_7(name),
    ensures
        default_of(j, name) is None,
        !says_nothing(name),
        !holds_names(name),
        !holds_a_constant(j, name),
{
    reveal(free_7);
    special_letters!();
    letters![
        "schedule" "separator" "set" "sets" "settle" "settled" "side" "size" "snap" "some"
        "span" "start" "starts" "state" "step" "steps" "stream" "suppression" "tag" "target"
    ];
}

/// Keys that have no default, whatever object they stand in (8 of 9).
#[verifier::opaque]
pub open spec fn free_8(name: Text) -> bool {
    ||| name == "test"@
    ||| name == "time"@
    ||| name == "to"@
    ||| name == "tokenizer"@
    ||| name == "truth"@
    ||| name == "type"@
    ||| name == "typical"@
    ||| name == "unit"@
    ||| name == "until"@
    ||| name == "value"@
    ||| name == "values"@
    ||| name == "what"@
    ||| name == "when"@
    ||| name == "where"@
    ||| name == "why"@
    ||| name == "width"@
    ||| name == "within"@
    ||| name == "zone"@
}

/// They stay.
#[verifier::spinoff_prover]
proof fn lemma_free_8(j: Json, name: Text)
    requires
        free_8(name),
    ensures
        default_of(j, name) is None,
        !says_nothing(name),
        !holds_names(name),
        !holds_a_constant(j, name),
{
    reveal(free_8);
    special_letters!();
    letters![
        "test" "time" "to" "tokenizer" "truth" "type" "typical" "unit" "until" "value" "values"
        "what" "when" "where" "why" "width" "within" "zone"
    ];
}

/// Keys that have no default, whatever object they stand in (9 of 9).
#[verifier::opaque]
pub open spec fn free_9(name: Text) -> bool {
    ||| name == "begins"@
    ||| name == "dates"@
    ||| name == "drop_like"@
    ||| name == "in"@
    ||| name == "keep_like"@
    ||| name == "text"@
}

/// They stay.
#[verifier::spinoff_prover]
proof fn lemma_free_9(j: Json, name: Text)
    requires
        free_9(name),
    ensures
        default_of(j, name) is None,
        !says_nothing(name),
        !holds_names(name),
        !holds_a_constant(j, name),
{
    reveal(free_9);
    special_letters!();
    letters!["begins" "dates" "drop_like" "in" "keep_like" "text"];
}

/// Keys that have no default in any object.
pub open spec fn is_free(name: Text) -> bool {
    ||| free_1(name)
    ||| free_2(name)
    ||| free_3(name)
    ||| free_4(name)
    ||| free_5(name)
    ||| free_6(name)
    ||| free_7(name)
    ||| free_8(name)
    ||| free_9(name)
}

/// How deep what a value holds itself nests, less than the value.
pub proof fn lemma_deeper(j: Json, n: nat, i: int)
    requires
        0 <= i < n <= width(j),
    ensures
        j matches Json::List(of) ==> depth(of[i]) <= deepest(j, n) < depth(j),
        j matches Json::Object(of) ==> depth(of[i].1) <= deepest(j, n) < depth(j),
    decreases width(j) - n, n,
{
    reveal_with_fuel(depth, 2);
    reveal_with_fuel(deepest, 3);
    if n < width(j) {
        lemma_deeper(j, n + 1, i);
        lemma_least(j, n, i);
    } else {
        lemma_least(j, n, i);
    }
}

/// The first part of that.
proof fn lemma_least(j: Json, n: nat, i: int)
    requires
        0 <= i < n <= width(j),
    ensures
        j matches Json::List(of) ==> depth(of[i]) <= deepest(j, n),
        j matches Json::Object(of) ==> depth(of[i].1) <= deepest(j, n),
    decreases n,
{
    reveal_with_fuel(depth, 2);
    reveal_with_fuel(deepest, 3);
    if i < n - 1 {
        lemma_least(j, (n - 1) as nat, i);
    }
}

/// So does what is under a key.
pub proof fn lemma_under_is_less(j: Json, name: Text)
    ensures
        get(j, name) matches Some(v) ==> depth(v) < depth(j),
{
    if let Json::Object(of) = j {
        crate::ordered::lemma_member(of, name);
        if get(j, name) is Some {
            let i = choose|i: int|
                0 <= i < of.len() && (#[trigger] of[i]).0 == name && of[i].1 == get(j, name)->0;
            lemma_deeper(j, of.len(), i);
        }
    }
}

/// Whether what the canonical form of an object has under a key is the
/// canonical form of what the object has, or nothing where that is its default.
pub open spec fn is_kept(j: Json, name: Text) -> bool {
    match get(j, name) {
        None => get(canonical(j), name) is None,
        Some(v) => {
            &&& is_plain(v)
            &&& get(canonical(j), name) == Some(canonical(v)) || (default_of(j, name) == Some(
                canonical(v),
            ) && get(canonical(j), name) is None)
            &&& get(canonical(j), name) is Some ==> depth(canonical(v)) < depth(canonical(j))
        },
    }
}

/// It is, but for constants, names, and what says nothing.
pub proof fn lemma_is_kept(j: Json, name: Text)
    requires
        is_plain(j),
        !says_nothing(name),
        !holds_names(name),
        !holds_a_constant(j, name),
    ensures
        is_kept(j, name),
{
    lemma_under_is_less(canonical(j), name);
    if get(j, name) is None {
        lemma_not_kept(j, name);
    } else {
        let of = j->Object_0;
        crate::ordered::lemma_member(of, name);
        lemma_plain_parts(j);
        let i = choose|i: int|
            0 <= i < of.len() && (#[trigger] of[i]).0 == name && of[i].1 == get(j, name)->0;
        lemma_kept(j, i);
    }
}

/// What is under a key that has no default stays.
pub proof fn lemma_free(j: Json, name: Text)
    requires
        is_plain(j),
        is_free(name),
    ensures
        is_kept(j, name),
        default_of(j, name) is None,
{
    if free_1(name) {
        lemma_free_1(j, name);
    }
    if free_2(name) {
        lemma_free_2(j, name);
    }
    if free_3(name) {
        lemma_free_3(j, name);
    }
    if free_4(name) {
        lemma_free_4(j, name);
    }
    if free_5(name) {
        lemma_free_5(j, name);
    }
    if free_6(name) {
        lemma_free_6(j, name);
    }
    if free_7(name) {
        lemma_free_7(j, name);
    }
    if free_8(name) {
        lemma_free_8(j, name);
    }
    if free_9(name) {
        lemma_free_9(j, name);
    }
    lemma_is_kept(j, name);
}

/// A canonical form has no key that the object has not.
pub proof fn lemma_exactly(j: Json, keys: Seq<Text>)
    requires
        is_plain(j),
        exactly(j, keys),
    ensures
        exactly(canonical(j), keys),
{
    reveal(exactly);
    let of = j->Object_0;
    let c = canonical(j);
    let all = c->Object_0;
    assert forall|i: int| 0 <= i < all.len() implies keys.contains((#[trigger] all[i]).0) by {
        let name = all[i].0;
        crate::ordered::lemma_member(all, name);
        if member(of, name) is None {
            lemma_not_kept(j, name);
        } else {
            crate::ordered::lemma_member(of, name);
        }
    }
}

/// Nor has that of a node, a predicate or a term; and it says no place.
pub proof fn lemma_only(j: Json, keys: Seq<Text>)
    requires
        is_plain(j),
        only(j, keys),
    ensures
        only(canonical(j), keys),
{
    reveal(only);
    lemma_exactly(j, keys + seq!["at"@, "via"@, "written"@]);
    lemma_silent(j, "at"@);
    lemma_silent(j, "via"@);
    lemma_silent(j, "written"@);
}

/// What says nothing is in no canonical form.
pub proof fn lemma_silent(j: Json, name: Text)
    requires
        is_plain(j),
        says_nothing(name),
    ensures
        get(canonical(j), name) is None,
{
    if get(j, name) is None {
        lemma_not_kept(j, name);
    } else {
        let of = j->Object_0;
        crate::ordered::lemma_member(of, name);
        lemma_plain_parts(j);
        let i = choose|i: int|
            0 <= i < of.len() && (#[trigger] of[i]).0 == name && of[i].1 == get(j, name)->0;
        lemma_kept(j, i);
    }
}

/// An object with no key but some has none that is not among them.
pub proof fn lemma_lacks(j: Json, keys: Seq<Text>, name: Text)
    requires
        exactly(j, keys) || only(j, keys) && name != "at"@ && name != "via"@ && name != "written"@,
        !keys.contains(name),
    ensures
        get(j, name) is None,
{
    reveal(exactly);
    reveal(only);
    if let Json::Object(of) = j {
        crate::ordered::lemma_member(of, name);
        if get(j, name) is Some {
            let i = choose|i: int|
                0 <= i < of.len() && (#[trigger] of[i]).0 == name && of[i].1 == get(j, name)->0;
            let all = keys + seq!["at"@, "via"@, "written"@];
            if !exactly(j, keys) {
                assert(all.contains(of[i].0));
                let k = choose|k: int| 0 <= k < all.len() && all[k] == name;
                if k < keys.len() {
                    assert(keys[k] == name);
                }
            }
        }
    }
}

/// Where `clock` has a default, and which.
#[verifier::spinoff_prover]
pub proof fn lemma_clock(j: Json)
    requires
        is_plain(j),
    ensures
        is_kept(j, "clock"@),
        default_of(j, "clock"@) matches Some(v) ==> (is_node(j, "source"@) || is_node(j, "alerts"@))
            && v == str("time"@),
{
    special_letters!();
    lemma_is_kept(j, "clock"@);
}

/// Where `window` has a default, and which.
#[verifier::spinoff_prover]
pub proof fn lemma_window(j: Json)
    requires
        is_plain(j),
    ensures
        is_kept(j, "window"@),
        default_of(j, "window"@) matches Some(v) ==> (is_node(j, "source"@) || is_node(
            j,
            "alerts"@,
        )) && v == str("run"@),
{
    special_letters!();
    lemma_is_kept(j, "window"@);
}

/// Where `list_key` has a default, and which.
#[verifier::spinoff_prover]
pub proof fn lemma_list_key(j: Json)
    requires
        is_plain(j),
    ensures
        is_kept(j, "list_key"@),
        default_of(j, "list_key"@) matches Some(v) ==> (has_key(j, "node"@)) && v == str("whole"@),
{
    special_letters!();
    lemma_is_kept(j, "list_key"@);
}

/// Where `maps` has a default, and which.
#[verifier::spinoff_prover]
pub proof fn lemma_maps(j: Json)
    requires
        is_plain(j),
    ensures
        is_kept(j, "maps"@),
        default_of(j, "maps"@) matches Some(v) ==> (is_node(j, "expand"@)) && v == str("one"@),
{
    special_letters!();
    lemma_is_kept(j, "maps"@);
}

/// Where `partial` has a default, and which.
#[verifier::spinoff_prover]
pub proof fn lemma_partial(j: Json)
    requires
        is_plain(j),
    ensures
        is_kept(j, "partial"@),
        default_of(j, "partial"@) matches Some(v) ==> (is_node(j, "hop"@)) && v == str("keep"@),
{
    special_letters!();
    lemma_is_kept(j, "partial"@);
}

/// Where `ties` has a default, and which.
#[verifier::spinoff_prover]
pub proof fn lemma_ties(j: Json)
    requires
        is_plain(j),
    ensures
        is_kept(j, "ties"@),
        default_of(j, "ties"@) matches Some(v) ==> (is_node(j, "keep"@)) && v == str("pick"@),
{
    special_letters!();
    lemma_is_kept(j, "ties"@);
}

/// Where `past` has a default, and which.
#[verifier::spinoff_prover]
pub proof fn lemma_past(j: Json)
    requires
        is_plain(j),
    ensures
        is_kept(j, "past"@),
        default_of(j, "past"@) matches Some(v) ==> (is_node(j, "keep"@)) && v == str("cut"@),
{
    special_letters!();
    lemma_is_kept(j, "past"@);
}

/// Where `per` has a default, and which.
#[verifier::spinoff_prover]
pub proof fn lemma_per(j: Json)
    requires
        is_plain(j),
    ensures
        is_kept(j, "per"@),
        default_of(j, "per"@) matches Some(v) ==> (is_node(j, "keep"@)) && v == Json::List(
            Seq::empty(),
        ),
{
    special_letters!();
    lemma_is_kept(j, "per"@);
}

/// Where `clash` has a default, and which.
#[verifier::spinoff_prover]
pub proof fn lemma_clash(j: Json)
    requires
        is_plain(j),
    ensures
        is_kept(j, "clash"@),
        default_of(j, "clash"@) matches Some(v) ==> (is_node(j, "join"@)) && v == str("left"@),
{
    special_letters!();
    lemma_is_kept(j, "clash"@);
}

/// Where `in_order` has a default, and which.
#[verifier::spinoff_prover]
pub proof fn lemma_in_order(j: Json)
    requires
        is_plain(j),
    ensures
        is_kept(j, "in_order"@),
        default_of(j, "in_order"@) matches Some(v) ==> (is_node(j, "sequence"@)) && v == Json::Bool(
            true,
        ),
{
    special_letters!();
    lemma_is_kept(j, "in_order"@);
}

/// Where `reuse` has a default, and which.
#[verifier::spinoff_prover]
pub proof fn lemma_reuse(j: Json)
    requires
        is_plain(j),
    ensures
        is_kept(j, "reuse"@),
        default_of(j, "reuse"@) matches Some(v) ==> (is_node(j, "sequence"@)) && v == Json::Bool(
            false,
        ),
{
    special_letters!();
    lemma_is_kept(j, "reuse"@);
}

/// Where `missing` has a default, and which.
#[verifier::spinoff_prover]
pub proof fn lemma_missing(j: Json)
    requires
        is_plain(j),
    ensures
        is_kept(j, "missing"@),
        default_of(j, "missing"@) matches Some(v) ==> (is_call(j, "concat"@)) && v == str(
            "spread"@,
        ),
{
    special_letters!();
    lemma_is_kept(j, "missing"@);
}

/// Where `no_match` has a default, and which.
#[verifier::spinoff_prover]
pub proof fn lemma_no_match(j: Json)
    requires
        is_plain(j),
    ensures
        is_kept(j, "no_match"@),
        default_of(j, "no_match"@) matches Some(v) ==> (is_call(j, "capture"@)) && v == str(
            "missing"@,
        ),
{
    special_letters!();
    lemma_is_kept(j, "no_match"@);
}

/// Where `on_fail` has a default, and which.
#[verifier::spinoff_prover]
pub proof fn lemma_on_fail(j: Json)
    requires
        is_plain(j),
    ensures
        is_kept(j, "on_fail"@),
        default_of(j, "on_fail"@) matches Some(v) ==> (is_call(j, "cast"@)) && v == str("missing"@),
{
    special_letters!();
    lemma_is_kept(j, "on_fail"@);
}

/// Where `fraction` has a default, and which.
#[verifier::spinoff_prover]
pub proof fn lemma_fraction(j: Json)
    requires
        is_plain(j),
    ensures
        is_kept(j, "fraction"@),
        default_of(j, "fraction"@) matches Some(v) ==> (is_call(j, "cast"@)) && v == str("cut"@),
{
    special_letters!();
    lemma_is_kept(j, "fraction"@);
}

/// Where `empty_list` has a default, and which.
#[verifier::spinoff_prover]
pub proof fn lemma_empty_list(j: Json)
    requires
        is_plain(j),
    ensures
        is_kept(j, "empty_list"@),
        default_of(j, "empty_list"@) matches Some(v) ==> (has_key(j, "present"@)) && v
            == Json::Bool(false),
{
    special_letters!();
    lemma_is_kept(j, "empty_list"@);
}

/// Where `skip_missing` has a default, and which.
#[verifier::spinoff_prover]
pub proof fn lemma_skip_missing(j: Json)
    requires
        is_plain(j),
    ensures
        is_kept(j, "skip_missing"@),
        default_of(j, "skip_missing"@) matches Some(v) ==> (has_key(j, "agg"@)) && v == Json::Bool(
            true,
        ),
{
    special_letters!();
    lemma_is_kept(j, "skip_missing"@);
}

/// Where `one` has a default, and which.
#[verifier::spinoff_prover]
pub proof fn lemma_one(j: Json)
    requires
        is_plain(j),
    ensures
        is_kept(j, "one"@),
        default_of(j, "one"@) matches Some(v) ==> (has_key(j, "agg"@)) && v == str("missing"@),
{
    special_letters!();
    lemma_is_kept(j, "one"@);
}

/// Where `reads` has a default, and which.
#[verifier::spinoff_prover]
pub proof fn lemma_reads(j: Json)
    requires
        is_plain(j),
    ensures
        is_kept(j, "reads"@),
        default_of(j, "reads"@) matches Some(v) ==> (has_key(j, "box"@)) && v == str("outside"@),
{
    special_letters!();
    lemma_is_kept(j, "reads"@);
}

/// Where `same_answer` has a default, and which.
#[verifier::spinoff_prover]
pub proof fn lemma_same_answer(j: Json)
    requires
        is_plain(j),
    ensures
        is_kept(j, "same_answer"@),
        default_of(j, "same_answer"@) matches Some(v) ==> (has_key(j, "box"@)) && v == str(
            "never"@,
        ),
{
    special_letters!();
    lemma_is_kept(j, "same_answer"@);
}

/// Where `rows` has a default, and which.
#[verifier::spinoff_prover]
pub proof fn lemma_rows(j: Json)
    requires
        is_plain(j),
    ensures
        is_kept(j, "rows"@),
        default_of(j, "rows"@) matches Some(v) ==> (has_key(j, "box"@)) && v == str("any"@),
{
    special_letters!();
    lemma_is_kept(j, "rows"@);
}

/// Where `times` has a default, and which.
#[verifier::spinoff_prover]
pub proof fn lemma_times(j: Json)
    requires
        is_plain(j),
    ensures
        is_kept(j, "times"@),
        default_of(j, "times"@) matches Some(v) ==> !has_key(j, "within"@) && has_key(j, "name"@)
            && v == Json::Int(1),
{
    special_letters!();
    lemma_is_kept(j, "times"@);
}

/// Where `trigger` has a default, and which.
#[verifier::spinoff_prover]
pub proof fn lemma_trigger(j: Json)
    requires
        is_plain(j),
    ensures
        is_kept(j, "trigger"@),
        default_of(j, "trigger"@) matches Some(v) ==> (has_key(j, "schedule"@)) && v
            == Json::Object(seq![("count"@, Json::Int(0)), ("op"@, str("gt"@))]),
{
    special_letters!();
    lemma_is_kept(j, "trigger"@);
}

/// Where `match` has a default, and which.
#[verifier::spinoff_prover]
pub proof fn lemma_match(j: Json)
    requires
        is_plain(j),
    ensures
        is_kept(j, "match"@),
        default_of(j, "match"@) matches Some(v) ==> (has_key(j, "test"@)) && v == str("any"@),
{
    special_letters!();
    lemma_is_kept(j, "match"@);
}

/// Where `elements` has a default, and which.
#[verifier::spinoff_prover]
pub proof fn lemma_elements(j: Json)
    requires
        is_plain(j),
    ensures
        is_kept(j, "elements"@),
        default_of(j, "elements"@) matches Some(v) ==> (has_key(j, "test"@)) && v == str("any"@),
{
    special_letters!();
    lemma_is_kept(j, "elements"@);
}

/// Where `negated` has a default, and which.
#[verifier::spinoff_prover]
pub proof fn lemma_negated(j: Json)
    requires
        is_plain(j),
    ensures
        is_kept(j, "negated"@),
        default_of(j, "negated"@) matches Some(v) ==> (has_key(j, "test"@)) && v == Json::Bool(
            false,
        ),
{
    special_letters!();
    lemma_is_kept(j, "negated"@);
}

/// Where `case` has a default, and which.
#[verifier::spinoff_prover]
pub proof fn lemma_case(j: Json)
    requires
        is_plain(j),
    ensures
        is_kept(j, "case"@),
        default_of(j, "case"@) matches Some(v) ==> (has_key(j, "test"@) && !needs_case(j)) && v
            == str("exact"@),
{
    special_letters!();
    lemma_is_kept(j, "case"@);
}

/// Where `flags` has a default, and which.
#[verifier::spinoff_prover]
pub proof fn lemma_flags(j: Json)
    requires
        is_plain(j),
    ensures
        is_kept(j, "flags"@),
        default_of(j, "flags"@) matches Some(v) ==> (has_key(j, "test"@)) && v == str(Seq::empty()),
{
    special_letters!();
    lemma_is_kept(j, "flags"@);
}

/// Where `wildcards` has a default, and which.
#[verifier::spinoff_prover]
pub proof fn lemma_wildcards(j: Json)
    requires
        is_plain(j),
    ensures
        is_kept(j, "wildcards"@),
        default_of(j, "wildcards"@) matches Some(v) ==> (has_key(j, "test"@)) && v == str("*?"@),
{
    special_letters!();
    lemma_is_kept(j, "wildcards"@);
}

/// Where `edges` has a default, and which.
#[verifier::spinoff_prover]
pub proof fn lemma_edges(j: Json)
    requires
        is_plain(j),
    ensures
        is_kept(j, "edges"@),
        default_of(j, "edges"@) matches Some(v) ==> if has_key(j, "stream"@) {
            v == str("[]"@)
        } else {
            has_key(j, "lookback"@) && v == str("[)"@)
        },
{
    special_letters!();
    lemma_is_kept(j, "edges"@);
}

/// Where `empty` has a default other than an aggregate's: nowhere.
#[verifier::spinoff_prover]
pub proof fn lemma_empty(j: Json)
    requires
        is_plain(j),
        !has_key(j, "agg"@),
    ensures
        is_kept(j, "empty"@),
        default_of(j, "empty"@) is None,
{
    special_letters!();
    lemma_is_kept(j, "empty"@);
}

} // verus!
