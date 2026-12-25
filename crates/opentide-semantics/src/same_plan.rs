//! Each node of a plan reads the same in the canonical form.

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
use crate::module::Choice;
#[cfg(verus_keep_ghost)]
use crate::same::{lemma_parts, same};
#[cfg(verus_keep_ghost)]
use crate::same_part::*;
#[cfg(verus_keep_ghost)]
use crate::same_term::{lemma_only_any, lemma_opaque};
#[cfg(verus_keep_ghost)]
use crate::still::{lemma_kept, lemma_not_kept, lemma_plain_parts, lemma_sorted_has};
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

/// What nodes hold besides: windows, frames, aggregates and steps.
pub proof fn lemma_node_parts(r: Readers, q: Readers, deep: nat)
    requires
        agree(r, q, deep),
    ensures
        forall|v: Json|
            #![trigger reach(q, canonical(v))]
            fits_in(v, deep) && reach(r, v) is Some ==> reach(q, canonical(v)) == reach(r, v),
        forall|v: Json|
            #![trigger resets(q, canonical(v))]
            fits_in(v, deep) && resets(r, v) is Some ==> resets(q, canonical(v)) == resets(r, v),
        forall|v: Json|
            #![trigger frame(q, canonical(v))]
            fits_in(v, deep) && frame(r, v) is Some ==> frame(q, canonical(v)) == frame(r, v),
        forall|v: Json|
            #![trigger until(q, canonical(v))]
            fits_in(v, deep) && until(r, v) is Some ==> until(q, canonical(v)) == until(r, v),
        forall|v: Json|
            #![trigger aggregates(q, canonical(v))]
            fits_in(v, deep) && aggregates(r, v) is Some ==> aggregates(q, canonical(v))
                == aggregates(r, v),
        forall|v: Json|
            #![trigger scan_steps(q, canonical(v))]
            fits_in(v, deep) && scan_steps(r, v) is Some ==> scan_steps(q, canonical(v))
                == scan_steps(r, v),
        forall|v: Json|
            #![trigger steps(q, canonical(v))]
            fits_in(v, deep) && steps(r, v) is Some ==> steps(q, canonical(v)) == steps(r, v),
{
    assert forall|v: Json|
        #![trigger reach(q, canonical(v))]
        fits_in(v, deep) && reach(r, v) is Some implies reach(q, canonical(v)) == reach(r, v) by {
        lemma_agree_less(r, q, deep, v);
        lemma_reach(r, q, v);
    }
    assert forall|v: Json|
        #![trigger resets(q, canonical(v))]
        fits_in(v, deep) && resets(r, v) is Some implies resets(q, canonical(v)) == resets(
        r,
        v,
    ) by {
        lemma_agree_less(r, q, deep, v);
        lemma_resets(r, q, v);
    }
    assert forall|v: Json|
        #![trigger frame(q, canonical(v))]
        fits_in(v, deep) && frame(r, v) is Some implies frame(q, canonical(v)) == frame(r, v) by {
        lemma_agree_less(r, q, deep, v);
        lemma_frame(r, q, v);
    }
    assert forall|v: Json|
        #![trigger until(q, canonical(v))]
        fits_in(v, deep) && until(r, v) is Some implies until(q, canonical(v)) == until(r, v) by {
        lemma_agree_less(r, q, deep, v);
        lemma_until(r, q, v);
    }
    let aggregate_read = |a: Json| aggregate(r, a);
    let aggregate_again = |a: Json| aggregate(q, a);
    assert(carries(aggregate_read, aggregate_again, deep)) by {
        assert forall|v: Json|
            fits_in(v, deep) && (#[trigger] aggregate_read(v)) is Some implies aggregate_again(
            canonical(v),
        ) == aggregate_read(v) by {
            lemma_agree_less(r, q, deep, v);
            lemma_aggregate(r, q, v);
        }
    }
    assert forall|v: Json|
        #![trigger aggregates(q, canonical(v))]
        fits_in(v, deep) && aggregates(r, v) is Some implies aggregates(q, canonical(v))
        == aggregates(r, v) by {
        lemma_all(v, aggregate_read, aggregate_again, deep);
    }
    let scan_step_read = |s: Json| scan_step(r, s);
    let scan_step_again = |s: Json| scan_step(q, s);
    assert(carries(scan_step_read, scan_step_again, deep)) by {
        assert forall|v: Json|
            fits_in(v, deep) && (#[trigger] scan_step_read(v)) is Some implies scan_step_again(
            canonical(v),
        ) == scan_step_read(v) by {
            lemma_agree_less(r, q, deep, v);
            lemma_scan_step(r, q, v);
        }
    }
    assert forall|v: Json|
        #![trigger scan_steps(q, canonical(v))]
        fits_in(v, deep) && scan_steps(r, v) is Some implies scan_steps(q, canonical(v))
        == scan_steps(r, v) by {
        lemma_all(v, scan_step_read, scan_step_again, deep);
    }
    let step_read = |s: Json| step(r, s);
    let step_again = |s: Json| step(q, s);
    assert(carries(step_read, step_again, deep)) by {
        assert forall|v: Json|
            fits_in(v, deep) && (#[trigger] step_read(v)) is Some implies step_again(canonical(v))
            == step_read(v) by {
            lemma_agree_less(r, q, deep, v);
            lemma_step(r, q, v);
        }
    }
    assert forall|v: Json|
        #![trigger steps(q, canonical(v))]
        fits_in(v, deep) && steps(r, v) is Some implies steps(q, canonical(v)) == steps(r, v) by {
        lemma_all(v, step_read, step_again, deep);
    }
}

/// The list of nothing is read as nothing.
pub proof fn lemma_nothing<T>(read: spec_fn(Json) -> Option<T>)
    ensures
        all_of(Json::List(Seq::empty()), read) == Some(Seq::<T>::empty()),
{
    assert(all_of(Json::List(Seq::empty()), read)->0 =~= Seq::empty());
}

/// Only it has the canonical form of the list of nothing.
pub proof fn lemma_from_nothing(j: Json)
    ensures
        canonical(j) == Json::List(Seq::empty()) ==> j == Json::List(Seq::empty()),
{
    lemma_kind(j);
    if canonical(j) == Json::List(Seq::empty()) {
        assert(canonical_items(j).len() == 0);
        assert(j->List_0 =~= Seq::empty());
    }
}

/// An object whose keys are names, with each value in the canonical form.
pub open spec fn renamed(j: Json) -> Json {
    Json::Object(by_name(named_members(j)))
}

/// What the canonical form of an object has under a key that holds names.
#[verifier::spinoff_prover]
pub proof fn lemma_names_kept(j: Json, name: Text)
    requires
        is_plain(j),
        holds_names(name),
    ensures
        match get(j, name) {
            None => get(canonical(j), name) is None,
            Some(v) => is_plain(v) && (v is Object ==> get(canonical(j), name) == Some(renamed(v))
                && depth(renamed(v)) < depth(canonical(j))),
        },
{
    letters!["const" "example" "plans" "tokenizers" "names" "at" "via" "written" "reason" "clock"
        "window" "list_key" "maps" "partial" "ties" "past" "per" "clash" "in_order" "reuse"
        "missing" "no_match" "on_fail" "fraction" "empty_list" "skip_missing" "one" "empty" "reads"
        "same_answer" "rows" "times" "trigger" "edges" "match" "elements" "negated" "case" "flags"
        "wildcards"];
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

/// An object whose keys are names reads as the same map.
pub proof fn lemma_by_names<T>(
    j: Json,
    read: spec_fn(Json) -> Option<T>,
    again: spec_fn(Json) -> Option<T>,
    deep: nat,
)
    requires
        is_plain(j),
        depth(renamed(j)) <= deep,
        carries(read, again, deep),
        by_names(j, read) is Some,
    ensures
        by_names(renamed(j), again) == by_names(j, read),
{
    lemma_plain_parts(j);
    let of = j->Object_0;
    let named = named_members(j);
    let all = by_name(named);
    let c = renamed(j);
    assert(crate::ordered::once(named));
    crate::ordered::lemma_by_name(named);
    lemma_sorted_has(named);
    crate::ordered::lemma_in_order_once(all);
    assert forall|i: int| 0 <= i < all.len() implies exists|k: int|
        0 <= k < of.len() && #[trigger] of[k].0 == all[i].0 && again((#[trigger] all[i]).1) == read(
            of[k].1,
        ) && get(j, all[i].0) == Some(of[k].1) && get(c, all[i].0) == Some(all[i].1) && again(
            all[i].1,
        ) is Some by {
        assert(all.contains(all[i]));
        let k = choose|k: int| 0 <= k < named.len() && named[k] == all[i];
        assert(named[k] == (of[k].0, canonical(of[k].1)));
        lemma_deeper(c, all.len(), i);
        assert(fits_in(of[k].1, deep));
        assert(read(of[k].1) is Some);
        crate::ordered::lemma_member(of, of[k].0);
        crate::ordered::lemma_member(all, all[i].0);
        assert(of[k].0 == all[i].0);
    }
    let theirs = all.map_values(|m: (Text, Json)| m.0);
    let ours = of.map_values(|m: (Text, Json)| m.0);
    let a = theirs.to_set();
    let b = ours.to_set();
    assert forall|n: Text| #[trigger] a.contains(n) <==> b.contains(n) by {
        if a.contains(n) {
            let i = choose|i: int| 0 <= i < theirs.len() && theirs[i] == n;
            assert(all[i].0 == n);
            let k = choose|k: int| 0 <= k < of.len() && #[trigger] of[k].0 == all[i].0;
            assert(ours[k] == n);
        }
        if b.contains(n) {
            let k = choose|k: int| 0 <= k < ours.len() && ours[k] == n;
            assert(named[k].0 == n);
            assert(named.contains(named[k]));
            assert(all.contains(named[k]));
            let i = choose|i: int| 0 <= i < all.len() && all[i] == named[k];
            assert(theirs[i] == n);
        }
    }
    assert(a =~= b);
    let x = by_names(j, read)->0;
    let y = by_names(c, again)->0;
    assert(by_names(c, again) is Some);
    assert forall|n: Text| a.contains(n) implies #[trigger] x[n] == y[n] by {
        let i = choose|i: int| 0 <= i < theirs.len() && theirs[i] == n;
        assert(all[i].0 == n);
        assert(again(all[i].1) is Some);
    }
    assert(x =~= y);
}

/// The names of a join's columns, or a module's tokenizers.
pub proof fn lemma_names_by_name(j: Json)
    requires
        is_plain(j),
        names_by_name(j) is Some,
    ensures
        names_by_name(renamed(j)) == names_by_name(j),
{
    lemma_simple();
    let read = |v: Json| a_name(v);
    assert(carries(read, read, depth(renamed(j))));
    lemma_by_names(j, read, read, depth(renamed(j)));
}

} // verus!

same! {
    /// `source`.
    #[verifier::rlimit(60)]
    lemma_source_node(r, q, j) of [source_form(r, j)] => [source_form(q, canonical(j))],
    when [is_node(j, "source"@)],
    keys ["name"],
    words [Clock],
    {
        reveal(source_form);
        lemma_only_any(j);
        lemma_node_parts(r, q, below(j));
        lemma_orders(r, q, below(j));
        lemma_clock(j);
        word::lemma_clock();
        lemma_window(j);
        reveal(reach);
        if get(j, "window"@) is Some {
            lemma_kind(get(j, "window"@)->0);
        }
    }
}

same! {
    /// `reference`.
    #[verifier::rlimit(60)]
    lemma_reference_node(r, q, j) of [reference_form(r, j)] => [reference_form(q, canonical(j))],
    when [is_node(j, "reference"@)],
    keys ["columns" "name"],
    words [],
    {
        reveal(reference_form);
        lemma_only_any(j);
        lemma_node_parts(r, q, below(j));
        lemma_orders(r, q, below(j));
    }
}

same! {
    /// `alerts`.
    #[verifier::rlimit(60)]
    lemma_alerts_node(r, q, j) of [alerts_form(r, j)] => [alerts_form(q, canonical(j))],
    when [is_node(j, "alerts"@)],
    keys ["rule"],
    words [Clock],
    {
        reveal(alerts_form);
        lemma_only_any(j);
        lemma_node_parts(r, q, below(j));
        lemma_orders(r, q, below(j));
        lemma_clock(j);
        word::lemma_clock();
        lemma_window(j);
        reveal(reach);
        if get(j, "window"@) is Some {
            lemma_kind(get(j, "window"@)->0);
        }
    }
}

same! {
    /// `values`.
    #[verifier::rlimit(60)]
    lemma_values_node(r, q, j) of [values_form(r, j)] => [values_form(q, canonical(j))],
    when [is_node(j, "values"@)],
    keys ["columns"],
    words [],
    {
        reveal(values_form);
        lemma_only_any(j);
        lemma_node_parts(r, q, below(j));
        lemma_orders(r, q, below(j));
        letters!["at" "box" "columns" "node" "rows" "via" "written"];
        lemma_lacks(j, seq!["node"@, "columns"@, "rows"@], "box"@);
        lemma_rows(j);
    }
}

same! {
    /// `ref`.
    #[verifier::rlimit(60)]
    lemma_ref_node(r, q, j) of [ref_form(r, j)] => [ref_form(q, canonical(j))],
    when [is_node(j, "ref"@)],
    keys ["plan"],
    words [],
    {
        reveal(ref_form);
        lemma_only_any(j);
        lemma_node_parts(r, q, below(j));
        lemma_orders(r, q, below(j));
    }
}

same! {
    /// `filter`.
    #[verifier::rlimit(60)]
    lemma_filter_node(r, q, j) of [filter_form(r, j)] => [filter_form(q, canonical(j))],
    when [is_node(j, "filter"@)],
    keys ["from" "input" "where"],
    words [],
    {
        reveal(filter_form);
        lemma_only_any(j);
        lemma_node_parts(r, q, below(j));
        lemma_orders(r, q, below(j));
    }
}

same! {
    /// `map`.
    #[verifier::rlimit(60)]
    lemma_map_node(r, q, j) of [map_form(r, j)] => [map_form(q, canonical(j))],
    when [is_node(j, "map"@)],
    keys ["drop" "input" "keep" "set"],
    words [],
    {
        reveal(map_form);
        reveal(free_9);
        lemma_free(j, "drop_like"@);
        lemma_free(j, "keep_like"@);
        lemma_only_any(j);
        lemma_node_parts(r, q, below(j));
        lemma_orders(r, q, below(j));
    }
}

same! {
    /// `expand`.
    #[verifier::rlimit(60)]
    lemma_expand_node(r, q, j) of [expand_form(r, j)] => [expand_form(q, canonical(j))],
    when [is_node(j, "expand"@)],
    keys ["columns" "index" "input"],
    words [DropKeep Maps],
    {
        reveal(expand_form);
        lemma_only_any(j);
        lemma_node_parts(r, q, below(j));
        lemma_orders(r, q, below(j));
        letters!["agg" "at" "call" "columns" "empty" "index" "input" "maps" "missing" "node" "via" "written"];
        lemma_lacks(j, seq!["node"@, "input"@, "columns"@, "missing"@, "empty"@, "index"@, "maps"@], "agg"@);
        lemma_lacks(j, seq!["node"@, "input"@, "columns"@, "missing"@, "empty"@, "index"@, "maps"@], "call"@);
        lemma_empty(j);
        lemma_maps(j);
        word::lemma_maps();
        lemma_missing(j);
    }
}

same! {
    /// `hop`.
    #[verifier::rlimit(60)]
    lemma_hop_node(r, q, j) of [hop_form(r, j)] => [hop_form(q, canonical(j))],
    when [is_node(j, "hop"@)],
    keys ["as" "input" "origin" "size" "step" "time"],
    words [DropKeep],
    {
        reveal(hop_form);
        lemma_only_any(j);
        lemma_node_parts(r, q, below(j));
        lemma_orders(r, q, below(j));
        lemma_partial(j);
        word::lemma_drop_keep();
    }
}

same! {
    /// `union`.
    #[verifier::rlimit(60)]
    lemma_union_node(r, q, j) of [union_form(r, j)] => [union_form(q, canonical(j))],
    when [is_node(j, "union"@)],
    keys ["inputs" "tag"],
    words [],
    {
        reveal(union_form);
        lemma_only_any(j);
        lemma_node_parts(r, q, below(j));
        lemma_orders(r, q, below(j));
    }
}

same! {
    /// `group`.
    #[verifier::rlimit(60)]
    lemma_group_node(r, q, j) of [group_form(r, j)] => [group_form(q, canonical(j))],
    when [is_node(j, "group"@)],
    keys ["aggs" "input" "keys" "max_groups" "missing_key" "on_empty"],
    words [ListKey MissingKey OnEmpty PastGroups],
    {
        reveal(group_form);
        lemma_only_any(j);
        lemma_node_parts(r, q, below(j));
        lemma_orders(r, q, below(j));
        letters!["group" "keep"];
        lemma_list_key(j);
        word::lemma_list_key();
        lemma_past(j);
    }
}

same! {
    /// `window`.
    #[verifier::rlimit(60)]
    lemma_window_node(r, q, j) of [window_form(r, j)] => [window_form(q, canonical(j))],
    when [is_node(j, "window"@)],
    keys ["aggs" "frame" "input" "missing_key" "order" "partition" "reset"],
    words [ListKey MissingKey],
    {
        reveal(window_form);
        lemma_only_any(j);
        lemma_node_parts(r, q, below(j));
        lemma_orders(r, q, below(j));
        reveal(keyed_by);
        lemma_list_key(j);
        word::lemma_list_key();
    }
}

same! {
    /// `session`.
    #[verifier::rlimit(60)]
    lemma_session_node(r, q, j) of [session_form(r, j)] => [session_form(q, canonical(j))],
    when [is_node(j, "session"@)],
    keys ["as" "edge" "ends" "first" "input" "max_gap" "max_rows" "max_span" "missing_key" "order" "partition" "starts" "time"],
    words [Edge ListKey MissingKey],
    {
        reveal(session_form);
        lemma_only_any(j);
        lemma_node_parts(r, q, below(j));
        lemma_orders(r, q, below(j));
        reveal(keyed_by);
        lemma_list_key(j);
        word::lemma_list_key();
    }
}

same! {
    /// `scan`.
    #[verifier::rlimit(60)]
    lemma_scan_node(r, q, j) of [scan_form(r, j)] => [scan_form(q, canonical(j))],
    when [is_node(j, "scan"@)],
    keys ["emit" "input" "missing_key" "order" "partition" "state" "steps"],
    words [ListKey MissingKey],
    {
        reveal(scan_form);
        lemma_only_any(j);
        lemma_node_parts(r, q, below(j));
        lemma_orders(r, q, below(j));
        reveal(keyed_by);
        lemma_list_key(j);
        word::lemma_list_key();
    }
}

same! {
    /// `fill`.
    #[verifier::rlimit(60)]
    lemma_fill_node(r, q, j) of [fill_form(r, j)] => [fill_form(q, canonical(j))],
    when [is_node(j, "fill"@)],
    keys ["axis" "from" "input" "keys" "on_empty" "set" "step" "to"],
    words [OnEmpty],
    {
        reveal(fill_form);
        lemma_only_any(j);
        lemma_node_parts(r, q, below(j));
        lemma_orders(r, q, below(j));
    }
}

same! {
    /// `keep`.
    #[verifier::rlimit(60)]
    lemma_keep_node(r, q, j) of [keep_form(r, j)] => [keep_form(q, canonical(j))],
    when [is_node(j, "keep"@)],
    keys ["input" "missing_key" "n" "order"],
    words [KeepTies ListKey MissingKey PastKeep],
    {
        reveal(keep_form);
        lemma_only_any(j);
        lemma_node_parts(r, q, below(j));
        lemma_orders(r, q, below(j));
        lemma_list_key(j);
        word::lemma_list_key();
        lemma_past(j);
        lemma_per(j);
        lemma_ties(j);
        word::lemma_keep_ties();
        word::lemma_past_keep();
        lemma_nothing(r.term);
        lemma_nothing(q.term);
        if get(j, "per"@) is Some {
            lemma_from_nothing(get(j, "per"@)->0);
        }
    }
}

same! {
    /// `join`.
    #[verifier::rlimit(60)]
    lemma_join_node(r, q, j) of [join_form(r, j)] => [join_form(q, canonical(j))],
    when [is_node(j, "join"@)],
    keys ["kind" "left" "missing_key" "on" "right" "where"],
    words [Clash JoinKind ListKey MissingKey],
    {
        reveal(join_form);
        lemma_only_any(j);
        lemma_node_parts(r, q, below(j));
        lemma_orders(r, q, below(j));
        lemma_clash(j);
        word::lemma_clash();
        lemma_list_key(j);
        word::lemma_list_key();
        lemma_names_kept(j, "names"@);
        if get(j, "names"@) is Some {
            lemma_names_by_name(get(j, "names"@)->0);
        }
    }
}

same! {
    /// `sequence`.
    #[verifier::rlimit(60)]
    lemma_sequence_node(r, q, j) of [sequence_form(r, j)] => [sequence_form(q, canonical(j))],
    when [is_node(j, "sequence"@)],
    keys ["edge" "missing_key" "order" "pick" "settled" "steps" "until" "within"],
    words [Edge ListKey MissingKey PickKind StepTies bool],
    {
        reveal(sequence_form);
        lemma_only_any(j);
        lemma_node_parts(r, q, below(j));
        lemma_orders(r, q, below(j));
        letters!["keep" "sequence"];
        lemma_in_order(j);
        word::lemma_bool(true);
        lemma_list_key(j);
        word::lemma_list_key();
        lemma_reuse(j);
        word::lemma_bool(false);
        lemma_ties(j);
        let long = |j: Json| lasting(j);
        assert(carries(long, long, below(j)));
        lemma_or_null(get(j, "within"@)->0, long, long, below(j));
    }
}

same! {
    /// `path`.
    #[verifier::rlimit(60)]
    lemma_path_node(r, q, j) of [path_form(r, j)] => [path_form(q, canonical(j))],
    when [is_node(j, "path"@)],
    keys ["as" "end" "from" "link" "max" "min" "start" "time" "to"],
    words [],
    {
        reveal(path_form);
        lemma_only_any(j);
        lemma_node_parts(r, q, below(j));
        lemma_orders(r, q, below(j));
        let many = |j: Json| count(j);
        assert(carries(many, many, below(j)));
        lemma_or_null(get(j, "max"@)->0, many, many, below(j));
    }
}

same! {
    /// `apply`.
    #[verifier::rlimit(60)]
    lemma_apply_node(r, q, j) of [apply_form(r, j)] => [apply_form(q, canonical(j))],
    when [is_node(j, "apply"@)],
    keys ["input" "kind" "max" "params" "plan"],
    words [JoinKind PastApply],
    {
        reveal(apply_form);
        lemma_only_any(j);
        lemma_node_parts(r, q, below(j));
        lemma_orders(r, q, below(j));
        letters!["apply" "keep"];
        lemma_past(j);
    }
}

same! {
    /// `box`.
    #[verifier::rlimit(60)]
    lemma_box_node(r, q, j) of [box_form(r, j)] => [box_form(q, canonical(j))],
    when [is_node(j, "box"@)],
    keys ["inputs" "sets"],
    words [BoxRows],
    {
        reveal(box_form);
        lemma_only_any(j);
        lemma_node_parts(r, q, below(j));
        lemma_orders(r, q, below(j));
        lemma_rows(j);
        lemma_opaque(r, q, j);
        word::lemma_box_rows();
        lemma_nothing(q.plan);
    }
}

same! {
    /// `write`.
    #[verifier::rlimit(60)]
    lemma_write_node(r, q, j) of [write_form(r, j)] => [write_form(q, canonical(j))],
    when [is_node(j, "write"@)],
    keys ["input" "target"],
    words [],
    {
        reveal(write_form);
        lemma_only_any(j);
        lemma_node_parts(r, q, below(j));
        lemma_orders(r, q, below(j));
    }
}

verus! {

/// A node.
pub proof fn lemma_plan(r: Readers, q: Readers, j: Json)
    requires
        is_plain(j),
        agree(r, q, below(j)),
        plan_form(r, j) is Some,
    ensures
        plan_form(q, canonical(j)) == plan_form(r, j),
{
    reveal(plan_form);
    reveal(free_1);
    reveal(free_2);
    reveal(free_3);
    reveal(free_4);
    reveal(free_5);
    reveal(free_6);
    reveal(free_7);
    reveal(free_8);
    lemma_free(j, "node"@);
    let kind = get(j, "node"@)->0->Str_0;
    if kind == "source"@ {
        lemma_source_node(r, q, j);
    } else if kind == "reference"@ {
        lemma_reference_node(r, q, j);
    } else if kind == "alerts"@ {
        lemma_alerts_node(r, q, j);
    } else if kind == "values"@ {
        lemma_values_node(r, q, j);
    } else if kind == "ref"@ {
        lemma_ref_node(r, q, j);
    } else if kind == "filter"@ {
        lemma_filter_node(r, q, j);
    } else if kind == "map"@ {
        lemma_map_node(r, q, j);
    } else if kind == "expand"@ {
        lemma_expand_node(r, q, j);
    } else if kind == "hop"@ {
        lemma_hop_node(r, q, j);
    } else if kind == "union"@ {
        lemma_union_node(r, q, j);
    } else if kind == "group"@ {
        lemma_group_node(r, q, j);
    } else if kind == "window"@ {
        lemma_window_node(r, q, j);
    } else if kind == "session"@ {
        lemma_session_node(r, q, j);
    } else if kind == "scan"@ {
        lemma_scan_node(r, q, j);
    } else if kind == "fill"@ {
        lemma_fill_node(r, q, j);
    } else if kind == "keep"@ {
        lemma_keep_node(r, q, j);
    } else if kind == "join"@ {
        lemma_join_node(r, q, j);
    } else if kind == "sequence"@ {
        lemma_sequence_node(r, q, j);
    } else if kind == "path"@ {
        lemma_path_node(r, q, j);
    } else if kind == "apply"@ {
        lemma_apply_node(r, q, j);
    } else if kind == "box"@ {
        lemma_box_node(r, q, j);
    } else if kind == "write"@ {
        lemma_write_node(r, q, j);
    }
}

} // verus!
