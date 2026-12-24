//! The canonical form of a canonical form is itself, and what is under a key
//! of one.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::canonical::*;
#[cfg(verus_keep_ghost)]
use crate::form::{is_finite, is_plain};
use crate::json::Json;
#[cfg(verus_keep_ghost)]
use crate::ordered::*;
use crate::value::Text;
#[cfg(verus_keep_ghost)]
use crate::written::{legible, lemma_reads_back};

verus! {

/// The keys that say what an object is: none of them has a default.
#[verifier::opaque]
pub open spec fn tells(name: Text) -> bool {
    ||| name == "node"@
    ||| name == "call"@
    ||| name == "test"@
    ||| name == "op"@
    ||| name == "present"@
    ||| name == "agg"@
    ||| name == "box"@
    ||| name == "by"@
    ||| name == "input"@
    ||| name == "name"@
    ||| name == "schedule"@
    ||| name == "stream"@
    ||| name == "lookback"@
    ||| name == "open"@
    ||| name == "within"@
    ||| name == "from"@
    ||| name == "value"@
}

/// The names of the keys, letter by letter.
#[cfg(verus_keep_ghost)]
macro_rules! letters {
    ($($name:literal)*) => {
        verus_proof_expr! {{ $( reveal_strlit($name); )* }}
    };
}

/// They stay, as what they are.
proof fn lemma_tells(j: Json, name: Text)
    requires
        tells(name),
    ensures
        default_of(j, name) is None,
        !says_nothing(name),
        !holds_names(name),
        !holds_a_constant(j, name),
{
    reveal(tells);
    letters!["node" "call" "test" "op" "present" "agg" "box" "by" "input" "name" "schedule"
        "stream" "lookback" "open" "within" "from" "value" "at" "via" "written" "reason" "plans" "tokenizers" "names"
        "const" "example" "empty" "clock" "window" "list_key" "maps" "partial" "ties" "past" "per"
        "clash" "in_order" "reuse" "missing" "no_match" "on_fail" "fraction" "empty_list"
        "skip_missing" "one" "reads" "same_answer" "rows" "times" "trigger" "edges" "match"
        "elements" "negated" "case" "flags" "wildcards"];
    assert(name.len() <= 8);
}

/// The members that the canonical form has are among those of the object, and
/// stand once when those do.
pub proof fn lemma_said(j: Json, of: Seq<(Text, Json)>)
    ensures
        forall|m: (Text, Json)| #[trigger]
            said(j, of).contains(m) <==> of.contains(m) && is_said(j, m),
        once(of) ==> once(said(j, of)),
        (forall|i: int| 0 <= i < of.len() ==> is_said(j, #[trigger] of[i])) ==> said(j, of) == of,
    decreases of.len(),
{
    if of.len() > 0 {
        let less = of.drop_last();
        let last = of.last();
        lemma_said(j, less);
        assert(of =~= less.push(last));
        let had = said(j, less);
        assert forall|m: (Text, Json)| #[trigger]
            said(j, of).contains(m) <==> of.contains(m) && is_said(j, m) by {
            lemma_push_has(less, last, m);
            lemma_push_has(had, last, m);
        }
        if once(of) {
            assert(once(less));
            if is_said(j, last) {
                let all = had.push(last);
                assert forall|i: int, k: int| 0 <= i < k < all.len() implies (#[trigger] all[i]).0
                    != (#[trigger] all[k]).0 by {
                    if k == had.len() {
                        assert(had.contains(had[i]));
                        let q = choose|q: int| 0 <= q < less.len() && less[q] == had[i];
                        assert(of[q] == had[i] && of[of.len() - 1] == last);
                    } else {
                        assert(all[i] == had[i] && all[k] == had[k]);
                    }
                }
            }
        }
        if forall|i: int| 0 <= i < of.len() ==> is_said(j, #[trigger] of[i]) {
            assert forall|i: int| 0 <= i < less.len() implies is_said(j, #[trigger] less[i]) by {
                assert(of[i] == less[i]);
            }
            assert(of[of.len() - 1] == last);
        }
    }
}

/// What a list with one more has.
proof fn lemma_push_has(of: Seq<(Text, Json)>, one: (Text, Json), m: (Text, Json))
    ensures
        of.push(one).contains(m) <==> of.contains(m) || m == one,
{
    let all = of.push(one);
    if of.contains(m) {
        let i = choose|i: int| 0 <= i < of.len() && of[i] == m;
        assert(all[i] == m);
    }
    if m == one {
        assert(all[of.len() as int] == m);
    }
    if all.contains(m) {
        let i = choose|i: int| 0 <= i < all.len() && all[i] == m;
        if i < of.len() {
            assert(of[i] == m);
        }
    }
}

/// Members in the order of their names are the same ones.
pub proof fn lemma_sorted_has(of: Seq<(Text, Json)>)
    ensures
        forall|m: (Text, Json)| #[trigger] by_name(of).contains(m) <==> of.contains(m),
{
    broadcast use vstd::seq_lib::group_to_multiset_ensures;

    lemma_by_name(of);
    assert forall|m: (Text, Json)| #[trigger] by_name(of).contains(m) <==> of.contains(m) by {
        assert(by_name(of).to_multiset().count(m) == of.to_multiset().count(m));
    }
}

/// Members of whose names none stands twice give what each of them says.
proof fn lemma_found(of: Seq<(Text, Json)>, name: Text)
    requires
        once(of),
    ensures
        forall|v: Json| #[trigger] of.contains((name, v)) <==> member(of, name) == Some(v),
{
    lemma_member(of, name);
    assert forall|v: Json| #[trigger] of.contains((name, v)) <==> member(of, name) == Some(v) by {
        if of.contains((name, v)) {
            let i = choose|i: int| 0 <= i < of.len() && of[i] == (name, v);
            assert(of[i].0 == name);
        }
        if member(of, name) == Some(v) {
            let i = choose|i: int|
                0 <= i < of.len() && (#[trigger] of[i]).0 == name && of[i].1 == v;
            assert(of[i] == (name, v));
        }
    }
}

/// What a member becomes is plain.
pub proof fn lemma_member_is_plain(j: Json, i: int)
    requires
        is_plain(j),
        j is Object,
        0 <= i < (j->Object_0).len(),
    ensures
        is_plain(canonical_member(j, i)),
{
    lemma_plain_parts(j);
    let (name, v) = (j->Object_0)[i];
    if holds_a_constant(j, name) {
        lemma_ordered_still(v);
    } else if holds_names(name) && v is Object {
        lemma_named_still(v);
    } else {
        lemma_canonical_still(v);
    }
}

/// Two canonical texts are equal exactly when the canonical forms are.
pub proof fn lemma_texts_tell(a: Json, b: Json)
    requires
        legible(canonical(a)),
        legible(canonical(b)),
    ensures
        canonical_text(a) == canonical_text(b) <==> canonical(a) == canonical(b),
{
    lemma_reads_back(canonical(a));
    lemma_reads_back(canonical(b));
}

/// The names of a plain object stand once, and what it holds is plain.
pub proof fn lemma_plain_parts(j: Json)
    requires
        is_plain(j),
    ensures
        j matches Json::List(of) ==> forall|i: int|
            0 <= i < of.len() ==> is_plain(#[trigger] of[i]),
        j matches Json::Object(of) ==> once(of) && forall|i: int|
            0 <= i < of.len() ==> is_plain((#[trigger] of[i]).1),
{
    reveal(is_plain);
}

/// What is under a key of a canonical form: what the canonical form makes of
/// it, unless it says nothing.
pub proof fn lemma_kept(j: Json, i: int)
    requires
        is_plain(j),
        j is Object,
        0 <= i < (j->Object_0).len(),
    ensures
        ({
            let name = (j->Object_0)[i].0;
            get(canonical(j), name) == if is_said(j, (name, canonical_member(j, i))) {
                Some(canonical_member(j, i))
            } else {
                None
            }
        }),
{
    let of = j->Object_0;
    let name = of[i].0;
    lemma_plain_parts(j);
    let all = canonical_members(j);
    assert(once(all));
    lemma_said(j, all);
    let left = said(j, all);
    lemma_sorted_has(left);
    lemma_by_name(left);
    lemma_in_order_once(by_name(left));
    lemma_found(by_name(left), name);
    let one = (name, canonical_member(j, i));
    assert(all[i] == one);
    assert(all.contains(one));
    if !is_said(j, one) {
        if member(by_name(left), name) is Some {
            let v = member(by_name(left), name)->0;
            assert(by_name(left).contains((name, v)));
            assert(left.contains((name, v)));
            let k = choose|k: int| 0 <= k < all.len() && all[k] == (name, v);
            assert(all[k].0 == all[i].0);
        }
    } else {
        assert(left.contains(one));
        assert(by_name(left).contains(one));
    }
}

/// A key that an object has not is in no canonical form of it.
pub proof fn lemma_not_kept(j: Json, name: Text)
    requires
        is_plain(j),
        get(j, name) is None,
    ensures
        get(canonical(j), name) is None,
{
    if j is Object {
        let of = j->Object_0;
        lemma_plain_parts(j);
        let all = canonical_members(j);
        assert(once(all));
        lemma_said(j, all);
        let left = said(j, all);
        lemma_sorted_has(left);
        lemma_by_name(left);
        lemma_in_order_once(by_name(left));
        lemma_found(by_name(left), name);
        lemma_member(of, name);
        if member(by_name(left), name) is Some {
            let v = member(by_name(left), name)->0;
            assert(by_name(left).contains((name, v)));
            assert(left.contains((name, v)));
            let k = choose|k: int| 0 <= k < all.len() && all[k] == (name, v);
            assert(of[k].0 == name);
        }
    }
}

/// Whether an object says this word under a key.
pub open spec fn says(j: Json, name: Text, word: Text) -> bool {
    get(j, name) == Some(str(word))
}

/// The keys that tell what an object is are in its canonical form, and the
/// words under them are the same.
proof fn lemma_told(j: Json, name: Text)
    requires
        is_plain(j),
        tells(name),
    ensures
        has_key(canonical(j), name) == has_key(j, name),
        forall|word: Text| #[trigger] says(canonical(j), name, word) == says(j, name, word),
        (get(canonical(j), name) matches Some(Json::Str(_))) == (get(j, name) matches Some(
            Json::Str(_),
        )),
{
    lemma_tells(j, name);
    if get(j, name) is None {
        lemma_not_kept(j, name);
    } else {
        let of = j->Object_0;
        lemma_member(of, name);
        lemma_plain_parts(j);
        let i = choose|i: int|
            0 <= i < of.len() && (#[trigger] of[i]).0 == name && of[i].1 == get(j, name)->0;
        lemma_kept(j, i);
        assert(canonical_member(j, i) == canonical(of[i].1));
    }
}

/// So a canonical form has the defaults that the object has, and the same
/// members hold constants.
pub proof fn lemma_same_defaults(j: Json, name: Text)
    requires
        is_plain(j),
    ensures
        default_of(canonical(j), name) == default_of(j, name),
        holds_a_constant(canonical(j), name) == holds_a_constant(j, name),
{
    reveal(tells);
    let c = canonical(j);
    lemma_told(j, "node"@);
    lemma_told(j, "call"@);
    lemma_told(j, "test"@);
    lemma_told(j, "op"@);
    lemma_told(j, "present"@);
    lemma_told(j, "agg"@);
    lemma_told(j, "box"@);
    lemma_told(j, "by"@);
    lemma_told(j, "input"@);
    lemma_told(j, "name"@);
    lemma_told(j, "schedule"@);
    lemma_told(j, "stream"@);
    lemma_told(j, "lookback"@);
    lemma_told(j, "open"@);
    lemma_told(j, "within"@);
    assert forall|kind: Text| is_node(c, kind) == is_node(j, kind) by {
        assert(says(c, "node"@, kind) == says(j, "node"@, kind));
    }
    assert forall|kind: Text| is_call(c, kind) == is_call(j, kind) by {
        assert(says(c, "call"@, kind) == says(j, "call"@, kind));
    }
    assert(says(c, "agg"@, "list"@) == says(j, "agg"@, "list"@));
    assert(says(c, "agg"@, "set"@) == says(j, "agg"@, "set"@));
    if let Some(Json::Str(op)) = get(j, "op"@) {
        assert(says(c, "op"@, op) == says(j, "op"@, op));
    }
    assert(needs_case(c) == needs_case(j));
}

/// Ordered once, ordered for good.
pub proof fn lemma_ordered_still(j: Json)
    requires
        is_plain(j),
    ensures
        ordered_json(ordered_json(j)) == ordered_json(j),
        is_plain(ordered_json(j)),
        is_finite(j) ==> is_finite(ordered_json(j)),
    decreases j,
{
    reveal(is_plain);
    reveal(is_finite);
    let o = ordered_json(j);
    match j {
        Json::List(of) => {
            assert forall|i: int| 0 <= i < of.len() implies ordered_json(#[trigger] of[i])
                == ordered_json(ordered_json(of[i])) && is_plain(ordered_json(of[i])) && (is_finite(
                of[i],
            ) ==> is_finite(ordered_json(of[i]))) by {
                lemma_ordered_still(of[i]);
            }
            assert(ordered_items(o) =~= ordered_items(j));
        },
        Json::Object(of) => {
            let all = ordered_members(j);
            assert forall|i: int| 0 <= i < of.len() implies ordered_json((#[trigger] all[i]).1)
                == all[i].1 && is_plain(all[i].1) && (is_finite(of[i].1) ==> is_finite(
                all[i].1,
            )) by {
                lemma_ordered_still(of[i].1);
            }
            assert forall|i: int, k: int| 0 <= i < k < all.len() implies (#[trigger] all[i]).0 != (
            #[trigger] all[k]).0 by {
                assert(of[i].0 != of[k].0);
            }
            let sorted = by_name(all);
            lemma_by_name(all);
            lemma_sorted_has(all);
            assert forall|i: int| 0 <= i < sorted.len() implies ordered_json(
                (#[trigger] sorted[i]).1,
            ) == sorted[i].1 && is_plain(sorted[i].1) && (is_finite(j) ==> is_finite(
                sorted[i].1,
            )) by {
                assert(sorted.contains(sorted[i]));
                let q = choose|q: int| 0 <= q < all.len() && all[q] == sorted[i];
            }
            assert(ordered_members(o) =~= sorted);
            lemma_still(sorted);
            lemma_in_order_once(sorted);
        },
        _ => {},
    }
}

/// The members of an object whose keys are names, in the canonical form for
/// good.
proof fn lemma_named_still(v: Json)
    requires
        is_plain(v),
        v is Object,
    ensures
        ({
            let o = Json::Object(by_name(named_members(v)));
            named_members(o) == by_name(named_members(v)) && by_name(named_members(o)) == by_name(
                named_members(v),
            ) && is_plain(o) && (is_finite(v) ==> is_finite(o))
        }),
    decreases v, 0nat,
{
    let of = v->Object_0;
    let all = named_members(v);
    lemma_plain_parts(v);
    reveal(is_finite);
    assert forall|i: int| 0 <= i < all.len() implies canonical((#[trigger] all[i]).1) == all[i].1
        && is_plain(all[i].1) && (is_finite(of[i].1) ==> is_finite(all[i].1)) by {
        lemma_canonical_still(of[i].1);
    }
    assert(once(all));
    let sorted = by_name(all);
    lemma_by_name(all);
    lemma_sorted_has(all);
    assert forall|i: int| 0 <= i < sorted.len() implies canonical((#[trigger] sorted[i]).1)
        == sorted[i].1 && is_plain(sorted[i].1) && (is_finite(v) ==> is_finite(sorted[i].1)) by {
        assert(sorted.contains(sorted[i]));
        let q = choose|q: int| 0 <= q < all.len() && all[q] == sorted[i];
    }
    assert(named_members(Json::Object(sorted)) =~= sorted);
    lemma_still(sorted);
    lemma_in_order_once(sorted);
    reveal(is_plain);
}

/// "`canonical` of a canonical form is itself" (theorem M4), and is plain.
pub proof fn lemma_canonical_still(j: Json)
    requires
        is_plain(j),
    ensures
        canonical(canonical(j)) == canonical(j),
        is_plain(canonical(j)),
        is_finite(j) ==> is_finite(canonical(j)),
    decreases j, 1nat,
{
    lemma_plain_parts(j);
    reveal(is_finite);
    let c = canonical(j);
    match j {
        Json::List(of) => {
            assert forall|i: int| 0 <= i < of.len() implies canonical(#[trigger] of[i])
                == canonical(canonical(of[i])) && is_plain(canonical(of[i])) && (is_finite(of[i])
                ==> is_finite(canonical(of[i]))) by {
                lemma_canonical_still(of[i]);
            }
            assert(canonical_items(c) =~= canonical_items(j));
            reveal(is_plain);
        },
        Json::Object(of) => {
            let all = canonical_members(j);
            assert(once(all));
            let left = said(j, all);
            lemma_said(j, all);
            let sorted = by_name(left);
            lemma_by_name(left);
            lemma_sorted_has(left);
            lemma_still(sorted);
            lemma_in_order_once(sorted);
            assert forall|i: int| 0 <= i < sorted.len() implies canonical_member(c, i) == (
            #[trigger] sorted[i]).1 && is_plain(sorted[i].1) && is_said(c, sorted[i]) && (is_finite(
                j,
            ) ==> is_finite(sorted[i].1)) by {
                assert(sorted.contains(sorted[i]));
                assert(left.contains(sorted[i]));
                let q = choose|q: int| 0 <= q < all.len() && all[q] == sorted[i];
                let (name, v) = of[q];
                assert(sorted[i] == (name, canonical_member(j, q)));
                lemma_same_defaults(j, name);
                if holds_a_constant(j, name) {
                    lemma_ordered_still(v);
                } else if holds_names(name) && v is Object {
                    lemma_named_still(v);
                } else {
                    lemma_canonical_still(v);
                }
            }
            assert(canonical_members(c) =~= sorted);
            lemma_said(c, sorted);
            reveal(is_plain);
        },
        _ => {
            reveal(is_plain);
        },
    }
}

} // verus!
