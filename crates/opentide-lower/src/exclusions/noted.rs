//! What a value says when the notes on its parts change: the places, and the names of
//! what they were written by (`at`, `via`). The canonical form of a module leaves them
//! out, so it stays as it was.
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::{
    by_name, canonical, canonical_member, canonical_members, default_of, get, has_key,
    holds_a_constant, holds_names, is_said, member, named_members, ordered_json, said,
    says_nothing,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::Json;
use vstd::prelude::*;

/// The names of keys, letter by letter.
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

verus! {

/// The members of an object that say something: all but the notes.
pub open spec fn bare(of: Seq<(Seq<char>, Json)>) -> Seq<(Seq<char>, Json)>
    decreases of.len(),
{
    if of.len() == 0 {
        of
    } else if says_nothing(of.last().0) {
        bare(of.drop_last())
    } else {
        bare(of.drop_last()).push(of.last())
    }
}

/// Whether what is under this key is kept as it is, for its own keys are names or it
/// is data.
pub open spec fn is_kept(name: Seq<char>) -> bool {
    holds_names(name) || name == "const"@ || name == "example"@ || name == "empty"@
}

/// Whether two values under one key say the same.
pub open spec fn value_says(name: Seq<char>, a: Json, b: Json) -> bool {
    a == b || (!is_kept(name) && canonical(a) == canonical(b))
}

/// Whether the members of two objects say the same.
pub open spec fn members_say(a: Seq<(Seq<char>, Json)>, b: Seq<(Seq<char>, Json)>) -> bool {
    let (x, y) = (bare(a), bare(b));
    &&& x.len() == y.len()
    &&& forall|i: int|
        0 <= i < x.len() ==> (#[trigger] x[i]).0 == y[i].0 && value_says(x[i].0, x[i].1, y[i].1)
}

/// The canonical form of what is under a name.
spec fn form_under(j: Json, name: Seq<char>, v: Json) -> Json {
    if holds_a_constant(j, name) {
        ordered_json(v)
    } else if holds_names(name) && v is Object {
        Json::Object(by_name(named_members(v)))
    } else {
        canonical(v)
    }
}

/// The members of the canonical form of `j`, of those in `of`.
spec fn forms(j: Json, of: Seq<(Seq<char>, Json)>) -> Seq<(Seq<char>, Json)>
    decreases of.len(),
{
    if of.len() == 0 {
        of
    } else {
        let one = (of.last().0, form_under(j, of.last().0, of.last().1));
        if is_said(j, one) {
            forms(j, of.drop_last()).push(one)
        } else {
            forms(j, of.drop_last())
        }
    }
}

/// They are what the canonical form has.
proof fn lemma_forms(j: Json, n: nat)
    requires
        j is Object,
        n <= j->Object_0.len(),
    ensures
        said(j, canonical_members(j).take(n as int)) == forms(j, j->Object_0.take(n as int)),
    decreases n,
{
    reveal_with_fuel(canonical_members, 1);
    reveal_with_fuel(canonical_member, 1);
    let of = j->Object_0;
    let all = canonical_members(j);
    if n > 0 {
        lemma_forms(j, (n - 1) as nat);
        assert(all.take(n as int).drop_last() =~= all.take(n - 1));
        assert(of.take(n as int).drop_last() =~= of.take(n - 1));
        assert(all[n - 1] == (of[n - 1].0, form_under(j, of[n - 1].0, of[n - 1].1)));
    }
}

/// The notes are not among them.
proof fn lemma_bare_forms(j: Json, of: Seq<(Seq<char>, Json)>)
    ensures
        forms(j, of) == forms(j, bare(of)),
    decreases of.len(),
{
    if of.len() > 0 {
        lemma_bare_forms(j, of.drop_last());
        if !says_nothing(of.last().0) {
            assert(bare(of).drop_last() =~= bare(of.drop_last()));
        }
    }
}

/// Nor is a note what a member that says something is.
pub proof fn lemma_bare_member(of: Seq<(Seq<char>, Json)>, name: Seq<char>)
    requires
        !says_nothing(name),
    ensures
        member(bare(of), name) == member(of, name),
    decreases of.len(),
{
    if of.len() > 0 {
        lemma_bare_member(of.drop_last(), name);
        if !says_nothing(of.last().0) {
            assert(bare(of).drop_last() =~= bare(of.drop_last()));
        }
    }
}

/// A text has only itself for its canonical form.
proof fn lemma_text_form(a: Json, b: Json)
    requires
        canonical(a) == canonical(b),
    ensures
        a is Str || b is Str ==> a == b,
{
    reveal_with_fuel(canonical, 1);
}

/// What is under a name says the same in both.
proof fn lemma_member_says(a: Seq<(Seq<char>, Json)>, b: Seq<(Seq<char>, Json)>, name: Seq<char>)
    requires
        a.len() == b.len(),
        forall|i: int|
            0 <= i < a.len() ==> (#[trigger] a[i]).0 == b[i].0 && value_says(
                a[i].0,
                a[i].1,
                b[i].1,
            ),
    ensures
        match (member(a, name), member(b, name)) {
            (Some(x), Some(y)) => value_says(name, x, y),
            (None, None) => true,
            _ => false,
        },
    decreases a.len(),
{
    if a.len() > 0 {
        assert(a.last() == a[a.len() - 1] && b.last() == b[a.len() - 1]);
        assert forall|i: int| 0 <= i < a.len() - 1 implies (#[trigger] a.drop_last()[i]).0
            == b.drop_last()[i].0 && value_says(
            a.drop_last()[i].0,
            a.drop_last()[i].1,
            b.drop_last()[i].1,
        ) by {
            assert(a.drop_last()[i] == a[i]);
        }
        lemma_member_says(a.drop_last(), b.drop_last(), name);
    }
}

/// What is under a name of one object says what is under it in the other.
pub proof fn lemma_get_says(a: Seq<(Seq<char>, Json)>, b: Seq<(Seq<char>, Json)>, name: Seq<char>)
    requires
        members_say(a, b),
        !says_nothing(name),
    ensures
        match (get(Json::Object(a), name), get(Json::Object(b), name)) {
            (Some(x), Some(y)) => value_says(name, x, y),
            (None, None) => true,
            _ => false,
        },
{
    lemma_member_says(bare(a), bare(b), name);
    lemma_bare_member(a, name);
    lemma_bare_member(b, name);
}

/// Whether two objects are of one kind, as far as their defaults ask.
spec fn of_one_kind(x: Json, y: Json) -> bool {
    forall|name: Seq<char>|
        !says_nothing(name) ==> (has_key(x, name) == #[trigger] has_key(y, name)) && (get(
            x,
            name,
        ) matches Some(Json::Str(_)) ==> get(x, name) == get(y, name)) && (get(
            y,
            name,
        ) matches Some(Json::Str(_)) ==> get(x, name) == get(y, name))
}

/// Then they have the same defaults.
#[verifier::rlimit(40)]
proof fn lemma_defaults(x: Json, y: Json, name: Seq<char>)
    requires
        of_one_kind(x, y),
    ensures
        default_of(x, name) == default_of(y, name),
        holds_a_constant(x, name) == holds_a_constant(y, name),
{
    letters!["at" "via" "written" "reason" "node" "call" "test" "op" "present" "agg" "box" "by" "input" "name" "within" "schedule" "stream" "lookback" "open"];
    assert(has_key(x, "node"@) == has_key(y, "node"@));
    assert(has_key(x, "call"@) == has_key(y, "call"@));
    assert(has_key(x, "test"@) == has_key(y, "test"@));
    assert(has_key(x, "op"@) == has_key(y, "op"@));
    assert(has_key(x, "present"@) == has_key(y, "present"@));
    assert(has_key(x, "agg"@) == has_key(y, "agg"@));
    assert(has_key(x, "box"@) == has_key(y, "box"@));
    assert(has_key(x, "by"@) == has_key(y, "by"@));
    assert(has_key(x, "input"@) == has_key(y, "input"@));
    assert(has_key(x, "name"@) == has_key(y, "name"@));
    assert(has_key(x, "within"@) == has_key(y, "within"@));
    assert(has_key(x, "schedule"@) == has_key(y, "schedule"@));
    assert(has_key(x, "stream"@) == has_key(y, "stream"@));
    assert(has_key(x, "lookback"@) == has_key(y, "lookback"@));
    assert(has_key(x, "open"@) == has_key(y, "open"@));
}

/// Members that say the same have the same forms.
proof fn lemma_forms_say(x: Json, y: Json, a: Seq<(Seq<char>, Json)>, b: Seq<(Seq<char>, Json)>)
    requires
        of_one_kind(x, y),
        a.len() == b.len(),
        forall|i: int|
            0 <= i < a.len() ==> (#[trigger] a[i]).0 == b[i].0 && value_says(
                a[i].0,
                a[i].1,
                b[i].1,
            ),
    ensures
        forms(x, a) == forms(y, b),
    decreases a.len(),
{
    if a.len() > 0 {
        assert(a.last() == a[a.len() - 1] && b.last() == b[a.len() - 1]);
        assert forall|i: int| 0 <= i < a.len() - 1 implies (#[trigger] a.drop_last()[i]).0
            == b.drop_last()[i].0 && value_says(
            a.drop_last()[i].0,
            a.drop_last()[i].1,
            b.drop_last()[i].1,
        ) by {
            assert(a.drop_last()[i] == a[i]);
        }
        lemma_forms_say(x, y, a.drop_last(), b.drop_last());
        lemma_defaults(x, y, a.last().0);
    }
}

/// Objects whose members say the same, whatever their notes, have one canonical form.
pub proof fn lemma_one_object(a: Seq<(Seq<char>, Json)>, b: Seq<(Seq<char>, Json)>)
    requires
        members_say(a, b),
    ensures
        canonical(Json::Object(a)) == canonical(Json::Object(b)),
{
    reveal_with_fuel(canonical, 1);
    let (x, y) = (Json::Object(a), Json::Object(b));
    assert(of_one_kind(x, y)) by {
        assert forall|name: Seq<char>| !says_nothing(name) implies (has_key(x, name)
            == #[trigger] has_key(y, name)) && (get(x, name) matches Some(Json::Str(_)) ==> get(
            x,
            name,
        ) == get(y, name)) && (get(y, name) matches Some(Json::Str(_)) ==> get(x, name) == get(
            y,
            name,
        )) by {
            lemma_get_says(a, b, name);
            if let (Some(v), Some(u)) = (get(x, name), get(y, name)) {
                if v != u {
                    lemma_text_form(v, u);
                }
            }
        }
    }
    lemma_forms(x, a.len());
    lemma_forms(y, b.len());
    assert(canonical_members(x).take(a.len() as int) =~= canonical_members(x));
    assert(canonical_members(y).take(b.len() as int) =~= canonical_members(y));
    assert(a.take(a.len() as int) =~= a);
    assert(b.take(b.len() as int) =~= b);
    lemma_bare_forms(x, a);
    lemma_bare_forms(y, b);
    lemma_forms_say(x, y, bare(a), bare(b));
}

/// Lists whose items have one canonical form have one.
pub proof fn lemma_one_list(a: Seq<Json>, b: Seq<Json>)
    requires
        a.len() == b.len(),
        forall|i: int| 0 <= i < a.len() ==> canonical(#[trigger] a[i]) == canonical(b[i]),
    ensures
        canonical(Json::List(a)) == canonical(Json::List(b)),
{
    reveal_with_fuel(canonical, 1);
    reveal_with_fuel(opentide_semantics::canonical::canonical_items, 1);
    assert(canonical(Json::List(a))->List_0 =~= canonical(Json::List(b))->List_0);
}

/// No members say what none say.
pub proof fn lemma_nothing()
    ensures
        members_say(Seq::empty(), Seq::empty()),
{
}

/// A note more, in the second.
pub proof fn lemma_note(
    a: Seq<(Seq<char>, Json)>,
    b: Seq<(Seq<char>, Json)>,
    note: (Seq<char>, Json),
)
    requires
        members_say(a, b),
        says_nothing(note.0),
    ensures
        members_say(a, b.push(note)),
{
    assert(b.push(note).drop_last() =~= b);
}

/// A note more, in the first.
pub proof fn lemma_note_gone(
    a: Seq<(Seq<char>, Json)>,
    b: Seq<(Seq<char>, Json)>,
    note: (Seq<char>, Json),
)
    requires
        members_say(a, b),
    ensures
        says_nothing(note.0) ==> members_say(a.push(note), b),
{
    assert(a.push(note).drop_last() =~= a);
}

/// A member more in both that says the same.
pub proof fn lemma_said(
    a: Seq<(Seq<char>, Json)>,
    b: Seq<(Seq<char>, Json)>,
    name: Seq<char>,
    x: Json,
    y: Json,
)
    requires
        members_say(a, b),
        value_says(name, x, y),
    ensures
        members_say(a.push((name, x)), b.push((name, y))),
{
    assert(a.push((name, x)).drop_last() =~= a);
    assert(b.push((name, y)).drop_last() =~= b);
}

} // verus!
