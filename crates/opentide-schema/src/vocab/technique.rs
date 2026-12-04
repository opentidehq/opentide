//! ATT&CK technique ids as text, and what covers what (#2656,
//! `.agents/skills/verus/SKILL.md`): the one place a sub-technique's parent
//! is read and the one predicate that says a detection covers a technique,
//! used by `info coverage`, the catalog filter and the generated docs
//! alike, so that no two pages disagree on case or blanks.
//!
//! Proved with Verus over the text's characters:
//!
//! - [`parent`] is the id up to its first `.`, the whole id when it has none
//!   (`T1110.001` is `T1110`);
//! - [`covers_folded`] holds exactly when the technique is not empty and the
//!   candidate is it, or is it followed by `.` and anything: a parent covers
//!   its sub-techniques and a sub-technique covers nothing else.
//!
//! [`covers`] reads both sides as an id is meant (without surrounding
//! whitespace, in lower case) and asks [`covers_folded`]; the trimming and
//! the lower-casing are the standard library's, the one step outside the
//! proof.

use vstd::prelude::*;

use crate::chars::chars_of;

verus! {

/// The id up to its first `.`: `T1110.001` is `T1110`, an id without one is
/// its own parent.
pub open spec fn parent_spec(id: Seq<char>) -> Seq<char>
    decreases id.len(),
{
    if id.len() == 0 || id[0] == '.' {
        Seq::empty()
    } else {
        seq![id[0]] + parent_spec(id.skip(1))
    }
}

/// Whether `id` holds a `.`: it names a sub-technique.
pub open spec fn has_dot(id: Seq<char>) -> bool
    decreases id.len(),
{
    id.len() > 0 && (id[0] == '.' || has_dot(id.skip(1)))
}

/// `has_dot` is `contains`.
pub proof fn lemma_has_dot_contains(id: Seq<char>)
    ensures
        has_dot(id) == id.contains('.'),
    decreases id.len(),
{
    if id.len() > 0 {
        lemma_has_dot_contains(id.skip(1));
        if id[0] != '.' {
            if id.contains('.') {
                let j = choose|j: int| 0 <= j < id.len() && id[j] == '.';
                assert(id.skip(1)[j - 1] == '.');
            }
            if id.skip(1).contains('.') {
                let j = choose|j: int| 0 <= j < id.skip(1).len() && id.skip(1)[j] == '.';
                assert(id[j + 1] == '.');
            }
        } else {
            assert(id[0] == '.');
        }
    }
}

/// One character more, to the end: a `.` is held from then on; the parent
/// is unchanged once there is one, else it grows by the character until the
/// `.` itself.
proof fn lemma_push(id: Seq<char>, c: char)
    ensures
        has_dot(id.push(c)) == (has_dot(id) || c == '.'),
        parent_spec(id.push(c)) == if has_dot(id) {
            parent_spec(id)
        } else if c == '.' {
            id
        } else {
            id.push(c)
        },
    decreases id.len(),
{
    reveal_with_fuel(has_dot, 3);
    reveal_with_fuel(parent_spec, 3);
    if id.len() == 0 {
        assert(id.push(c).skip(1) =~= Seq::<char>::empty());
        assert(id.push(c)[0] == c);
        assert(id.push(c) =~= seq![c]);
    } else {
        let t = id.push(c);
        let rest = id.skip(1);
        assert(t.len() > 0);
        assert(t[0] == id[0]);
        assert(t.skip(1) =~= rest.push(c));
        lemma_push(rest, c);
        if id[0] == '.' {
            assert(has_dot(id));
            assert(has_dot(t));
            assert(parent_spec(id) =~= Seq::<char>::empty());
            assert(parent_spec(t) =~= Seq::<char>::empty());
        } else {
            assert(has_dot(t) == has_dot(rest.push(c)));
            assert(has_dot(id) == has_dot(rest));
            assert(parent_spec(t) == seq![id[0]] + parent_spec(rest.push(c)));
            assert(parent_spec(id) == seq![id[0]] + parent_spec(rest));
            assert(seq![id[0]] + rest =~= id);
            assert(seq![id[0]] + rest.push(c) =~= t);
            if !has_dot(rest) {
                lemma_no_dot_parent(rest);
                if c != '.' {
                    lemma_no_dot_parent(t);
                }
                if c == '.' {
                    lemma_no_dot_parent(id);
                }
            }
        }
    }
}

/// An id without a `.` is its own parent.
proof fn lemma_no_dot_parent(id: Seq<char>)
    requires
        !has_dot(id),
    ensures
        parent_spec(id) == id,
    decreases id.len(),
{
    if id.len() > 0 {
        lemma_no_dot_parent(id.skip(1));
        assert(id =~= seq![id[0]] + id.skip(1));
    }
}

/// The parent technique of `id` (`T1110.001` → `T1110`): the text before
/// the first `.`, all of it when there is none.
pub fn parent(id: &str) -> (r: String)
    ensures
        r@ == parent_spec(id@),
{
    let chars = chars_of(id);
    let mut out = String::new();
    let mut seen = false;
    let mut i = 0;
    while i < chars.len()
        invariant
            0 <= i <= chars@.len(),
            chars@ == id@,
            seen == has_dot(chars@.take(i as int)),
            out@ == parent_spec(chars@.take(i as int)),
        decreases chars.len() - i,
    {
        let c = chars[i];
        proof {
            let before = chars@.take(i as int);
            assert(chars@.take(i as int + 1) =~= before.push(c));
            lemma_push(before, c);
            if !has_dot(before) {
                lemma_no_dot_parent(before);
            }
        }
        if c == '.' {
            seen = true;
        }
        if !seen {
            out.push(c);
        }
        i += 1;
    }
    proof {
        assert(chars@.take(chars@.len() as int) =~= chars@);
    }
    out
}

/// Whether `id` names a sub-technique: it holds a `.`.
pub fn is_sub_technique(id: &str) -> (r: bool)
    ensures
        r == has_dot(id@),
{
    let chars = chars_of(id);
    let mut i = 0;
    while i < chars.len()
        invariant
            0 <= i <= chars@.len(),
            chars@ == id@,
            forall|j: int| 0 <= j < i ==> chars@[j] != '.',
        decreases chars.len() - i,
    {
        if chars[i] == '.' {
            proof {
                lemma_has_dot_prefix(chars@, i as int);
                assert(has_dot(id@));
            }
            return true;
        }
        i += 1;
    }
    proof {
        lemma_no_dot(chars@);
    }
    false
}

/// A `.` at `k` is held by the text.
proof fn lemma_has_dot_prefix(id: Seq<char>, k: int)
    requires
        0 <= k < id.len(),
        id[k] == '.',
    ensures
        has_dot(id),
    decreases k,
{
    if k > 0 && id[0] != '.' {
        lemma_has_dot_prefix(id.skip(1), k - 1);
    }
}

/// Text with no `.` in it holds none.
proof fn lemma_no_dot(id: Seq<char>)
    requires
        forall|j: int| 0 <= j < id.len() ==> id[j] != '.',
    ensures
        !has_dot(id),
    decreases id.len(),
{
    if id.len() > 0 {
        assert(id[0] != '.');
        assert forall|j: int| 0 <= j < id.skip(1).len() implies id.skip(1)[j] != '.' by {
            assert(id.skip(1)[j] == id[j + 1]);
        }
        lemma_no_dot(id.skip(1));
    }
}

/// `candidate` answers a query for `technique`, both as written without
/// blanks and in lower case: the technique is not empty, and the candidate
/// is it, or is it, a `.` and more.
pub open spec fn covers_spec(technique: Seq<char>, candidate: Seq<char>) -> bool {
    &&& technique.len() > 0
    &&& (candidate == technique || (candidate.len() > technique.len() && candidate.take(
        technique.len() as int,
    ) == technique && candidate[technique.len() as int] == '.'))
}

/// `covers_spec`, over text already read as an id is meant: a technique
/// that is not empty covers itself and its sub-techniques.
pub fn covers_folded(technique: &str, candidate: &str) -> (r: bool)
    ensures
        r == covers_spec(technique@, candidate@),
{
    let wanted = chars_of(technique);
    let found = chars_of(candidate);
    if wanted.is_empty() || found.len() < wanted.len() {
        proof {
            assert(!covers_spec(technique@, candidate@));
        }
        return false;
    }
    let mut i = 0;
    while i < wanted.len()
        invariant
            0 <= i <= wanted@.len(),
            wanted@.len() <= found@.len(),
            wanted@ == technique@,
            found@ == candidate@,
            forall|j: int| 0 <= j < i ==> wanted@[j] == found@[j],
        decreases wanted.len() - i,
    {
        if wanted[i] != found[i] {
            proof {
                assert(found@.take(wanted@.len() as int) != wanted@) by {
                    assert(found@.take(wanted@.len() as int)[i as int] == found@[i as int]);
                }
                assert(found@ != wanted@);
                assert(!covers_spec(technique@, candidate@));
            }
            return false;
        }
        i += 1;
    }
    proof {
        assert(found@.take(wanted@.len() as int) =~= wanted@);
    }
    if found.len() == wanted.len() {
        proof {
            assert(found@ =~= wanted@);
        }
        return true;
    }
    found[wanted.len()] == '.'
}

} // verus!

/// `text` as an id is meant: without surrounding whitespace, in lower case.
fn folded(text: &str) -> String {
    text.trim().to_lowercase()
}

/// Whether a detection of `candidate` answers a query for `requested`: the
/// same technique, or one of its sub-techniques (`T1059` covers
/// `t1059.001`), without regard to case or surrounding blanks; an empty
/// query covers nothing. The one predicate the coverage command, the catalog
/// filter and the generated docs share.
pub fn covers(requested: &str, candidate: &str) -> bool {
    covers_folded(&folded(requested), &folded(candidate))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_parent_covers_its_sub_techniques_and_nothing_else() {
        assert!(covers("T1059", "T1059"));
        assert!(covers("T1059", "t1059.001"));
        assert!(covers(" t1059 ", "T1059"));
        assert!(!covers("T1059.001", "T1059"));
        assert!(!covers("T105", "T1059"));
        assert!(!covers("T1059", "T10590"));
        assert!(!covers(" ", "T1059"));
        assert!(!covers("", ""));
    }

    #[test]
    fn the_parent_is_the_text_before_the_first_dot() {
        assert_eq!(parent("T1110.001"), "T1110");
        assert_eq!(parent("T1078"), "T1078");
        assert_eq!(parent(""), "");
        assert_eq!(parent("."), "");
        assert_eq!(parent("T1.2.3"), "T1");
        assert!(is_sub_technique("T1110.001"));
        assert!(!is_sub_technique("T1110"));
    }

    #[test]
    fn the_parent_is_what_split_reads() {
        for id in ["T1110.001", "T1078", "", ".x", "a.b.c", "é.é"] {
            assert_eq!(parent(id), id.split('.').next().unwrap_or(id), "{id:?}");
            assert_eq!(is_sub_technique(id), id.contains('.'), "{id:?}");
        }
    }
}
