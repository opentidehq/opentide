//! A HarfangLab `sigma` block's selections grouped into its Sigma detection (#4204,
//! harfanglab-1.0 1.14; `.agents/skills/verus/SKILL.md`).
//!
//! Each selection entry is a `(name, group, key)`: its `name`, its OR `group` when it has one,
//! and its map key `field|modifier|…`. The entries of one `name` and one `group` (or no group)
//! are one *class*: one map of the detection. [`group_selections`] gives each entry its class,
//! and each class the entry it first appears at, in order of first appearance; and names the
//! first two entries of one class with one key, which a map can hold only once
//! (`sigma_duplicate_key`): deploy refuses such a block, and the document
//! ([`super::sigma`]) writes both, so that the engine reports the second.
//!
//! Proved with Verus, for every list of entries:
//!
//! - every entry is in exactly one class (`of[k]`), and it is the class of its name and group;
//! - two classes are never the same name and group, and each is named by the first entry of
//!   it, so the classes are in the order their names and groups first appear;
//! - `repeat` is `None` exactly when no class holds one key twice, and `Some((i, j))` names two
//!   such entries, `i < j`: a duplicate is never silently lost.
//!
//! So a detection written from it, class by class with each class's entries in order, holds
//! every entry once and nothing else. The writer ([`super::sigma`]) is trusted: it walks the
//! classes and, in each, the entries whose class it is.

use vstd::prelude::*;

/// A selection entry: what deploy groups it by and the key it writes.
#[verus_verify]
#[derive(Debug, Clone)]
pub struct Entry {
    /// The selection `name`.
    pub name: String,
    /// Whether it has a `group`.
    pub grouped: bool,
    /// The `group`, empty when it has none.
    pub group: String,
    /// The map key, `field|modifier|…`.
    pub key: String,
}

/// The selections' classes: each entry's class, each class's first entry, and a key a class
/// holds twice.
#[verus_verify]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Classes {
    /// The class of each entry, an index into `first`.
    pub of: Vec<usize>,
    /// The first entry of each class, in increasing order.
    pub first: Vec<usize>,
    /// The first entry that repeats a key of its class, after the entry it repeats.
    pub repeat: Option<(usize, usize)>,
}

/// Whether `a` and `b` are of one name and one group (or both of none).
#[verus_spec(r => ensures r == same_class(*a, *b))]
fn same_class_of(a: &Entry, b: &Entry) -> bool {
    a.name == b.name && a.grouped == b.grouped && a.group == b.group
}

/// The class among `first` whose first entry is of entry `k`'s name and group, or
/// `first.len()` when none is.
#[verus_spec(r =>
    requires
        k < entries@.len(),
        forall|c: int| 0 <= c < first@.len() ==> (#[trigger] first@[c]) < entries@.len(),
    ensures
        r <= first@.len(),
        r < first@.len() ==> same_class(entries@[first@[r as int] as int], entries@[k as int]),
        r == first@.len() ==> forall|h: int| 0 <= h < first@.len() ==> !same_class(entries@[(#[trigger] first@[h]) as int], entries@[k as int]),
)]
fn class_of(entries: &[Entry], first: &[usize], k: usize) -> usize {
    let mut g = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= g <= first@.len(),
            k < entries@.len(),
            forall|c: int| 0 <= c < first@.len() ==> (#[trigger] first@[c]) < entries@.len(),
            forall|h: int| 0 <= h < g ==> !same_class(entries@[(#[trigger] first@[h]) as int], entries@[k as int]),
        decreases first.len() - g,
    ))]
    while g < first.len() {
        if same_class_of(&entries[first[g]], &entries[k]) {
            return g;
        }
        g += 1;
    }
    g
}

/// The classes of `entries`, and the first two entries of one class with one key.
#[must_use]
#[verus_spec(r =>
    ensures
        grouped(entries@, r.of@, r.first@),
        r.repeat is None <==> no_duplicate(entries@),
        r.repeat matches Some((i, j)) ==> i < j < entries@.len() && same_key(entries@[i as int], entries@[j as int]),
)]
pub fn group_selections(entries: &[Entry]) -> Classes {
    let mut of: Vec<usize> = Vec::new();
    let mut first: Vec<usize> = Vec::new();
    let mut repeat: Option<(usize, usize)> = None;
    let mut k = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= k <= entries@.len(),
            of@.len() == k,
            grouped(entries@.take(k as int), of@, first@),
            repeat is None ==> no_duplicate(entries@.take(k as int)),
            repeat matches Some((i, j)) ==> i < j < k && same_key(entries@[i as int], entries@[j as int]),
        decreases entries.len() - k,
    ))]
    while k < entries.len() {
        proof_decl! { let ghost before = entries@.take(k as int); }
        // The class of entry `k`: the one whose first entry is of its name and group.
        let g = class_of(entries, &first, k);
        // A key entry `k` repeats in its class: the first is enough.
        let mut j = 0;
        proof_decl! { let ghost found = repeat; }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                found is Some ==> repeat == found,
                repeat is None ==> forall|i: int| 0 <= i < j ==> !same_key(#[trigger] entries@[i], entries@[k as int]),
                found is None ==> (repeat matches Some((a, b)) ==> a < k && b == k && same_key(entries@[a as int], entries@[k as int])),
                0 <= j <= k,
                k < entries@.len(),
                of@.len() == k,
                before == entries@.take(k as int),
                grouped(before, of@, first@),
                g <= first@.len(),
                g < first@.len() ==> same_class(entries@[first@[g as int] as int], entries@[k as int]),
                g == first@.len() ==> forall|h: int| 0 <= h < first@.len() ==> !same_class(entries@[(#[trigger] first@[h]) as int], entries@[k as int]),
            decreases k - j,
        ))]
        while j < k && repeat.is_none() {
            if of[j] == g && entries[j].key == entries[k].key {
                proof! {
                    assert(before[j as int] == entries@[j as int]);
                    assert(of@[j as int] < first@.len());
                    assert(first@[g as int] < before.len());
                    assert(before[first@[g as int] as int] == entries@[first@[g as int] as int]);
                    assert(same_class(before[j as int], before[first@[g as int] as int]));
                    lemma_same_class_trans(entries@[j as int], entries@[first@[g as int] as int], entries@[k as int]);
                }
                repeat = Some((j, k));
            } else {
                proof! {
                    assert(before[j as int] == entries@[j as int]);
                    if same_key(entries@[j as int], entries@[k as int]) {
                        // Entry `j` is of `k`'s class, which is class `of[j]`: so `of[j] == g`.
                        let c = of@[j as int];
                        assert(same_class(before[j as int], before[first@[c as int] as int]));
                        assert(before[first@[c as int] as int] == entries@[first@[c as int] as int]);
                        lemma_same_class_trans(entries@[k as int], entries@[j as int], entries@[first@[c as int] as int]);
                        if g < first@.len() {
                            lemma_same_class_trans(entries@[first@[g as int] as int], entries@[k as int], entries@[first@[c as int] as int]);
                            lemma_classes_distinct(before, of@, first@, g as int, c as int);
                        }
                        assert(false);
                    }
                }
            }
            j += 1;
        }
        proof_decl! { let ghost old_of = of@; let ghost old_first = first@; }
        if g == first.len() {
            first.push(k);
        }
        of.push(g);
        proof! {
            assert(entries@.take(k + 1) =~= before.push(entries@[k as int]));
            lemma_grouped_push(before, old_of, old_first, entries@[k as int], g, k);
            if repeat is None {
                assert forall|i: int| 0 <= i < before.len() implies !same_key(#[trigger] before[i], entries@[k as int]) by {
                    assert(before[i] == entries@[i]);
                }
                lemma_no_duplicate_push(before, entries@[k as int]);
            }
        }
        k += 1;
    }
    proof! {
        assert(entries@.take(k as int) =~= entries@);
        if let Some((i, j)) = repeat {
            assert(!no_duplicate(entries@));
        }
    }
    Classes { of, first, repeat }
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

/// Two entries of one name and one group, or both of none.
pub open spec fn same_class(a: Entry, b: Entry) -> bool {
    a.name@ == b.name@ && a.grouped == b.grouped && a.group@ == b.group@
}

/// Two entries of one class with one key: one of them a map would lose.
pub open spec fn same_key(a: Entry, b: Entry) -> bool {
    same_class(a, b) && a.key@ == b.key@
}

/// No two entries of `entries` of one class with one key.
pub open spec fn no_duplicate(entries: Seq<Entry>) -> bool {
    forall|i: int, j: int|
        0 <= i < j < entries.len() ==> !same_key(#[trigger] entries[i], #[trigger] entries[j])
}

/// `of` and `first` are `entries`' classes: every entry is in one class, the class of its name
/// and group; no two classes are one name and group; each class's first entry is the first entry
/// of it, so the classes are in order of first appearance.
pub open spec fn grouped(entries: Seq<Entry>, of: Seq<usize>, first: Seq<usize>) -> bool {
    &&& of.len() == entries.len()
    &&& forall|k: int| 0 <= k < entries.len() ==> (#[trigger] of[k]) < first.len()
    &&& forall|k: int, c: int|
        0 <= k < entries.len() && 0 <= c < first.len() ==> ((#[trigger] of[k]) == c <==> same_class(
            entries[k],
            #[trigger] entries[first[c] as int],
        ))
    &&& forall|c: int|
        0 <= c < first.len() ==> (#[trigger] first[c]) < entries.len() && of[first[c] as int] == c
    &&& forall|c: int, k: int|
        #![trigger first[c], of[k]]
        0 <= c < first.len() && 0 <= k < first[c] ==> of[k] != c
    &&& forall|c: int, d: int|
        0 <= c < d < first.len() ==> (#[trigger] first[c]) < (#[trigger] first[d])
}

/// One class is a relation that is symmetric and transitive.
pub proof fn lemma_same_class_trans(a: Entry, b: Entry, c: Entry)
    ensures
        same_class(a, b) && same_class(b, c) ==> same_class(a, c),
        same_class(a, b) ==> same_class(b, a),
        same_class(a, a),
{
}

/// Two classes of `grouped` with first entries of one name and group are the same class.
pub proof fn lemma_classes_distinct(
    entries: Seq<Entry>,
    of: Seq<usize>,
    first: Seq<usize>,
    c: int,
    d: int,
)
    requires
        grouped(entries, of, first),
        0 <= c < first.len(),
        0 <= d < first.len(),
        same_class(entries[first[c] as int], entries[first[d] as int]),
    ensures
        c == d,
{
    let k = first[d] as int;
    assert(of[k] == d);
    lemma_same_class_trans(entries[k], entries[first[c] as int], entries[k]);
    assert(same_class(entries[k], entries[first[c] as int]));
    assert(of[k] == c);
}

/// One entry more, put in class `g`: the class it is of, or a new one when no class is.
pub proof fn lemma_grouped_push(
    entries: Seq<Entry>,
    of: Seq<usize>,
    first: Seq<usize>,
    e: Entry,
    g: usize,
    k: usize,
)
    requires
        grouped(entries, of, first),
        k == entries.len(),
        0 <= g <= first.len(),
        g < first.len() ==> same_class(entries[first[g as int] as int], e),
        g == first.len() ==> forall|h: int|
            0 <= h < first.len() ==> !same_class(entries[(#[trigger] first[h]) as int], e),
    ensures
        grouped(
            entries.push(e),
            of.push(g),
            if g == first.len() {
                first.push(k)
            } else {
                first
            },
        ),
{
    let es = entries.push(e);
    let os = of.push(g);
    let fs = if g == first.len() {
        first.push(k)
    } else {
        first
    };
    assert forall|j: int, c: int| 0 <= j < es.len() && 0 <= c < fs.len() implies ((#[trigger] os[j])
        == c <==> same_class(es[j], #[trigger] es[fs[c] as int])) by {
        if c < first.len() {
            assert(fs[c] == first[c]);
            assert(es[fs[c] as int] == entries[first[c] as int]);
            if j < k {
                assert(os[j] == of[j] && es[j] == entries[j]);
            } else {
                assert(es[j] == e && os[j] == g);
                if g < first.len() {
                    lemma_same_class_trans(
                        entries[first[g as int] as int],
                        e,
                        entries[first[g as int] as int],
                    );
                    if same_class(e, entries[first[c] as int]) {
                        lemma_same_class_trans(
                            entries[first[g as int] as int],
                            e,
                            entries[first[c] as int],
                        );
                        lemma_classes_distinct(entries, of, first, g as int, c);
                    }
                    if c == g as int {
                        lemma_same_class_trans(
                            entries[first[g as int] as int],
                            e,
                            entries[first[g as int] as int],
                        );
                    }
                } else {
                    if same_class(e, entries[first[c] as int]) {
                        lemma_same_class_trans(e, entries[first[c] as int], e);
                    }
                }
            }
        } else {
            // The new class, of `e` alone among the first `k` entries.
            if g < first.len() {
                assert(fs == first);
            }
            assert(g == first.len() && c == g as int && fs[c] == k);
            assert(es[k as int] == e);
            if j < k {
                assert(os[j] == of[j] && es[j] == entries[j]);
                assert(of[j] < first.len());
                let h = of[j] as int;
                assert(same_class(entries[j], entries[first[h] as int]));
                if same_class(entries[j], e) {
                    lemma_same_class_trans(entries[first[h] as int], entries[j], e);
                    lemma_same_class_trans(entries[j], entries[first[h] as int], entries[j]);
                    assert(!same_class(entries[first[h] as int], e));
                }
            } else {
                lemma_same_class_trans(e, e, e);
            }
        }
    }
    assert forall|j: int| 0 <= j < es.len() implies (#[trigger] os[j]) < fs.len() by {
        if j < k {
            assert(os[j] == of[j]);
        }
    }
    assert forall|c: int| 0 <= c < fs.len() implies (#[trigger] fs[c]) < es.len()
        && os[fs[c] as int] == c by {
        if c < first.len() {
            assert(fs[c] == first[c]);
            assert(os[first[c] as int] == of[first[c] as int]);
        }
    }
    assert forall|c: int, j: int|
        #![trigger fs[c], os[j]]
        0 <= c < fs.len() && 0 <= j < fs[c] implies os[j] != c by {
        if c < first.len() {
            assert(fs[c] == first[c]);
            assert(os[j] == of[j]);
        } else {
            assert(os[j] == of[j]);
        }
    }
    assert forall|c: int, d: int| 0 <= c < d < fs.len() implies (#[trigger] fs[c]) < (
    #[trigger] fs[d]) by {
        if d < first.len() {
            assert(fs[c] == first[c] && fs[d] == first[d]);
        } else {
            assert(fs[c] == first[c] && fs[d] == k);
        }
    }
}

/// One entry more with no key repeated in its class keeps the list free of duplicates.
pub proof fn lemma_no_duplicate_push(entries: Seq<Entry>, e: Entry)
    requires
        no_duplicate(entries),
        forall|i: int| 0 <= i < entries.len() ==> !same_key(#[trigger] entries[i], e),
    ensures
        no_duplicate(entries.push(e)),
{
    let es = entries.push(e);
    assert forall|i: int, j: int| 0 <= i < j < es.len() implies !same_key(
        #[trigger] es[i],
        #[trigger] es[j],
    ) by {
        assert(es[i] == entries[i]);
        if j < entries.len() {
            assert(es[j] == entries[j]);
        } else {
            assert(es[j] == e);
        }
    }
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;

    fn entry(name: &str, group: Option<&str>, key: &str) -> Entry {
        Entry {
            name: name.into(),
            grouped: group.is_some(),
            group: group.unwrap_or_default().into(),
            key: key.into(),
        }
    }

    /// Entries of one name and group are one class, named by the first of them, in order of
    /// first appearance; a name without a group and a name with one are separate classes, and
    /// an empty group differs from none.
    #[test]
    fn entries_are_grouped_by_name_and_group_in_order_of_first_appearance() {
        let entries = [
            entry("s", Some("a"), "Image"),
            entry("t", None, "User"),
            entry("s", Some("b"), "Image"),
            entry("s", Some("a"), "CommandLine"),
            entry("t", None, "Image"),
            entry("u", Some(""), "Image"),
            entry("u", None, "Image"),
        ];
        assert_eq!(
            group_selections(&entries),
            Classes {
                of: vec![0, 1, 2, 0, 1, 3, 4],
                first: vec![0, 1, 2, 5, 6],
                repeat: None,
            }
        );
        assert_eq!(
            group_selections(&[]),
            Classes {
                of: vec![],
                first: vec![],
                repeat: None,
            }
        );
    }

    /// One key twice in one class is named at its first repeat, and every entry still has its
    /// class; the same key in another group, another name, or with other modifiers is not a
    /// repeat.
    #[test]
    fn a_key_twice_in_one_class_is_named() {
        let entries = [
            entry("s", Some("a"), "Image"),
            entry("s", Some("b"), "Image"),
            entry("t", Some("a"), "Image"),
            entry("s", Some("a"), "Image|endswith"),
            entry("s", None, "Image"),
            entry("s", Some("b"), "Image"),
            entry("s", Some("a"), "Image"),
        ];
        let found = group_selections(&entries);
        assert_eq!(found.repeat, Some((1, 5)));
        assert_eq!(found.of, [0, 1, 2, 0, 3, 1, 0]);
        let found = group_selections(&entries[..5]);
        assert_eq!((found.first, found.repeat), (vec![0, 1, 2, 4], None));
        assert_eq!(
            group_selections(&[entry("s", None, "a"), entry("s", None, "a")]).repeat,
            Some((0, 1))
        );
    }
}
