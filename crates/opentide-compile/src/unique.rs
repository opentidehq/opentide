//! Lists of strings without a repeat, kept in the order they were first seen
//! (#2655, #2656; `.agents/skills/verus/SKILL.md`): what the tag and
//! technique lists are built with.
//!
//! Proved with Verus: `push_unique` adds an item when the list lacks it
//! and does nothing else, so a list built by it from a source is
//! `first_seen(source)`, which holds no item twice, holds every item of the
//! source, and holds nothing else.

use vstd::prelude::*;

/// Whether `list` holds a string of `text`.
#[verus_spec(r => ensures r == texts(list@).contains(text@))]
pub fn contains_text(list: &[String], text: &String) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= list@.len(),
            forall|j: int| 0 <= j < i ==> (#[trigger] list@[j])@ != text@,
        decreases list.len() - i,
    ))]
    while i < list.len() {
        if list[i] == *text {
            proof! {
                assert(texts(list@)[i as int] == text@);
            }
            return true;
        }
        i += 1;
    }
    proof! {
        assert forall|j: int| 0 <= j < list@.len() implies texts(list@)[j] != text@ by {
            assert(texts(list@)[j] == list@[j]@);
        }
    }
    false
}

/// `item` added to the end of `list` unless it is there already.
#[verus_spec(
    ensures
        texts(final(list)@) == if texts(old(list)@).contains(item@) {
            texts(old(list)@)
        } else {
            texts(old(list)@).push(item@)
        },
        final(list)@.len() <= old(list)@.len() + 1,
        forall|i: int| 0 <= i < old(list)@.len() ==> final(list)@[i] == old(list)@[i],
        final(list)@.len() > old(list)@.len() ==> final(list)@.last() == item,
)]
pub fn push_unique(list: &mut Vec<String>, item: String) {
    let present = contains_text(list, &item);
    if !present {
        proof_decl! { let ghost old_list = list@; }
        list.push(item);
        proof! {
            assert(texts(list@) =~= texts(old_list).push(item@));
        }
    }
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

/// The characters of each string of `list`.
pub open spec fn texts(list: Seq<String>) -> Seq<Seq<char>> {
    list.map_values(|s: String| s@)
}

/// `source` without its repeats: each item once, at its first place.
pub open spec fn first_seen(source: Seq<Seq<char>>) -> Seq<Seq<char>>
    decreases source.len(),
{
    if source.len() == 0 {
        Seq::empty()
    } else {
        let before = first_seen(source.drop_last());
        if before.contains(source.last()) {
            before
        } else {
            before.push(source.last())
        }
    }
}

/// No item of `list` twice.
pub open spec fn distinct(list: Seq<Seq<char>>) -> bool {
    forall|i: int, j: int| 0 <= i < j < list.len() ==> (#[trigger] list[i]) != (#[trigger] list[j])
}

/// `first_seen` holds nothing twice.
pub proof fn lemma_first_seen_distinct(source: Seq<Seq<char>>)
    ensures
        distinct(first_seen(source)),
    decreases source.len(),
{
    if source.len() > 0 {
        let before = first_seen(source.drop_last());
        lemma_first_seen_distinct(source.drop_last());
        if !before.contains(source.last()) {
            let after = before.push(source.last());
            assert forall|i: int, j: int| 0 <= i < j < after.len() implies (#[trigger] after[i])
                != (#[trigger] after[j]) by {
                if j < before.len() {
                    assert(after[i] == before[i] && after[j] == before[j]);
                } else {
                    assert(after[i] == before[i]);
                    assert(before.contains(before[i]));
                }
            }
        }
    }
}

/// A list one item longer holds what it held and the item.
pub proof fn lemma_contains_push(list: Seq<Seq<char>>, item: Seq<char>, x: Seq<char>)
    ensures
        list.push(item).contains(x) == (list.contains(x) || x == item),
{
    if list.contains(x) {
        let i = choose|i: int| 0 <= i < list.len() && list[i] == x;
        assert(list.push(item)[i] == list[i]);
    }
    if x == item {
        assert(list.push(item)[list.len() as int] == item);
    }
    if list.push(item).contains(x) && !list.contains(x) {
        let i = choose|i: int| 0 <= i < list.push(item).len() && list.push(item)[i] == x;
        if i < list.len() {
            assert(list.push(item)[i] == list[i]);
        }
    }
}

/// `first_seen` of one item more: the item joins unless it is held.
pub proof fn lemma_first_seen_push(source: Seq<Seq<char>>, item: Seq<char>)
    ensures
        first_seen(source.push(item)) == if first_seen(source).contains(item) {
            first_seen(source)
        } else {
            first_seen(source).push(item)
        },
{
    assert(source.push(item).drop_last() =~= source);
    assert(source.push(item).last() == item);
}

/// `first_seen` holds exactly the items of the source.
pub proof fn lemma_first_seen_members(source: Seq<Seq<char>>, x: Seq<char>)
    ensures
        first_seen(source).contains(x) == source.contains(x),
    decreases source.len(),
{
    if source.len() > 0 {
        let init = source.drop_last();
        let before = first_seen(init);
        let last = source.last();
        lemma_first_seen_members(init, x);
        assert(source =~= init.push(last));
        lemma_contains_push(init, last, x);
        if before.contains(last) {
            lemma_first_seen_members(init, last);
        } else {
            lemma_contains_push(before, last, x);
        }
    }
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn an_item_is_added_once_in_the_order_seen() {
        let mut list = Vec::new();
        for item in ["b", "a", "b", "c", "a"] {
            push_unique(&mut list, item.to_owned());
        }
        assert_eq!(list, ["b", "a", "c"]);
        assert!(contains_text(&list, &"a".to_owned()));
        assert!(!contains_text(&list, &"d".to_owned()));
    }
}
