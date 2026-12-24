//! The current-state ledger, `.opentide/states/sharing.jsonl`: one JSON
//! object per line, what was shared, keyed
//! by object, integration and target. A line that is not a JSON object is
//! kept where it is; a duplicate key keeps its last line. A skip or a
//! failure never writes it, and no secret goes in it.
//!
//! Proved with Verus (#2664, `.agents/skills/verus/SKILL.md`), over a `Vec`
//! of slots and the bytes of the file, with JSON and the file system at the
//! edge: `collapse` keeps every plain slot and, per key, only the last, is
//! idempotent and changes no lookup; `put` makes the record the key's last
//! slot and changes no other key's; `discard` removes the key's slots;
//! `get` is the last slot of the key; and what `save` writes, `load` reads
//! back line for line (`lemma_load_save`), a line that is not UTF-8
//! included. A normal build erases the specs and proofs.

use std::path::{Path, PathBuf};

use opentide_compile::json::{Json, Object};
use opentide_workspace::fs::{FileSystem as _, OsFs};
use vstd::prelude::*;

/// A record's key: the object's uuid, the integration and the target.
#[verus_verify]
#[derive(Clone, Debug)]
pub(crate) struct Key {
    /// The object's uuid.
    pub(crate) object_uuid: String,
    /// The integration (`misp`).
    pub(crate) integration: String,
    /// The target it was shared to.
    pub(crate) target: String,
}

#[verus_verify]
impl Key {
    /// Whether the two keys are the same key.
    #[verus_spec(r => ensures r == (self@ == other@))]
    pub(crate) fn same(&self, other: &Key) -> bool {
        self.object_uuid == other.object_uuid
            && self.integration == other.integration
            && self.target == other.target
    }
}

/// One line of the ledger.
#[verus_verify]
#[derive(Clone, Debug)]
pub(crate) enum Slot<V> {
    /// A record, under its key.
    Keyed(Key, V),
    /// Anything else, kept where it is.
    Plain(V),
}

/// Whether some slot of `slots` is under `key`.
#[verus_spec(r => ensures r == holds(slots@, key@))]
fn holds_key<V>(slots: &[Slot<V>], key: &Key) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= slots.len(),
            forall|j: int| 0 <= j < i ==> #[trigger] slots@[j].key() != Some(key@),
        decreases slots.len() - i,
    ))]
    while i < slots.len() {
        let same = match &slots[i] {
            Slot::Keyed(other, _) => other.same(key),
            Slot::Plain(_) => false,
        };
        if same {
            proof! {
                assert(slots@[i as int].key() == Some(key@));
            }
            return true;
        }
        i += 1;
    }
    false
}

/// The slots of `entries` with only the last one of each key, plain slots
/// all kept, in order (`collapse`). Idempotent, and no lookup changes.
#[verus_spec(out =>
    ensures
        out@ == collapsed(entries@),
        collapsed(out@) == out@,
        forall|k: KeyView| latest(out@, k) == latest(entries@, k),
)]
pub(crate) fn collapse_slots<V>(entries: Vec<Slot<V>>) -> Vec<Slot<V>> {
    proof_decl! { let ghost original = entries@; }
    let mut entries = entries;
    // The reverse of `collapsed` of the slots popped so far.
    let mut reversed: Vec<Slot<V>> = Vec::new();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            entries.len() <= original.len(),
            entries@ == original.take(entries.len() as int),
            reversed@.reverse() == collapsed(original.skip(entries.len() as int)),
            forall|k: KeyView|
                #[trigger] holds(reversed@, k) == holds(original.skip(entries.len() as int), k),
        decreases entries.len(),
    ))]
    while !entries.is_empty() {
        proof_decl! { let ghost before = entries@; }
        proof_decl! { let ghost m = entries.len() as int; }
        let Some(last) = entries.pop() else {
            proof! {
                assert(false);
            }
            return Vec::new();
        };
        proof_decl! { let ghost suffix = original.skip(m); }
        proof! {
            lemma_pop_suffix(original, before, m, last);
            assert(entries@ =~= original.take(m - 1));
        }
        let dropped = match &last {
            Slot::Keyed(key, _) => holds_key(reversed.as_slice(), key),
            Slot::Plain(_) => false,
        };
        proof! {
            // The slot in front of the suffix: `collapsed` keeps it unless a
            // later slot has its key.
            assert(original.skip(m - 1)[0] == last);
            assert(original.skip(m - 1).skip(1) =~= suffix);
            assert forall|k: KeyView|
                #[trigger] holds(original.skip(m - 1), k) == (last.key() == Some(k)
                    || holds(suffix, k)) by {
                lemma_holds_head(original.skip(m - 1), k);
            }
            if dropped {
                assert(collapsed(original.skip(m - 1)) == collapsed(suffix));
                let k0 = last.key()->Some_0;
                assert(holds(suffix, k0));
            } else {
                assert(collapsed(original.skip(m - 1)) == seq![last] + collapsed(suffix));
                assert(reversed@.push(last).reverse() =~= seq![last] + reversed@.reverse());
                assert forall|k: KeyView|
                    holds(reversed@.push(last), k) == holds(original.skip(m - 1), k) by {
                    lemma_push_holds(reversed@, last, k);
                }
            }
        }
        if !dropped {
            reversed.push(last);
        }
    }
    reversed.as_mut_slice().reverse();
    proof! {
        assert(original.skip(0) =~= original);
        lemma_collapsed_distinct(original);
        lemma_collapsed_of_distinct(collapsed(original));
        assert forall|k: KeyView| #[trigger] latest(reversed@, k) == latest(original, k) by {
            lemma_collapsed_latest(original, k);
        }
    }
    reversed
}

/// Takes the slots under `key` out of `entries`, in place; whether there were any.
#[verus_spec(found =>
    ensures
        final(entries)@ == without(old(entries)@, key@),
        found == holds(old(entries)@, key@),
)]
fn remove_key<V>(entries: &mut Vec<Slot<V>>, key: &Key) -> bool {
    proof_decl! { let ghost original = entries@; }
    let mut found = false;
    // The reverse of `without` of the slots popped so far.
    let mut reversed: Vec<Slot<V>> = Vec::new();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            entries.len() <= original.len(),
            entries@ == original.take(entries.len() as int),
            reversed@.reverse() == without(original.skip(entries.len() as int), key@),
            found == holds(original.skip(entries.len() as int), key@),
        decreases entries.len(),
    ))]
    while !entries.is_empty() {
        proof_decl! { let ghost before = entries@; }
        proof_decl! { let ghost m = entries.len() as int; }
        let Some(last) = entries.pop() else {
            proof! {
                assert(false);
            }
            return false;
        };
        proof_decl! { let ghost suffix = original.skip(m); }
        proof! {
            lemma_pop_suffix(original, before, m, last);
            assert(entries@ =~= original.take(m - 1));
            lemma_holds_cons(last, suffix, key@);
            assert(original.skip(m - 1)[0] == last);
            assert(original.skip(m - 1).skip(1) =~= suffix);
        }
        let matches = match &last {
            Slot::Keyed(other, _) => other.same(key),
            Slot::Plain(_) => false,
        };
        if matches {
            found = true;
            proof! {
                assert(without(original.skip(m - 1), key@) == without(suffix, key@));
            };
        } else {
            proof! {
                assert(without(original.skip(m - 1), key@) == seq![last] + without(suffix, key@));
                assert(reversed@.push(last).reverse() =~= seq![last] + reversed@.reverse());
            }
            reversed.push(last);
        }
    }
    reversed.as_mut_slice().reverse();
    proof! {
        assert(original.skip(0) =~= original);
    }
    *entries = reversed;
    found
}

/// The last slot under `key` (`get`).
#[verus_spec(r =>
    ensures
        match r {
            Some(slot) => latest(entries@, key@) == Some(*slot),
            None => latest(entries@, key@) is None,
        },
)]
pub(crate) fn latest_slot<'a, V>(entries: &'a [Slot<V>], key: &Key) -> Option<&'a Slot<V>> {
    let mut i = entries.len();
    proof! {
        assert(entries@.skip(entries.len() as int) =~= Seq::<Slot<V>>::empty());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= entries.len(),
            !holds(entries@.skip(i as int), key@),
        decreases i,
    ))]
    while i > 0 {
        i -= 1;
        proof! {
            lemma_holds_head(entries@.skip(i as int), key@);
            assert(entries@.skip(i as int).skip(1) =~= entries@.skip(i as int + 1));
        }
        let same = match &entries[i] {
            Slot::Keyed(other, _) => other.same(key),
            Slot::Plain(_) => false,
        };
        if same {
            proof! {
                assert(entries@[i as int].key() == Some(key@));
                lemma_latest_at(entries@, key@, i as int);
            }
            return Some(&entries[i]);
        }
    }
    proof! {
        assert(entries@.skip(0) =~= entries@);
        lemma_latest_holds(entries@, key@);
    }
    None
}

/// Replaces every slot under `key` with `value` as the last slot (`put`).
#[verus_spec(
    ensures
        final(entries)@ == without(old(entries)@, key@).push(Slot::Keyed(key, value)),
        latest(final(entries)@, key@) == Some(Slot::Keyed(key, value)),
        forall|k: KeyView| k != key@ ==> latest(final(entries)@, k) == latest(old(entries)@, k),
)]
pub(crate) fn put_slot<V>(entries: &mut Vec<Slot<V>>, key: Key, value: V) {
    proof_decl! { let ghost original = entries@; }
    remove_key(entries, &key);
    proof_decl! { let ghost removed = entries@; }
    entries.push(Slot::Keyed(key, value));
    proof! {
        let last = Slot::Keyed(key, value);
        assert(entries@ == removed.push(last));
        assert(removed.push(last).skip(removed.len() as int + 1) =~= Seq::<Slot<V>>::empty());
        assert(removed.push(last)[removed.len() as int] == last);
        lemma_latest_at(removed.push(last), key@, removed.len() as int);
        assert forall|k: KeyView| k != key@ implies #[trigger] latest(entries@, k) == latest(original, k) by {
            lemma_without_latest(original, key@, k);
            lemma_latest_push(removed, last, k);
        }
    };
}

/// Removes the slots under `key`; whether there were any (`discard`).
#[verus_spec(found =>
    ensures
        final(entries)@ == without(old(entries)@, key@),
        found == holds(old(entries)@, key@),
        latest(final(entries)@, key@) is None,
        forall|k: KeyView| k != key@ ==> latest(final(entries)@, k) == latest(old(entries)@, k),
)]
pub(crate) fn discard_slot<V>(entries: &mut Vec<Slot<V>>, key: &Key) -> bool {
    proof_decl! { let ghost original = entries@; }
    let found = remove_key(entries, key);
    proof! {
        lemma_without_latest(original, key@, key@);
        assert forall|k: KeyView| k != key@ implies #[trigger] latest(entries@, k) == latest(original, k) by {
            lemma_without_latest(original, key@, k);
        }
    }
    found
}

/// The lines of the bytes `b` as `load` reads them (`lines_spec`), each
/// without its line feed and its trailing carriage returns.
#[verus_spec(out => ensures viewed(out@) == lines_spec(b@, Seq::empty()), lines_ok(viewed(out@)))]
pub(crate) fn split_lines(b: &[u8]) -> Vec<Vec<u8>> {
    let mut out: Vec<Vec<u8>> = Vec::new();
    let mut cur: Vec<u8> = Vec::new();
    let mut i: usize = 0;
    proof! {
        lemma_lines_ok_of_lines(b@, Seq::empty());
        assert(b@.skip(0) =~= b@);
        assert(viewed(out@) =~= Seq::<Seq<u8>>::empty());
        assert(Seq::<Seq<u8>>::empty() + lines_spec(b@, cur@) =~= lines_spec(b@, cur@));
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= b.len(),
            lines_spec(b@, Seq::empty()) == viewed(out@) + lines_spec(b@.skip(i as int), cur@),
        decreases b.len() - i,
    ))]
    while i < b.len() {
        let byte = b[i];
        proof! {
            assert(b@.skip(i as int)[0] == byte);
            assert(b@.skip(i as int).skip(1) =~= b@.skip(i as int + 1));
        }
        if byte == 10 {
            trim_carriage_returns(&mut cur);
            proof_decl! { let ghost line = cur@; }
            proof_decl! { let ghost previous = out@; }
            out.push(cur);
            cur = Vec::new();
            proof! {
                lemma_viewed_push(previous, out@.last());
                assert(viewed(out@) == viewed(previous).push(line));
            };
        } else {
            cur.push(byte);
        }
        i += 1;
    }
    trim_carriage_returns(&mut cur);
    proof_decl! { let ghost line = cur@; }
    proof_decl! { let ghost previous = out@; }
    out.push(cur);
    proof! {
        assert(b@.skip(b.len() as int) =~= Seq::<u8>::empty());
        lemma_viewed_push(previous, out@.last());
        assert(viewed(out@) == viewed(previous).push(line));
    }
    out
}

/// Drops the carriage returns that end `line`.
#[verus_spec(ensures final(line)@ == trim_cr(old(line)@))]
fn trim_carriage_returns(line: &mut Vec<u8>) {
    proof_decl! { let ghost original = line@; }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            trim_cr(line@) == trim_cr(original),
        decreases line.len(),
    ))]
    while !line.is_empty() && line[line.len() - 1] == 13 {
        line.pop();
    }
}

/// What `save` writes for `ls`: each line, then a line feed (`text_spec`).
#[verus_spec(out => ensures out@ == text_spec(viewed(ls@)))]
pub(crate) fn join_lines(ls: &[Vec<u8>]) -> Vec<u8> {
    let mut out: Vec<u8> = Vec::new();
    let mut i: usize = 0;
    proof! {
        assert(viewed(ls@).skip(0) =~= viewed(ls@));
        assert(out@ + text_spec(viewed(ls@)) =~= text_spec(viewed(ls@)));
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= ls.len(),
            text_spec(viewed(ls@)) == out@ + text_spec(viewed(ls@).skip(i as int)),
        decreases ls.len() - i,
    ))]
    while i < ls.len() {
        proof_decl! { let ghost view = viewed(ls@); }
        proof_decl! { let ghost previous = out@; }
        out.extend_from_slice(&ls[i]);
        out.push(10);
        proof! {
            let rest = view.skip(i as int);
            assert(rest[0] == view[i as int]);
            assert(rest.skip(1) =~= view.skip(i as int + 1));
            assert(text_spec(rest) =~= rest[0] + seq![10u8] + text_spec(rest.skip(1)));
            assert(out@ =~= previous + rest[0] + seq![10u8]);
        }
        i += 1;
    }
    proof! {
        assert(viewed(ls@).skip(ls.len() as int) =~= Seq::<Seq<u8>>::empty());
    }
    out
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

// ---- The kernel: the ledger's lines, as a `Vec` of slots ----
//
// A slot is a line the ledger keeps: a record under its key (`Keyed`), or one
// it cannot look up (`Plain`: a line that is not a JSON object, or a record
// without a full key). The kernel is generic in what a slot holds, so the
// proofs read the keys and nothing of JSON; the ledger below fills it with
// `Line`.
/// A key's three parts, as the specs read them: object, integration, target.
pub type KeyView = (Seq<char>, Seq<char>, Seq<char>);

impl Key {
    /// The three parts.
    pub(crate) open spec fn view(self) -> KeyView {
        (self.object_uuid@, self.integration@, self.target@)
    }
}

impl<V> Slot<V> {
    /// The key the slot is found by, none for a plain one.
    pub(crate) open spec fn key(self) -> Option<KeyView> {
        match self {
            Slot::Keyed(k, _) => Some(k@),
            Slot::Plain(_) => None,
        }
    }
}

/// Some slot of `s` is under `k`.
pub(crate) open spec fn holds<V>(s: Seq<Slot<V>>, k: KeyView) -> bool {
    exists|i: int| 0 <= i < s.len() && #[trigger] s[i].key() == Some(k)
}

/// `s` with every slot but the last of each key dropped, plain slots all
/// kept, in order: a slot goes when a later one has its key.
pub(crate) open spec fn collapsed<V>(s: Seq<Slot<V>>) -> Seq<Slot<V>>
    decreases s.len(),
{
    if s.len() == 0 {
        Seq::empty()
    } else {
        let rest = s.skip(1);
        match s[0].key() {
            Some(k) if holds(rest, k) => collapsed(rest),
            _ => seq![s[0]] + collapsed(rest),
        }
    }
}

/// `s` without the slots under `k`.
pub(crate) open spec fn without<V>(s: Seq<Slot<V>>, k: KeyView) -> Seq<Slot<V>>
    decreases s.len(),
{
    if s.len() == 0 {
        Seq::empty()
    } else if s[0].key() == Some(k) {
        without(s.skip(1), k)
    } else {
        seq![s[0]] + without(s.skip(1), k)
    }
}

/// The last slot under `k`: what a lookup returns.
pub(crate) open spec fn latest<V>(s: Seq<Slot<V>>, k: KeyView) -> Option<Slot<V>>
    decreases s.len(),
{
    if s.len() == 0 {
        None
    } else {
        let later = latest(s.skip(1), k);
        if later is Some {
            later
        } else if s[0].key() == Some(k) {
            Some(s[0])
        } else {
            None
        }
    }
}

/// No two slots share a key.
pub(crate) open spec fn distinct_keys<V>(s: Seq<Slot<V>>) -> bool {
    forall|i: int, j: int|
        0 <= i < j < s.len() && #[trigger] s[i].key() is Some ==> #[trigger] s[j].key()
            != s[i].key()
}

/// `holds` of a slot in front of a tail.
proof fn lemma_holds_cons<V>(e: Slot<V>, t: Seq<Slot<V>>, k: KeyView)
    ensures
        holds(seq![e] + t, k) == (e.key() == Some(k) || holds(t, k)),
{
    let s = seq![e] + t;
    if e.key() == Some(k) {
        assert(s[0] == e);
        assert(s[0].key() == Some(k));
        assert(holds(s, k));
    }
    if holds(t, k) {
        let i = choose|i: int| 0 <= i < t.len() && #[trigger] t[i].key() == Some(k);
        assert(s[i + 1] == t[i]);
        assert(s[i + 1].key() == Some(k));
        assert(0 <= i + 1 < s.len());
        assert(holds(s, k));
    }
    if holds(s, k) && e.key() != Some(k) {
        let i = choose|i: int| 0 <= i < s.len() && #[trigger] s[i].key() == Some(k);
        assert(i > 0);
        assert(t[i - 1] == s[i]);
        assert(t[i - 1].key() == Some(k));
        assert(0 <= i - 1 < t.len());
        assert(holds(t, k));
    }
}

/// `holds` of a non-empty sequence: its first slot or its tail.
proof fn lemma_holds_head<V>(s: Seq<Slot<V>>, k: KeyView)
    requires
        s.len() > 0,
    ensures
        holds(s, k) == (s[0].key() == Some(k) || holds(s.skip(1), k)),
{
    assert(s =~= seq![s[0]] + s.skip(1));
    lemma_holds_cons(s[0], s.skip(1), k);
}

/// The keys `collapsed` holds are the keys `s` holds.
proof fn lemma_collapsed_holds<V>(s: Seq<Slot<V>>, k: KeyView)
    ensures
        holds(collapsed(s), k) == holds(s, k),
    decreases s.len(),
{
    if s.len() > 0 {
        let rest = s.skip(1);
        lemma_collapsed_holds(rest, k);
        lemma_holds_head(s, k);
        match s[0].key() {
            Some(k0) if holds(rest, k0) => {},
            _ => {
                lemma_holds_cons(s[0], collapsed(rest), k);
            },
        }
    }
}

/// `collapsed` leaves one slot per key.
proof fn lemma_collapsed_distinct<V>(s: Seq<Slot<V>>)
    ensures
        distinct_keys(collapsed(s)),
    decreases s.len(),
{
    if s.len() > 0 {
        let rest = s.skip(1);
        lemma_collapsed_distinct(rest);
        match s[0].key() {
            Some(k0) if holds(rest, k0) => {},
            _ => {
                let t = collapsed(rest);
                let c = seq![s[0]] + t;
                if s[0].key() is Some {
                    let k0 = s[0].key()->Some_0;
                    lemma_collapsed_holds(rest, k0);
                    assert forall|i: int, j: int|
                        0 <= i < j < c.len()
                            && #[trigger] c[i].key() is Some implies #[trigger] c[j].key()
                        != c[i].key() by {
                        if i == 0 {
                            assert(c[j] == t[j - 1]);
                            if c[j].key() == Some(k0) {
                                assert(holds(t, k0));
                            }
                        } else {
                            assert(c[i] == t[i - 1] && c[j] == t[j - 1]);
                        }
                    }
                } else {
                    assert forall|i: int, j: int|
                        0 <= i < j < c.len()
                            && #[trigger] c[i].key() is Some implies #[trigger] c[j].key()
                        != c[i].key() by {
                        assert(i > 0);
                        assert(c[i] == t[i - 1] && c[j] == t[j - 1]);
                    }
                }
            },
        }
    }
}

/// A sequence with one slot per key is its own `collapsed`.
proof fn lemma_collapsed_of_distinct<V>(s: Seq<Slot<V>>)
    requires
        distinct_keys(s),
    ensures
        collapsed(s) == s,
    decreases s.len(),
{
    if s.len() > 0 {
        let rest = s.skip(1);
        assert(distinct_keys(rest)) by {
            assert forall|i: int, j: int|
                0 <= i < j < rest.len()
                    && #[trigger] rest[i].key() is Some implies #[trigger] rest[j].key()
                != rest[i].key() by {
                assert(rest[i] == s[i + 1] && rest[j] == s[j + 1]);
            }
        }
        lemma_collapsed_of_distinct(rest);
        if s[0].key() is Some {
            let k0 = s[0].key()->Some_0;
            if holds(rest, k0) {
                let i = choose|i: int| 0 <= i < rest.len() && #[trigger] rest[i].key() == Some(k0);
                assert(rest[i] == s[i + 1]);
                assert(s[i + 1].key() != s[0].key());
            }
        }
        assert(s =~= seq![s[0]] + rest);
    }
}

/// A lookup finds a slot exactly when some slot has the key.
proof fn lemma_latest_holds<V>(s: Seq<Slot<V>>, k: KeyView)
    ensures
        (latest(s, k) is Some) == holds(s, k),
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_latest_holds(s.skip(1), k);
        lemma_holds_head(s, k);
    }
}

/// The slot at `i`, under `k`, with none after it under `k`, is the last one.
proof fn lemma_latest_at<V>(s: Seq<Slot<V>>, k: KeyView, i: int)
    requires
        0 <= i < s.len(),
        s[i].key() == Some(k),
        !holds(s.skip(i + 1), k),
    ensures
        latest(s, k) == Some(s[i]),
    decreases i,
{
    let rest = s.skip(1);
    if i == 0 {
        assert(rest =~= s.skip(i + 1));
        lemma_latest_holds(rest, k);
    } else {
        assert(rest[i - 1] == s[i]);
        assert(rest.skip(i) =~= s.skip(i + 1));
        lemma_latest_at(rest, k, i - 1);
    }
}

/// A slot under another key changes no lookup of `k`.
proof fn lemma_latest_push<V>(s: Seq<Slot<V>>, e: Slot<V>, k: KeyView)
    requires
        e.key() != Some(k),
    ensures
        latest(s.push(e), k) == latest(s, k),
    decreases s.len(),
{
    let t = s.push(e);
    if s.len() == 0 {
        assert(t.skip(1) =~= s);
    } else {
        assert(t.skip(1) =~= s.skip(1).push(e));
        assert(t[0] == s[0]);
        lemma_latest_push(s.skip(1), e, k);
    }
}

/// The slots of `r` and `e` are the slots under `k` of `r` or `e`.
proof fn lemma_push_holds<V>(r: Seq<Slot<V>>, e: Slot<V>, k: KeyView)
    ensures
        holds(r.push(e), k) == (holds(r, k) || e.key() == Some(k)),
{
    let t = r.push(e);
    if e.key() == Some(k) {
        assert(t[r.len() as int] == e);
    }
    if holds(r, k) {
        let i = choose|i: int| 0 <= i < r.len() && #[trigger] r[i].key() == Some(k);
        assert(t[i] == r[i]);
    }
    if holds(t, k) && e.key() != Some(k) {
        let i = choose|i: int| 0 <= i < t.len() && #[trigger] t[i].key() == Some(k);
        assert(i < r.len());
        assert(r[i] == t[i]);
    }
}

/// `collapsed` changes no lookup.
proof fn lemma_collapsed_latest<V>(s: Seq<Slot<V>>, k: KeyView)
    ensures
        latest(collapsed(s), k) == latest(s, k),
    decreases s.len(),
{
    if s.len() > 0 {
        let rest = s.skip(1);
        lemma_collapsed_latest(rest, k);
        lemma_latest_holds(rest, k);
        match s[0].key() {
            Some(k0) if holds(rest, k0) => {},
            _ => {
                assert(collapsed(s).skip(1) =~= collapsed(rest));
            },
        }
    }
}

/// `without` leaves the lookups of the other keys, and none of `k`.
proof fn lemma_without_latest<V>(s: Seq<Slot<V>>, k: KeyView, k2: KeyView)
    ensures
        latest(without(s, k), k2) == if k2 == k {
            None
        } else {
            latest(s, k2)
        },
    decreases s.len(),
{
    if s.len() > 0 {
        let rest = s.skip(1);
        lemma_without_latest(rest, k, k2);
        if s[0].key() != Some(k) {
            assert(without(s, k).skip(1) =~= without(rest, k));
        }
    }
}

/// Pops `entries`'s last slot: the slot, and what it adds to `original`'s
/// suffix.
proof fn lemma_pop_suffix<V>(original: Seq<Slot<V>>, before: Seq<Slot<V>>, m: int, last: Slot<V>)
    requires
        before == original.take(m),
        0 < m <= original.len(),
        last == before.last(),
    ensures
        original.skip(m - 1) == seq![last] + original.skip(m),
{
    assert(before.len() == m);
    assert(before[m - 1] == original[m - 1]);
    assert(last == original[m - 1]);
    assert(original.skip(m - 1) =~= seq![last] + original.skip(m));
}

// ---- The file: the lines of a ledger, as bytes ----
//
// `save` writes each line followed by a line feed; `load` splits what it
// reads at line feeds and drops the carriage returns that end a line (a file
// edited on Windows). A line is bytes, so one that is not UTF-8 is kept as it
// is. What the lines mean (a JSON object or not) is the glue's, below.
/// `s` without the carriage returns that end it.
pub(crate) open spec fn trim_cr(s: Seq<u8>) -> Seq<u8>
    decreases s.len(),
{
    if s.len() > 0 && s.last() == 13u8 {
        trim_cr(s.drop_last())
    } else {
        s
    }
}

/// The lines `load` reads from the bytes `b`, after `cur`, the line begun:
/// one per line feed, and the rest after the last.
pub(crate) open spec fn lines_spec(b: Seq<u8>, cur: Seq<u8>) -> Seq<Seq<u8>>
    decreases b.len(),
{
    if b.len() == 0 {
        seq![trim_cr(cur)]
    } else if b[0] == 10u8 {
        seq![trim_cr(cur)] + lines_spec(b.skip(1), Seq::empty())
    } else {
        lines_spec(b.skip(1), cur.push(b[0]))
    }
}

/// What `save` writes for the lines `ls`: each, then a line feed.
pub(crate) open spec fn text_spec(ls: Seq<Seq<u8>>) -> Seq<u8>
    decreases ls.len(),
{
    if ls.len() == 0 {
        Seq::empty()
    } else {
        ls[0] + seq![10u8] + text_spec(ls.skip(1))
    }
}

/// A line `load` can read back as it is: no line feed in it, and no carriage
/// return at its end.
pub(crate) open spec fn line_ok(l: Seq<u8>) -> bool {
    &&& forall|i: int| 0 <= i < l.len() ==> #[trigger] l[i] != 10u8
    &&& l.len() == 0 || l.last() != 13u8
}

/// Every line of `ls` is one `load` can read back.
pub(crate) open spec fn lines_ok(ls: Seq<Seq<u8>>) -> bool {
    forall|i: int| 0 <= i < ls.len() ==> line_ok(#[trigger] ls[i])
}

/// The bytes of each line of `v`.
pub(crate) open spec fn viewed(v: Seq<Vec<u8>>) -> Seq<Seq<u8>> {
    v.map_values(|l: Vec<u8>| l@)
}

/// A line pushed is a line more.
proof fn lemma_viewed_push(v: Seq<Vec<u8>>, l: Vec<u8>)
    ensures
        viewed(v.push(l)) == viewed(v).push(l@),
{
    assert(viewed(v.push(l)) =~= viewed(v).push(l@));
}

/// `trim_cr` is a prefix of its argument that ends in no carriage return.
proof fn lemma_trim_cr(s: Seq<u8>)
    ensures
        trim_cr(s).len() <= s.len(),
        forall|i: int| 0 <= i < trim_cr(s).len() ==> #[trigger] trim_cr(s)[i] == s[i],
        trim_cr(s).len() == 0 || trim_cr(s).last() != 13u8,
        (s.len() == 0 || s.last() != 13u8) ==> trim_cr(s) == s,
    decreases s.len(),
{
    if s.len() > 0 && s.last() == 13u8 {
        lemma_trim_cr(s.drop_last());
        assert forall|i: int| 0 <= i < trim_cr(s).len() implies #[trigger] trim_cr(s)[i]
            == s[i] by {
            assert(s.drop_last()[i] == s[i]);
        }
    }
}

/// The lines read from bytes are lines `load` reads back, when the line
/// begun holds no line feed.
proof fn lemma_lines_ok_of_lines<>(b: Seq<u8>, cur: Seq<u8>)
    requires
        forall|i: int| 0 <= i < cur.len() ==> #[trigger] cur[i] != 10u8,
    ensures
        lines_ok(lines_spec(b, cur)),
    decreases b.len(),
{
    lemma_trim_cr(cur);
    let out = lines_spec(b, cur);
    if b.len() == 0 {
        assert(out =~= seq![trim_cr(cur)]);
        assert(line_ok(out[0]));
    } else if b[0] == 10u8 {
        let rest = lines_spec(b.skip(1), Seq::empty());
        lemma_lines_ok_of_lines(b.skip(1), Seq::empty());
        assert(out =~= seq![trim_cr(cur)] + rest);
        assert forall|i: int| 0 <= i < out.len() implies line_ok(#[trigger] out[i]) by {
            if i == 0 {
                assert(out[0] == trim_cr(cur));
            } else {
                assert(out[i] == rest[i - 1]);
            }
        }
    } else {
        let next = cur.push(b[0]);
        assert forall|i: int| 0 <= i < next.len() implies #[trigger] next[i] != 10u8 by {
            if i < cur.len() {
                assert(next[i] == cur[i]);
            }
        }
        lemma_lines_ok_of_lines(b.skip(1), next);
    }
}

/// A line without line feeds read in front of other bytes extends the line begun.
proof fn lemma_lines_extend(x: Seq<u8>, rest: Seq<u8>, cur: Seq<u8>)
    requires
        forall|i: int| 0 <= i < x.len() ==> #[trigger] x[i] != 10u8,
    ensures
        lines_spec(x + rest, cur) == lines_spec(rest, cur + x),
    decreases x.len(),
{
    if x.len() == 0 {
        assert(x + rest =~= rest);
        assert(cur + x =~= cur);
    } else {
        let b = x + rest;
        assert(b[0] == x[0]);
        assert(b.skip(1) =~= x.skip(1) + rest);
        assert forall|i: int| 0 <= i < x.skip(1).len() implies #[trigger] x.skip(1)[i] != 10u8 by {
            assert(x.skip(1)[i] == x[i + 1]);
        }
        lemma_lines_extend(x.skip(1), rest, cur.push(x[0]));
        assert(cur + x =~= cur.push(x[0]) + x.skip(1));
    }
}

/// `load(save(l))` keeps every line: reading what `save` wrote for lines
/// that can be read back gives the lines, then the empty piece after the
/// last line feed (which `load` skips as blank).
pub(crate) proof fn lemma_load_save(ls: Seq<Seq<u8>>)
    requires
        lines_ok(ls),
    ensures
        lines_spec(text_spec(ls), Seq::empty()) == ls.push(Seq::empty()),
    decreases ls.len(),
{
    if ls.len() == 0 {
        assert(ls.push(Seq::<u8>::empty()) =~= seq![Seq::<u8>::empty()]);
        assert(trim_cr(Seq::<u8>::empty()) == Seq::<u8>::empty());
    } else {
        let rest = ls.skip(1);
        assert forall|i: int| 0 <= i < rest.len() implies line_ok(#[trigger] rest[i]) by {
            assert(rest[i] == ls[i + 1]);
        }
        lemma_load_save(rest);
        let first = ls[0];
        let tail = seq![10u8] + text_spec(rest);
        assert(line_ok(first));
        lemma_lines_extend(first, tail, Seq::empty());
        assert(Seq::<u8>::empty() + first =~= first);
        lemma_trim_cr(first);
        assert(text_spec(ls) =~= first + tail);
        assert(tail[0] == 10u8);
        assert(tail.skip(1) =~= text_spec(rest));
        assert(ls.push(Seq::empty()) =~= seq![first] + rest.push(Seq::empty()));
    }
}

} // verus!

/// The ledger of `workspace`.
pub fn path(workspace: &Path) -> PathBuf {
    workspace
        .join(".opentide")
        .join("states")
        .join("sharing.jsonl")
}

/// One line.
#[derive(Clone, Debug, PartialEq)]
enum Line {
    /// A JSON object.
    Record(Object),
    /// Anything else, kept as written: byte for byte, so a line that is not
    /// UTF-8 is not rewritten.
    Opaque(Vec<u8>),
}

/// The ledger in memory; [`Ledger::save`] rewrites the file.
#[derive(Clone, Debug)]
pub struct Ledger {
    path: PathBuf,
    entries: Vec<Slot<Line>>,
}

/// The key a record is found by: its object, integration and target, none
/// when one is missing or empty.
fn key_of(record: &Object) -> Option<Key> {
    let text = |name: &str| match record.get(name) {
        Some(Json::Str(value)) if !value.is_empty() => Some(value.clone()),
        _ => None,
    };
    Some(Key {
        object_uuid: text("object_uuid")?,
        integration: text("integration")?,
        target: text("target")?,
    })
}

/// A key to look a record up by.
fn key(object_uuid: &str, integration: &str, target: &str) -> Key {
    Key {
        object_uuid: object_uuid.to_owned(),
        integration: integration.to_owned(),
        target: target.to_owned(),
    }
}

/// The line of one line of the file. A record with a string that is not
/// UTF-8 is still a record (`serde_json` refuses such bytes): it is read
/// lossily, as the ledger read every line before #2664, so its key still
/// finds it and a later `put` replaces it. Records are written again on
/// save, so only a line that is no record is kept byte for byte.
fn slot(bytes: &[u8]) -> Slot<Line> {
    let parsed = match serde_json::from_slice::<Json>(bytes) {
        Ok(parsed) => Some(parsed),
        Err(_) if std::str::from_utf8(bytes).is_err() => {
            serde_json::from_str::<Json>(&String::from_utf8_lossy(bytes))
                .ok()
                .filter(|parsed| matches!(parsed, Json::Object(record) if key_of(record).is_some()))
        }
        Err(_) => None,
    };
    match parsed {
        Some(Json::Object(record)) => match key_of(&record) {
            Some(key) => Slot::Keyed(key, Line::Record(record)),
            None => Slot::Plain(Line::Record(record)),
        },
        _ => Slot::Plain(Line::Opaque(bytes.to_vec())),
    }
}

/// The line a slot holds.
fn line(slot: &Slot<Line>) -> &Line {
    match slot {
        Slot::Keyed(_, line) | Slot::Plain(line) => line,
    }
}

impl Ledger {
    /// Reads the ledger at `path`; a missing or empty file is empty (`load`).
    ///
    /// # Errors
    ///
    /// Something is at `path` and cannot be read: what was shared is unknown,
    /// so nothing may be planned or written from an empty ledger.
    pub fn load(path: &Path) -> std::io::Result<Self> {
        let mut ledger = Self {
            path: path.to_path_buf(),
            entries: Vec::new(),
        };
        let Some(bytes) = OsFs.read_if_present(path)? else {
            return Ok(ledger);
        };
        let entries = split_lines(&bytes)
            .iter()
            .filter(|bytes| !std::str::from_utf8(bytes).is_ok_and(|text| text.trim().is_empty()))
            .map(|bytes| slot(bytes))
            .collect();
        ledger.entries = collapse_slots(entries);
        Ok(ledger)
    }

    /// The identity lines, opaque ones left out (`records`).
    pub fn records(&self) -> Vec<&Object> {
        self.entries
            .iter()
            .filter_map(|entry| match entry {
                Slot::Keyed(_, Line::Record(record)) => Some(record),
                _ => None,
            })
            .collect()
    }

    /// The last line for the key (`get`).
    pub fn get(&self, object_uuid: &str, integration: &str, target: &str) -> Option<Object> {
        match latest_slot(&self.entries, &key(object_uuid, integration, target)) {
            Some(Slot::Keyed(_, Line::Record(record))) => Some(record.clone()),
            _ => None,
        }
    }

    /// Replaces every line for the record's key with it (`put`).
    pub fn put(&mut self, record: Object) {
        let Some(key) = key_of(&record) else {
            return;
        };
        put_slot(&mut self.entries, key, Line::Record(record));
    }

    /// Removes the key's lines; whether one was there (`discard`).
    pub fn discard(&mut self, object_uuid: &str, integration: &str, target: &str) -> bool {
        discard_slot(&mut self.entries, &key(object_uuid, integration, target))
    }

    /// Rewrites the file through a temporary one of its own (`save`), so a
    /// run that fails, or another run saving at the same time, never leaves
    /// a half-written ledger.
    ///
    /// # Errors
    ///
    /// The folder or the file cannot be written.
    pub fn save(&mut self) -> std::io::Result<()> {
        self.entries = collapse_slots(std::mem::take(&mut self.entries));
        if let Some(parent) = self.path.parent() {
            std::fs::create_dir_all(parent)?;
        }
        let lines: Vec<Vec<u8>> = self
            .entries
            .iter()
            .map(|entry| match line(entry) {
                Line::Opaque(bytes) => bytes.clone(),
                Line::Record(record) => Json::Object(record.clone()).to_compact().into_bytes(),
            })
            .collect();
        opentide_workspace::fs::write_atomically(&self.path, &join_lines(&lines))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn record(uuid: &str, state: &str) -> Object {
        let mut record = Object::new();
        record.insert("state".into(), Json::Str(state.into()));
        record.insert("object_uuid".into(), Json::Str(uuid.into()));
        record.insert("integration".into(), Json::Str("misp".into()));
        record.insert("target".into(), Json::Str("t".into()));
        record
    }

    /// #4682: a ledger that is there and cannot be read is not an empty one.
    #[test]
    fn a_ledger_that_cannot_be_read_is_an_error() {
        let dir = tempfile::tempdir().expect("a directory");
        let file = dir.path().join("sharing.jsonl");
        std::fs::create_dir(&file).expect("a folder in its place");
        let error = Ledger::load(&file).expect_err("not empty");
        assert!(error.to_string().contains("sharing.jsonl"), "{error}");
    }

    #[test]
    fn the_ledger_keeps_the_last_line_and_opaque_ones() {
        let dir = std::env::temp_dir().join(format!("opentide-ledger-{}", std::process::id()));
        let file = path(&dir);
        std::fs::create_dir_all(file.parent().unwrap()).unwrap();
        std::fs::write(
            &file,
            "{\"object_uuid\":\"a\",\"integration\":\"misp\",\"target\":\"t\",\"state\":\"old\"}\r\n\
             not json\n\n[1]\n\
             {\"object_uuid\":\"a\",\"integration\":\"misp\",\"target\":\"t\",\"state\":\"new\"}\n",
        )
        .unwrap();
        let mut ledger = Ledger::load(&file).unwrap();
        assert_eq!(ledger.records().len(), 1);
        assert_eq!(
            ledger.get("a", "misp", "t").unwrap().get("state"),
            Some(&Json::Str("new".into()))
        );
        ledger.put(record("b", "synced"));
        assert!(ledger.discard("a", "misp", "t"));
        assert!(!ledger.discard("a", "misp", "t"));
        ledger.put(Object::new());
        ledger.save().unwrap();
        assert_eq!(
            std::fs::read_to_string(&file).unwrap(),
            "not json\n[1]\n{\"state\":\"synced\",\"object_uuid\":\"b\",\"integration\":\"misp\",\"target\":\"t\"}\n"
        );
        // A ledger edited on Windows: CRLF line ends read as LF ones.
        std::fs::write(
            &file,
            "{\"state\":\"synced\",\"object_uuid\":\"c\",\"integration\":\"misp\",\"target\":\"t\"}\r\n\r\n[1]\r\n",
        )
        .unwrap();
        assert_eq!(Ledger::load(&file).unwrap().records().len(), 1);
        std::fs::remove_dir_all(&dir).unwrap();
        assert!(Ledger::load(&file).unwrap().records().is_empty());
    }

    #[test]
    fn a_line_that_is_not_utf8_is_kept_byte_for_byte() {
        // #2664: the ledger read its lines lossily, so saving rewrote
        // `\xff` as U+FFFD.
        let dir = tempfile::tempdir().unwrap();
        let file = path(dir.path());
        std::fs::create_dir_all(file.parent().unwrap()).unwrap();
        let old: &[u8] = b"caf\xe9 \xff\xfe\n\
            {\"object_uuid\":\"a\",\"integration\":\"misp\",\"target\":\"t\",\"note\":\"\xff\"}\n";
        std::fs::write(&file, old).unwrap();
        let mut ledger = Ledger::load(&file).unwrap();
        ledger.put(record("b", "synced"));
        ledger.save().unwrap();
        let saved = std::fs::read(&file).unwrap();
        assert!(
            saved.starts_with(b"caf\xe9 \xff\xfe\n"),
            "{:?}",
            String::from_utf8_lossy(&saved)
        );
        let loaded = Ledger::load(&file).unwrap();
        assert!(loaded.get("b", "misp", "t").is_some());
        // The record whose note is not UTF-8 is still a record: its key
        // finds it, and a `put` of its key replaces it rather than adding
        // a second line (for MISP, an update rather than a create).
        assert!(ledger.get("a", "misp", "t").is_some());
        assert!(loaded.get("a", "misp", "t").is_some());
        let mut again = Ledger::load(&file).unwrap();
        again.put(record("a", "synced"));
        again.save().unwrap();
        let saved = std::fs::read(&file).unwrap();
        let records = saved
            .split(|byte| *byte == b'\n')
            .filter(|line| line.windows(17).any(|w| w == b"\"object_uuid\":\"a\""))
            .count();
        assert_eq!(records, 1, "{:?}", String::from_utf8_lossy(&saved));
    }

    #[test]
    fn a_ledger_loads_what_it_saved_and_saving_again_changes_nothing() {
        // The cross-check of the proofs of `collapse`, `put`, `discard`,
        // `load` and `save`: what is written reads back, line for line.
        let dir = tempfile::tempdir().unwrap();
        let file = path(dir.path());
        std::fs::create_dir_all(file.parent().unwrap()).unwrap();
        std::fs::write(
            &file,
            b"junk\r\r\n\xff\xfe\r\n{\"object_uuid\":\"a\",\"integration\":\"misp\",\"target\":\"t\",\"state\":\"1\"}\r\n\
              {\"object_uuid\":\"\",\"integration\":\"misp\",\"target\":\"t\"}\n  \n\
              {\"object_uuid\":\"b\",\"integration\":\"misp\",\"target\":\"t\",\"state\":\"1\"}\n\
              {\"object_uuid\":\"a\",\"integration\":\"misp\",\"target\":\"t\",\"state\":\"2\"}\n\
              last line, no line feed",
        )
        .unwrap();
        let mut ledger = Ledger::load(&file).unwrap();
        assert_eq!(ledger.records().len(), 2);
        assert_eq!(
            ledger.get("a", "misp", "t").unwrap().get("state"),
            Some(&Json::Str("2".into()))
        );
        ledger.put(record("c", "synced"));
        ledger.put(record("b", "again"));
        assert!(ledger.discard("a", "misp", "t"));
        ledger.save().unwrap();
        let saved = std::fs::read(&file).unwrap();
        let mut again = Ledger::load(&file).unwrap();
        assert_eq!(again.records().len(), 2);
        assert_eq!(
            again.get("b", "misp", "t").unwrap().get("state"),
            Some(&Json::Str("again".into()))
        );
        assert!(again.get("a", "misp", "t").is_none());
        again.save().unwrap();
        assert_eq!(std::fs::read(&file).unwrap(), saved);
        // The junk survives, in its place and byte for byte; the carriage
        // returns that ended its lines are gone.
        assert_eq!(
            saved,
            b"junk\n\xff\xfe\n{\"object_uuid\":\"\",\"integration\":\"misp\",\"target\":\"t\"}\n\
              last line, no line feed\n\
              {\"state\":\"synced\",\"object_uuid\":\"c\",\"integration\":\"misp\",\"target\":\"t\"}\n\
              {\"state\":\"again\",\"object_uuid\":\"b\",\"integration\":\"misp\",\"target\":\"t\"}\n"
        );
    }

    #[test]
    fn two_runs_saving_the_ledger_at_once_do_not_share_a_temporary_file() {
        let dir = tempfile::tempdir().unwrap();
        let file = path(dir.path());
        std::fs::create_dir_all(file.parent().unwrap()).unwrap();
        // `<ledger>.tmp`, the one temporary name every run used, is taken.
        let mut taken = file.clone().into_os_string();
        taken.push(".tmp");
        std::fs::create_dir(PathBuf::from(taken)).unwrap();
        std::thread::scope(|scope| {
            for run in 0..4 {
                let file = &file;
                scope.spawn(move || {
                    for _ in 0..10 {
                        let mut ledger = Ledger::load(file).unwrap();
                        ledger.put(record(&format!("r{run}"), "synced"));
                        ledger.save().unwrap();
                    }
                });
            }
        });
        assert!(!Ledger::load(&file).unwrap().records().is_empty());
    }
}
