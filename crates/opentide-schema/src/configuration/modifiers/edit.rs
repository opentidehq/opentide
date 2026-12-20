//! One edit of a platform block, proved (#3401): the laws the property tests
//! of `modifiers/tests.rs` hold for some blocks, for every block.
//!
//! The block is an [`Object`], whose view is its members in order. `at` reads
//! the value at a path through the tables on the way. [`apply_edit`] meets:
//!
//! - `set` reads back: the value at the path is the edit's;
//! - `fill` writes only where the field is absent or `null`, and otherwise
//!   leaves the block as it is;
//! - `prefix` and `suffix` add the exact text to the field's text (absent or
//!   `null` reads as empty), and are refused, the block left as it is, when
//!   the field holds something other than text;
//! - `unset` leaves nothing at the path, and leaves the block as it is when
//!   nothing was there;
//! - nothing off the path changes: every path that parts from the edit's
//!   reads what it read before (`apart`).
//!
//! `apply` in the parent module applies each edit of a modifier in turn.

use opentide_core::json::{Json, Object};
#[cfg(verus_keep_ghost)]
use opentide_core::json::{index_of, insert_member, keys_of, lemma_index_of, unique_keys};
use vstd::prelude::*;

/// What an edit does at its path.
#[verus_verify]
#[derive(Debug, Clone, PartialEq)]
pub enum Op {
    /// The value replaces the field.
    Set(Json),
    /// The value is written only where the block leaves the field unset
    /// (absent or `null`).
    Fill(Json),
    /// The field is removed.
    Unset,
    /// The text is written before the field's string (an unset field reads
    /// as empty).
    Prefix(String),
    /// The text is written after the field's string (an unset field reads
    /// as empty).
    Suffix(String),
}

/// One operation on one path of a platform block.
#[verus_verify]
#[derive(Debug, Clone, PartialEq)]
pub struct Edit {
    /// The keys from the block's root to the field: never empty.
    pub path: Vec<String>,
    /// What the edit does there.
    pub op: Op,
}

/// `op` applied to the member `key` of `table`.
#[expect(
    clippy::ptr_arg,
    reason = "the key goes into the table as a `String`, by the clone vstd specifies"
)]
#[verus_spec(applied =>
    ensures
        law(*op, value(old(table)@, key@), value(final(table)@, key@), applied),
        idle(*op, value(old(table)@, key@)) ==> final(table)@ == old(table)@,
        forall|other: Seq<char>|
            other != key@ ==> #[trigger] value(final(table)@, other) == value(old(table)@, other),
)]
fn edit_member(table: &mut Object, key: &String, op: &Op) -> bool {
    proof_decl! { let ghost before = table@; }
    match op {
        Op::Set(set) => {
            table.put(key.clone(), set.copied());
            proof! {
                assert forall|other: Seq<char>| true implies #[trigger] value(table@, other)
                    == (if other == key@ { Some(*set) } else { value(before, other) }) by {
                    lemma_put(before, *key, *set, other);
                }
            }
            true
        }
        Op::Fill(fill) => {
            let unset = match table.member(key.as_str()) {
                None => true,
                Some(Json::Null) => true,
                Some(_) => false,
            };
            if unset {
                table.put(key.clone(), fill.copied());
                proof! {
                    assert forall|other: Seq<char>| true implies #[trigger] value(table@, other)
                        == (if other == key@ { Some(*fill) } else { value(before, other) }) by {
                        lemma_put(before, *key, *fill, other);
                    }
                }
            }
            true
        }
        Op::Unset => {
            table.take(key.as_str());
            proof! {
                lemma_index_of(before, key@);
                if let Some(i) = index_of(before, key@) {
                    assert forall|other: Seq<char>| true implies #[trigger] value(table@, other)
                        == (if other == key@ { None } else { value(before, other) }) by {
                        lemma_take(before, i, other);
                    }
                }
            }
            true
        }
        Op::Prefix(added) | Op::Suffix(added) => {
            let prefix = matches!(op, Op::Prefix(_));
            let joined = match table.member(key.as_str()) {
                None | Some(Json::Null) => added.clone(),
                Some(Json::Str(current)) => {
                    if prefix {
                        let mut joined = added.clone();
                        joined.push_str(current.as_str());
                        joined
                    } else {
                        let mut joined = current.clone();
                        joined.push_str(added.as_str());
                        joined
                    }
                }
                Some(_) => return false,
            };
            proof! {
                assert(added@ + Seq::<char>::empty() =~= added@);
                assert(Seq::<char>::empty() + added@ =~= added@);
            }
            proof_decl! { let ghost written = Json::Str(joined); }
            table.put(key.clone(), Json::Str(joined));
            proof! {
                assert forall|other: Seq<char>| true implies #[trigger] value(table@, other)
                    == (if other == key@ { Some(written) } else { value(before, other) }) by {
                    lemma_put(before, *key, written, other);
                }
            }
            true
        }
    }
}

/// `op` applied at `path[from..]` under `table`: the tables on the way are
/// made where a key is missing or names something else, except for `unset`,
/// which goes only through the tables there.
#[verus_spec(applied =>
    requires
        from < path@.len(),
    ensures
        law(
            *op,
            at(old(table)@, path@.subrange(from as int, path@.len() as int)),
            at(final(table)@, path@.subrange(from as int, path@.len() as int)),
            applied,
        ),
        idle(*op, at(old(table)@, path@.subrange(from as int, path@.len() as int)))
            ==> final(table)@ == old(table)@,
        forall|q: Seq<String>|
            apart(path@.subrange(from as int, path@.len() as int), q) ==> #[trigger] at(
                final(table)@,
                q,
            ) == at(old(table)@, q),
    decreases path@.len() - from,
)]
fn edit_from(table: &mut Object, path: &[String], from: usize, op: &Op) -> bool {
    proof_decl! { let ghost before = table@; }
    proof_decl! { let ghost rest = path@.subrange(from as int, path@.len() as int); }
    let key = &path[from];
    proof! { assert(rest[0] == *key); }
    if from + 1 == path.len() {
        let applied = edit_member(table, key, op);
        proof! {
            assert forall|q: Seq<String>| apart(rest, q) implies #[trigger] at(table@, q) == at(
                before,
                q,
            ) by {
                let k = choose|k: int| 0 <= k < rest.len() && k < q.len() && #[trigger] rest[k]@
                    != q[k]@;
                assert(k == 0);
                lemma_at_first(table@, before, q);
            }
        }
        return applied;
    }
    if let Op::Unset = op {
        let through = matches!(table.member(key.as_str()), Some(Json::Object(_)));
        if !through {
            return true;
        }
    }
    let slot = table.put(key.clone(), Json::Null);
    let mut inner = match slot {
        Some(Json::Object(inner)) => inner,
        _ => Object::new(),
    };
    proof_decl! { let ghost start = inner; }
    proof! {
        lemma_index_of(before, key@);
        // What the path read under the table, it reads in `start`.
        match value(before, key@) {
            Some(Json::Object(found)) => {
                assert(start == found);
                lemma_at_inner(before, rest, found);
            },
            _ => {
                assert(start@ == Seq::<(String, Json)>::empty());
                lemma_at_empty(rest.drop_first());
            },
        }
        assert(rest.drop_first() =~= path@.subrange(from + 1, path@.len() as int));
    }
    let applied = edit_from(&mut inner, path, from + 1, op);
    proof_decl! { let ghost done = inner; }
    table.put(key.clone(), Json::Object(inner));
    proof! {
        let ghost restored = insert_member(before, *key, Json::Object(done));
        lemma_put_twice(before, *key, Json::Null, Json::Object(done));
        assert(table@ == restored);
        lemma_put(before, *key, Json::Object(done), key@);
        lemma_at_inner(restored, rest, done);
        // Idle: the inner table is the one taken out, put back in its place.
        if idle(*op, at(before, rest)) {
            assert(value(before, key@) matches Some(Json::Object(_)));
            Object::axiom_members(done, start);
            let i = index_of(before, key@)->Some_0;
            lemma_put_back(before, *key, i);
        }
        // Off the path: another first key reads its own member; the same
        // first key parts below it.
        assert forall|q: Seq<String>| apart(rest, q) implies #[trigger] at(table@, q) == at(
            before,
            q,
        ) by {
            if q.len() > 0 {
                lemma_put(before, *key, Json::Object(done), q[0]@);
                if q[0]@ != key@ {
                    lemma_at_first(table@, before, q);
                } else {
                    let k = choose|k: int| 0 <= k < rest.len() && k < q.len() && #[trigger] rest[k]@
                        != q[k]@;
                    assert(k > 0);
                    let tail = q.drop_first();
                    assert(rest.drop_first()[k - 1] == rest[k]);
                    assert(tail[k - 1] == q[k]);
                    assert(apart(path@.subrange(from + 1, path@.len() as int), tail));
                    lemma_at_inner(restored, q, done);
                    match value(before, key@) {
                        Some(Json::Object(found)) => {
                            lemma_at_inner(before, q, found);
                        },
                        _ => {
                            lemma_at_empty(tail);
                        },
                    }
                }
            }
        }
    }
    applied
}

/// `op` applied at `path` under `block`: whether it applied (a prefix or
/// suffix on a field that holds something other than text is refused), and
/// the laws of the module doc.
#[verus_spec(applied =>
    requires
        path@.len() > 0,
    ensures
        law(*op, at(old(block)@, path@), at(final(block)@, path@), applied),
        idle(*op, at(old(block)@, path@)) ==> final(block)@ == old(block)@,
        forall|q: Seq<String>|
            apart(path@, q) ==> #[trigger] at(final(block)@, q) == at(old(block)@, q),
)]
pub fn apply_edit(block: &mut Object, path: &[String], op: &Op) -> bool {
    proof! { assert(path@.subrange(0, path@.len() as int) =~= path@); }
    edit_from(block, path, 0, op)
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

/// The value of the member `key` of `members`.
pub open spec fn value(members: Seq<(String, Json)>, key: Seq<char>) -> Option<Json> {
    match index_of(members, key) {
        Some(i) => Some(members[i].1),
        None => None,
    }
}

/// The value at `path` under the table `members`: each key but the last
/// names a table, and the last names the value. `None` when a key is
/// missing, when one on the way names something other than a table, and for
/// the empty path.
pub open spec fn at(members: Seq<(String, Json)>, path: Seq<String>) -> Option<Json>
    decreases path.len(),
{
    if path.len() == 0 {
        None
    } else if path.len() == 1 {
        value(members, path[0]@)
    } else {
        match value(members, path[0]@) {
            Some(Json::Object(inner)) => at(inner@, path.drop_first()),
            _ => None,
        }
    }
}

/// Whether the paths part: at some depth both reach, they name different
/// keys. Neither is then a prefix of the other, and what one reaches is
/// outside what the other does.
pub open spec fn apart(p: Seq<String>, q: Seq<String>) -> bool {
    exists|k: int| 0 <= k < p.len() && k < q.len() && #[trigger] p[k]@ != q[k]@
}

/// The text a `prefix` or `suffix` extends: an absent field or `null` reads
/// as empty, a string as itself, and anything else has none.
pub open spec fn text(value: Option<Json>) -> Option<Seq<char>> {
    match value {
        None => Some(Seq::empty()),
        Some(Json::Null) => Some(Seq::empty()),
        Some(Json::Str(text)) => Some(text@),
        _ => None,
    }
}

/// Whether `fill` writes over `value`: the field is absent or `null`.
pub open spec fn unfilled(value: Option<Json>) -> bool {
    value is None || value == Some(Json::Null)
}

/// What an edit of `op` leaves at its path, `before` there before it, and
/// whether it applies: only a prefix or suffix on a field without text is
/// refused.
pub open spec fn law(op: Op, before: Option<Json>, after: Option<Json>, applied: bool) -> bool {
    match op {
        Op::Set(value) => applied && after == Some(value),
        Op::Fill(value) => applied && after == if unfilled(before) {
            Some(value)
        } else {
            before
        },
        Op::Unset => applied && after is None,
        Op::Prefix(added) => applied == (text(before) is Some) && if applied {
            after matches Some(Json::Str(joined)) && joined@ == added@ + text(before)->Some_0
        } else {
            after == before
        },
        Op::Suffix(added) => applied == (text(before) is Some) && if applied {
            after matches Some(Json::Str(joined)) && joined@ == text(before)->Some_0 + added@
        } else {
            after == before
        },
    }
}

/// Whether an edit of `op` leaves the field as it is, `before` there: a fill
/// over a value, an unset of nothing, a prefix or suffix refused. The block
/// is then left as it is, the tables on the way included.
pub open spec fn idle(op: Op, before: Option<Json>) -> bool {
    match op {
        Op::Set(_) => false,
        Op::Fill(_) => !unfilled(before),
        Op::Unset => before is None,
        Op::Prefix(_) | Op::Suffix(_) => text(before) is None,
    }
}

/// Members with the same keys in the same order find each key at the same
/// place.
proof fn lemma_same_keys(a: Seq<(String, Json)>, b: Seq<(String, Json)>, key: Seq<char>)
    requires
        a.len() == b.len(),
        forall|j: int| 0 <= j < a.len() ==> #[trigger] a[j].0@ == b[j].0@,
    ensures
        index_of(a, key) == index_of(b, key),
    decreases a.len(),
{
    if a.len() > 0 {
        lemma_same_keys(a.drop_last(), b.drop_last(), key);
    }
}

/// An insert gives the key its value, and every other key the value it had.
proof fn lemma_put(members: Seq<(String, Json)>, key: String, put: Json, other: Seq<char>)
    ensures
        value(insert_member(members, key, put), key@) == Some(put),
        other != key@ ==> value(insert_member(members, key, put), other) == value(
            members,
            other,
        ),
{
    let after = insert_member(members, key, put);
    lemma_index_of(members, key@);
    lemma_index_of(members, other);
    match index_of(members, key@) {
        Some(i) => {
            assert forall|j: int| 0 <= j < after.len() implies #[trigger] after[j].0@
                == members[j].0@ by {}
            lemma_same_keys(after, members, key@);
            lemma_same_keys(after, members, other);
        },
        None => {
            assert(after.drop_last() =~= members);
        },
    }
}

/// Two inserts of one key are the last of them.
proof fn lemma_put_twice(members: Seq<(String, Json)>, key: String, first: Json, second: Json)
    ensures
        insert_member(insert_member(members, key, first), key, second) == insert_member(
            members,
            key,
            second,
        ),
{
    let once = insert_member(members, key, first);
    lemma_index_of(members, key@);
    match index_of(members, key@) {
        Some(i) => {
            assert forall|j: int| 0 <= j < once.len() implies #[trigger] once[j].0@
                == members[j].0@ by {}
            lemma_same_keys(once, members, key@);
            assert(insert_member(once, key, second) =~= insert_member(members, key, second));
        },
        None => {
            assert(once.drop_last() =~= members);
            assert(insert_member(once, key, second) =~= insert_member(members, key, second));
        },
    }
}

/// Putting back the value a key has changes nothing.
proof fn lemma_put_back(members: Seq<(String, Json)>, key: String, i: int)
    requires
        index_of(members, key@) == Some(i),
    ensures
        insert_member(members, key, members[i].1) == members,
{
    lemma_index_of(members, key@);
    assert(members[i].0@ == key@);
    assert(insert_member(members, key, members[i].1) =~= members);
}

/// Removing the member `i` of unique keys leaves its key to no member, and
/// every other key its value.
proof fn lemma_take(members: Seq<(String, Json)>, i: int, other: Seq<char>)
    requires
        unique_keys(members),
        0 <= i < members.len(),
    ensures
        value(members.remove(i), members[i].0@) is None,
        other != members[i].0@ ==> value(members.remove(i), other) == value(members, other),
{
    let rest = members.remove(i);
    let gone = members[i].0@;
    assert(unique_keys(rest)) by {
        assert forall|a: int, b: int| 0 <= a < b < rest.len() implies #[trigger] rest[a].0@
            != #[trigger] rest[b].0@ by {
            let ma = if a < i {
                a
            } else {
                a + 1
            };
            let mb = if b < i {
                b
            } else {
                b + 1
            };
            assert(rest[a] == members[ma]);
            assert(rest[b] == members[mb]);
        }
    }
    lemma_index_of(rest, gone);
    lemma_index_of(rest, other);
    lemma_index_of(members, other);
    if keys_of(rest).contains(gone) {
        let k = choose|k: int| 0 <= k < keys_of(rest).len() && keys_of(rest)[k] == gone;
        let mk = if k < i {
            k
        } else {
            k + 1
        };
        assert(rest[k] == members[mk]);
        assert(members[mk].0@ == gone);
    }
    if other != gone {
        match index_of(members, other) {
            Some(j) => {
                assert(j != i);
                let rj = if j < i {
                    j
                } else {
                    j - 1
                };
                assert(rest[rj] == members[j]);
                assert(keys_of(rest)[rj] == other);
                let found = index_of(rest, other)->Some_0;
                assert(rest[found].0@ == other);
                assert(found == rj);
            },
            None => {
                if keys_of(rest).contains(other) {
                    let k = choose|k: int|
                        0 <= k < keys_of(rest).len() && keys_of(rest)[k] == other;
                    let mk = if k < i {
                        k
                    } else {
                        k + 1
                    };
                    assert(rest[k] == members[mk]);
                    assert(keys_of(members)[mk] == other);
                }
            },
        }
    }
}

/// A path is read through the member its first key names, and nothing else.
proof fn lemma_at_first(a: Seq<(String, Json)>, b: Seq<(String, Json)>, path: Seq<String>)
    requires
        path.len() > 0,
        value(a, path[0]@) == value(b, path[0]@),
    ensures
        at(a, path) == at(b, path),
{
}

/// A path of more than one key under a table whose member `key` is the
/// table `inner`: read in `inner`.
proof fn lemma_at_inner(members: Seq<(String, Json)>, path: Seq<String>, inner: Object)
    requires
        path.len() > 1,
        value(members, path[0]@) == Some(Json::Object(inner)),
    ensures
        at(members, path) == at(inner@, path.drop_first()),
{
}

/// The members of a table with none.
proof fn lemma_at_empty(path: Seq<String>)
    ensures
        at(Seq::<(String, Json)>::empty(), path) is None,
{
    if path.len() > 0 {
        assert(index_of(Seq::<(String, Json)>::empty(), path[0]@) is None);
    }
}

} // verus!
