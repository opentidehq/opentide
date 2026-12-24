//! The node arena of a YAML tree ([`super`], ADR 0019): the records, the children and the text
//! buffer, and the one writer that fills them. Proved with Verus (#2605,
//! `.agents/skills/verus/SKILL.md`):
//!
//! - [`pack`] and [`pair`] round-trip a record's two `u32`s, and a record's kind, shared bit and
//!   written length never overlap in `meta` (`lemma_meta`);
//! - every collection's children are a slice of the children buffer and every string range and
//!   written text is a range of the text buffer that starts and ends on a char boundary
//!   (`nodes_wf`); every child id is lower than its collection's, so the alias DAG has no
//!   cycle and every walk down a tree ends;
//! - [`Nodes`] holds that as its type invariant: [`Writer`] keeps it as its own invariant
//!   (`Writer::wf`, an `ensures` of every method) and [`Writer::into_nodes`] is the one way to
//!   make the records of a tree, so [`Nodes::children`], [`Nodes::str_of`] and
//!   [`Nodes::written_of`] never take the `unwrap_or_default` fallback.
//!
//! The writer's methods take ranges and ids it returned itself (`requires`): the YAML loader and
//! [`super::Builder`] pass nothing else. A normal build erases the specs and proofs.

use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;
#[cfg(verus_keep_ghost)]
use vstd::utf8::{
    encode_utf8, encode_utf8_concat, encode_utf8_valid_utf8, is_char_boundary,
    is_char_boundary_iff_not_is_continuation_byte, is_char_boundary_start_end_of_seq, valid_utf8,
    valid_utf8_split,
};

use crate::node::Mark;

// The kinds a record holds, in its low four bits.
#[verus_verify]
pub const NULL: u32 = 0;
#[verus_verify]
pub const BOOL: u32 = 1;
#[verus_verify]
pub const INT: u32 = 2;
#[verus_verify]
pub const FLOAT: u32 = 3;
#[verus_verify]
pub const STR: u32 = 4;
#[verus_verify]
pub const DATETIME: u32 = 5;
#[verus_verify]
pub const SEQ: u32 = 6;
#[verus_verify]
pub const MAP: u32 = 7;
#[verus_verify]
pub const KIND_MASK: u32 = 0b1111;
/// Set on a node an alias refers to, so a copy keeps it shared.
#[verus_verify]
pub const SHARED: u32 = 0b1_0000;
#[verus_verify]
pub const WRITTEN_SHIFT: u32 = 5;
/// The longest written text a record holds: 27 bits.
#[verus_verify]
pub const MAX_WRITTEN: u32 = 0x07FF_FFFF;
/// No written text.
#[verus_verify]
pub const NO_WRITTEN: u32 = u32::MAX;

/// One node: what it holds and where it is. 40 bytes, where an `Arc<Node>` took 88 and an
/// allocation of its own.
#[verus_verify]
#[derive(Clone, Copy)]
pub struct Rec {
    /// The `i64`, the `f64`'s bits, a boolean, a string's `(offset, len)` in the text, or a
    /// collection's `(first, len)` in the children (a mapping's `len` counts entries).
    pub payload: u64,
    pub start: Mark,
    pub end: Mark,
    /// The kind, the shared flag and the written text's length.
    pub meta: u32,
    /// Where the written text starts in the text buffer, or [`NO_WRITTEN`].
    pub written: u32,
}

/// The two `u32`s of a payload, as indexes.
#[verus_spec(r => ensures r.0 as nat == pair_spec(payload).0, r.1 as nat == pair_spec(payload).1)]
pub(crate) fn pair(payload: u64) -> (usize, usize) {
    #[expect(clippy::cast_possible_truncation, reason = "the halves of a `u64`")]
    let (first, len) = ((payload >> 32) as u32, payload as u32);
    (first as usize, len as usize)
}

/// Two `u32`s as a payload.
#[verus_spec(r => ensures pair_spec(r) == (first as nat, len as nat))]
pub(crate) fn pack(first: u32, len: u32) -> u64 {
    proof! {
        lemma_pack(first, len);
    }
    (u64::from(first) << 32) | u64::from(len)
}

/// A tree past what its `u32` indexes hold.
#[verus_verify]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct Overflow;

/// `n` as an index, below `u32::MAX` (kept free as "none").
#[verus_spec(r => ensures r is Ok == (n < u32::MAX), r is Ok ==> r->Ok_0 == n)]
fn small(n: usize) -> Result<u32, Overflow> {
    match u32::try_from(n) {
        Ok(n) if n != u32::MAX => Ok(n),
        _ => Err(Overflow),
    }
}

/// The `len` bytes of `text` from `off`, a range of it on char boundaries: the slice is
/// always there, so no fallback is needed.
#[verus_spec(r =>
    requires
        text_range(encode_utf8(text@), off as int, len as int),
    ensures
        r.spec_bytes() == encode_utf8(text@).subrange(off as int, off + len),
)]
fn slice(text: &str, off: usize, len: usize) -> &str {
    let (_, rest) = text.split_at(off);
    proof! {
        let bytes = encode_utf8(text@);
        assert(rest.spec_bytes() =~= bytes.subrange(off as int, bytes.len() as int));
        encode_utf8_valid_utf8(text@);
        lemma_boundary_suffix(bytes, off as int, (off + len) as int);
    }
    let (r, _) = rest.split_at(len);
    proof! { assert(r.spec_bytes() =~= encode_utf8(text@).subrange(off as int, off + len)); }
    r
}

/// One document's records, children and text, in bounds (`nodes_wf`): what a tree reads its
/// nodes from. Made by [`Writer::into_nodes`] alone (and empty, or copied).
#[verus_verify]
pub(crate) struct Nodes {
    recs: Vec<Rec>,
    kids: Vec<NodeId>,
    text: String,
}

#[verus_verify]
impl Nodes {
    /// No node.
    pub(crate) fn new() -> Self {
        let nodes = Nodes {
            recs: Vec::new(),
            kids: Vec::new(),
            text: String::new(),
        };
        proof! {
            assert(encode_utf8(Seq::<char>::empty()) =~= Seq::<u8>::empty());
        }
        nodes
    }

    /// The same nodes, in buffers of their own.
    #[verus_spec(r => ensures r.recs() == self.recs(), r.buf() == self.buf())]
    pub(crate) fn duplicate(&self) -> Self {
        proof! {
            use_type_invariant(self);
        }
        let recs = self.recs.clone();
        let kids = self.kids.clone();
        let text = self.text.clone();
        proof! { assert(recs@ =~= self.recs@); }
        proof! { assert(kids@ =~= self.kids@); }
        Nodes { recs, kids, text }
    }

    /// How many nodes.
    #[verus_spec(r => ensures r == self.recs().len())]
    pub(crate) fn len(&self) -> usize {
        self.recs.len()
    }

    /// Node `id`'s record: `id` is one of the tree's (a tree's root, or a child read from it).
    #[verus_spec(r =>
        requires
            (id as int) < self.recs().len(),
        ensures
            *r == self.recs()[id as int],
    )]
    pub(crate) fn rec(&self, id: NodeId) -> &Rec {
        &self.recs[id as usize]
    }

    /// The children of the collection `id`: its items, or its keys and values alternating. Each is
    /// lower than `id`, so a walk down the tree ends.
    #[verus_spec(r =>
        requires
            (id as int) < self.recs().len(),
            is_collection(kind_of(self.recs()[id as int].meta)),
        ensures
            r@.len() == child_count(self.recs()[id as int]),
            forall|k: int| 0 <= k < r@.len() ==> #[trigger] r@[k] < id,
            forall|k: int|
                0 <= k < r@.len() ==> #[trigger] r@[k] == self.kids()[pair_spec(
                    self.recs()[id as int].payload,
                ).0 + k],
    )]
    pub(crate) fn children(&self, id: NodeId) -> &[NodeId] {
        proof! {
            use_type_invariant(self);
            assert(rec_wf(self.recs@, self.kids@, encode_utf8(self.text@), id as int));
        }
        let rec = &self.recs[id as usize];
        let (first, len) = pair(rec.payload);
        let len = if rec.meta & KIND_MASK == MAP {
            len * 2
        } else {
            len
        };
        let r = self.kids.get(first..first + len).unwrap_or_default();
        proof! {
            assert forall|k: int| 0 <= k < r@.len() implies #[trigger] r@[k] < id by {
                assert(r@[k] == self.kids@[first + k]);
            }
        }
        r
    }

    /// The text of the string or date-time `id`.
    #[verus_spec(r =>
        requires
            (id as int) < self.recs().len(),
            is_text(kind_of(self.recs()[id as int].meta)),
        ensures
            r.spec_bytes() == text_of(self.bytes(), self.recs()[id as int].payload),
    )]
    pub(crate) fn str_of(&self, id: NodeId) -> &str {
        proof! {
            use_type_invariant(self);
            assert(rec_wf(self.recs@, self.kids@, encode_utf8(self.text@), id as int));
        }
        let (offset, len) = pair(self.recs[id as usize].payload);
        slice(self.text.as_str(), offset, len)
    }

    /// The text YAML wrote for the plain null, boolean or number `id`, if it has one.
    #[verus_spec(r =>
        requires
            (id as int) < self.recs().len(),
        ensures
            r is Some == (self.recs()[id as int].written != NO_WRITTEN),
            r is Some ==> r->Some_0.spec_bytes() == written_text(
                self.bytes(),
                self.recs()[id as int],
            ),
    )]
    pub(crate) fn written_of(&self, id: NodeId) -> Option<&str> {
        proof! {
            use_type_invariant(self);
            assert(rec_wf(self.recs@, self.kids@, encode_utf8(self.text@), id as int));
        }
        let rec = &self.recs[id as usize];
        if rec.written == NO_WRITTEN {
            None
        } else {
            Some(slice(
                self.text.as_str(),
                rec.written as usize,
                (rec.meta >> WRITTEN_SHIFT) as usize,
            ))
        }
    }
}

/// A tree's three buffers, as the proofs see them.
#[verus_verify]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(dead_code, reason = "only the proofs build one")
)]
pub struct Buf {
    pub recs: Seq<Rec>,
    pub kids: Seq<NodeId>,
    pub bytes: Seq<u8>,
}

/// A scalar's value as its record holds it, when it is not text.
#[verus_verify]
#[derive(Clone, Copy)]
pub(crate) enum Bits {
    Null,
    Bool(bool),
    /// The `i64`'s bits.
    Int(u64),
    /// The `f64`'s bits.
    Float(u64),
}

/// Writes a tree's records: the YAML loader and [`super::Builder`] both write through it.
/// Children are collected on a scratch stack and moved, contiguous, into the children buffer
/// when their collection closes.
#[verus_verify]
pub(crate) struct Writer {
    recs: Vec<Rec>,
    kids: Vec<NodeId>,
    text: String,
    stack: Vec<NodeId>,
}

#[verus_verify]
impl Writer {
    /// An empty writer.
    #[verus_spec(w => ensures w.wf(), w.count() == 0)]
    pub(crate) fn new() -> Self {
        let w = Writer {
            recs: Vec::new(),
            kids: Vec::new(),
            text: String::new(),
            stack: Vec::new(),
        };
        proof! {
            assert(encode_utf8(Seq::<char>::empty()) =~= Seq::<u8>::empty());
        }
        w
    }

    /// A writer with room for the nodes of a document of `source_len` bytes: the bench workspace
    /// holds about one node per 15 bytes, so the buffers do not grow by doubling.
    #[verus_spec(w => ensures w.wf(), w.count() == 0)]
    pub(crate) fn for_source(source_len: usize) -> Self {
        let mut writer = Self::new();
        writer.recs.reserve(source_len / 12);
        writer.kids.reserve(source_len / 12);
        writer.text.reserve(source_len / 2);
        writer
    }

    /// `text`, appended to the text buffer: its offset and length.
    #[verus_spec(r =>
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).count() == old(self).count(),
            final(self).recs() == old(self).recs(),
            final(self).grew_from(old(self)),
            final(self).stack() == old(self).stack(),
            forall|range: (u32, u32)| #[trigger] old(self).text_at(range) ==> final(self).text_at(range),
            r is Ok ==> final(self).text_at(r->Ok_0) && final(self).bytes().subrange(
                r->Ok_0.0 as int,
                r->Ok_0.0 + r->Ok_0.1,
            ) == text.spec_bytes(),
    )]
    pub(crate) fn push_text(&mut self, text: &str) -> Result<(u32, u32), Overflow> {
        let offset = small(self.text.as_str().len())?;
        // The bytes' length, which a proof bounds: `str::len`'s specification does not.
        #[expect(
            clippy::needless_as_bytes,
            reason = "the slice's length is bounded in the proof"
        )]
        let len = small(text.as_bytes().len())?;
        // `offset + len` is below `u32::MAX` too.
        if len >= u32::MAX - offset {
            return Err(Overflow);
        }
        proof_decl! { let ghost before = self.text@; }
        self.text.push_str(text);
        proof! {
            lemma_append(before, text@);
            let bytes = encode_utf8(self.text@);
            assert(offset == encode_utf8(before).len());
            assert(len == encode_utf8(text@).len());
            assert(bytes == encode_utf8(before) + encode_utf8(text@));
            assert(bytes.subrange(offset as int, offset + len) =~= encode_utf8(text@));
            assert forall|i: int| 0 <= i < encode_utf8(before).len() implies (
            #[trigger] encode_utf8(before)[i]) == bytes[i] by {
                assert(bytes[i] == (encode_utf8(before) + encode_utf8(text@))[i]);
            }
            assert forall|id: int| 0 <= id < self.recs@.len() implies #[trigger] rec_wf(
                self.recs@,
                self.kids@,
                bytes,
                id,
            ) by {
                assert(rec_wf(self.recs@, self.kids@, encode_utf8(before), id));
            }
        }
        Ok((offset, len))
    }

    /// The text at `range` of the text buffer, a range [`Self::push_text`] returned.
    #[verus_spec(r =>
        requires
            self.wf(),
            self.text_at(range),
        ensures
            r.spec_bytes() == self.bytes().subrange(range.0 as int, range.0 + range.1),
    )]
    pub(crate) fn text(&self, range: (u32, u32)) -> &str {
        slice(self.text.as_str(), range.0 as usize, range.1 as usize)
    }

    /// Record `id`, a node this writer wrote.
    #[verus_spec(r => requires (id as int) < self.count(), ensures *r == self.recs()[id as int])]
    pub(crate) fn rec(&self, id: NodeId) -> &Rec {
        &self.recs[id as usize]
    }

    /// The text of the string or date-time `id`, a node this writer wrote.
    #[verus_spec(r =>
        requires
            self.wf(),
            (id as int) < self.count(),
            is_text(kind_of(self.recs()[id as int].meta)),
    )]
    pub(crate) fn str_of(&self, id: NodeId) -> &str {
        proof! {
            assert(rec_wf(self.recs@, self.kids@, encode_utf8(self.text@), id as int));
        }
        let (offset, len) = pair(self.recs[id as usize].payload);
        slice(self.text.as_str(), offset, len)
    }

    /// A new record, in bounds: the node's id.
    #[verus_spec(r =>
        requires
            old(self).wf(),
            kind <= MAP,
            is_collection(kind) ==> {
                let n = if kind == MAP {
                    2 * pair_spec(payload).1
                } else {
                    pair_spec(payload).1
                };
                &&& pair_spec(payload).0 + n <= old(self).kids@.len()
                &&& forall|k: int|
                    pair_spec(payload).0 <= k < pair_spec(payload).0 + n ==> #[trigger] old(
                        self,
                    ).kids@[k] < old(self).recs@.len()
            },
            is_text(kind) ==> text_range(
                old(self).bytes(),
                pair_spec(payload).0 as int,
                pair_spec(payload).1 as int,
            ),
            written matches Some(range) ==> old(self).text_at(range),
            is_collection(kind) ==> written is None,
            kind == BOOL ==> payload <= 1,
            kind == NULL ==> payload == 0,
        ensures
            final(self).wf(),
            final(self).kids@ == old(self).kids@,
            final(self).text@ == old(self).text@,
            final(self).stack@ == old(self).stack@,
            final(self).grew_from(old(self)),
            r is Ok ==> r->Ok_0 == old(self).count() && final(self).count() == old(self).count() + 1,
            r is Err ==> final(self).recs() == old(self).recs(),
            written is None && old(self).count() < u32::MAX ==> r is Ok,
            r is Ok ==> {
                let rec = final(self).recs()[r->Ok_0 as int];
                &&& rec.payload == payload
                &&& rec.start == start
                &&& rec.end == end
                &&& kind_of(rec.meta) == kind
                &&& written is None ==> rec.written == NO_WRITTEN
                &&& written matches Some(range) ==> rec.written == range.0 && written_len(rec.meta)
                    == range.1
            },
    )]
    fn record(
        &mut self,
        kind: u32,
        payload: u64,
        start: Mark,
        end: Mark,
        written: Option<(u32, u32)>,
    ) -> Result<NodeId, Overflow> {
        let id = small(self.recs.len())?;
        let (written, written_len) = match written {
            Some((offset, len)) if len <= MAX_WRITTEN => (offset, len),
            Some(_) => return Err(Overflow),
            None => (NO_WRITTEN, 0),
        };
        let meta = kind | (written_len << WRITTEN_SHIFT);
        proof! {
            lemma_meta(kind, 0, written_len);
            assert(kind | 0u32 == kind) by (bit_vector);
            assert((kind | (written_len << 5u32)) & 0b1111u32 == kind && (kind | (written_len
                << 5u32)) >> 5u32 == written_len) by (bit_vector)
                requires
                    kind <= 15,
                    written_len <= 0x7FF_FFFF,
            ;
        }
        proof_decl! { let ghost old_recs = self.recs@; }
        self.recs.push(Rec {
            payload,
            start,
            end,
            meta,
            written,
        });
        proof! {
            let bytes = encode_utf8(self.text@);
            assert forall|i: int| 0 <= i < self.recs@.len() implies #[trigger] rec_wf(
                self.recs@,
                self.kids@,
                bytes,
                i,
            ) by {
                if i < old_recs.len() {
                    assert(rec_wf(old_recs, self.kids@, bytes, i));
                    assert(self.recs@[i] == old_recs[i]);
                }
            }
            assert forall|i: int| 0 <= i < self.stack@.len() implies #[trigger] self.stack@[i]
                < self.recs@.len() by {
                assert(old(self).stack@[i] < old_recs.len());
            }
        }
        Ok(id)
    }

    /// A scalar that is not text, with its written text (a range [`Self::push_text`] returned).
    #[expect(
        clippy::bool_to_int_with_if,
        reason = "Verus reasons about the `if`, not `u64::from`"
    )]
    #[verus_spec(r =>
        requires
            old(self).wf(),
            written matches Some(range) ==> old(self).text_at(range),
        ensures
            final(self).wf(),
            final(self).grew_from(old(self)),
            final(self).stack() == old(self).stack(),
            r is Ok ==> {
                let rec = final(self).recs()[r->Ok_0 as int];
                &&& rec.payload == bits_payload(bits)
                &&& rec.start == start
                &&& rec.end == end
                &&& kind_of(rec.meta) == bits_kind(bits)
                &&& written is None ==> rec.written == NO_WRITTEN
                &&& written matches Some(range) ==> rec.written == range.0 && written_len(rec.meta)
                    == range.1
            },
            r is Ok ==> r->Ok_0 == old(self).count() && final(self).count() == old(self).count() + 1,
            written is None && old(self).count() < u32::MAX ==> r is Ok,
            r is Err ==> final(self).count() == old(self).count(),
            forall|range: (u32, u32)| #[trigger] old(self).text_at(range) ==> final(self).text_at(range),
    )]
    pub(crate) fn bits(
        &mut self,
        bits: Bits,
        start: Mark,
        end: Mark,
        written: Option<(u32, u32)>,
    ) -> Result<NodeId, Overflow> {
        let (kind, payload) = match bits {
            Bits::Null => (NULL, 0),
            Bits::Bool(flag) => (BOOL, if flag { 1 } else { 0 }),
            Bits::Int(bits) => (INT, bits),
            Bits::Float(bits) => (FLOAT, bits),
        };
        self.record(kind, payload, start, end, written)
    }

    /// A string (or, with `datetime`, a date-time) whose text is `range` of the text buffer, a
    /// range [`Self::push_text`] returned, with its written text.
    #[verus_spec(r =>
        requires
            old(self).wf(),
            old(self).text_at(range),
            written matches Some(range) ==> old(self).text_at(range),
        ensures
            final(self).wf(),
            final(self).grew_from(old(self)),
            final(self).stack() == old(self).stack(),
            r is Ok ==> {
                let rec = final(self).recs()[r->Ok_0 as int];
                &&& pair_spec(rec.payload) == (range.0 as nat, range.1 as nat)
                &&& rec.start == start
                &&& rec.end == end
                &&& kind_of(rec.meta) == if datetime {
                    DATETIME
                } else {
                    STR
                }
                &&& written is None ==> rec.written == NO_WRITTEN
                &&& written matches Some(range) ==> rec.written == range.0 && written_len(rec.meta)
                    == range.1
            },
            r is Ok ==> r->Ok_0 == old(self).count() && final(self).count() == old(self).count() + 1,
            r is Err ==> final(self).count() == old(self).count(),
            forall|range: (u32, u32)| #[trigger] old(self).text_at(range) ==> final(self).text_at(range),
    )]
    pub(crate) fn text_node(
        &mut self,
        datetime: bool,
        range: (u32, u32),
        start: Mark,
        end: Mark,
        written: Option<(u32, u32)>,
    ) -> Result<NodeId, Overflow> {
        let kind = if datetime { DATETIME } else { STR };
        let payload = pack(range.0, range.1);
        self.record(kind, payload, start, end, written)
    }

    /// A string node whose text is `range` of the text buffer, already written.
    #[verus_spec(r =>
        requires
            old(self).wf(),
            old(self).text_at(range),
        ensures
            final(self).wf(),
            final(self).grew_from(old(self)),
            r is Ok ==> r->Ok_0 == old(self).count() && final(self).count() == old(self).count() + 1,
            r is Err ==> final(self).count() == old(self).count(),
    )]
    pub(crate) fn string_at(
        &mut self,
        range: (u32, u32),
        start: Mark,
        end: Mark,
    ) -> Result<NodeId, Overflow> {
        self.text_node(false, range, start, end, None)
    }

    /// Where the children of a collection opened now start on the scratch stack.
    #[verus_spec(r => ensures r == self.stack().len())]
    pub(crate) fn begin(&self) -> usize {
        self.stack.len()
    }

    /// How many children the collection opened at `base` holds so far.
    #[verus_spec(r =>
        ensures
            r == if base <= self.stack().len() {
                self.stack().len() - base
            } else {
                0
            },
    )]
    pub(crate) fn pending(&self, base: usize) -> usize {
        self.stack.len().saturating_sub(base)
    }

    /// `id`, a node this writer wrote, as the next child of the collection open.
    #[verus_spec(
        requires
            old(self).wf(),
            (id as int) < old(self).count(),
        ensures
            final(self).wf(),
            final(self).count() == old(self).count(),
            final(self).stack() == old(self).stack().push(id),
            final(self).grew_from(old(self)),
            final(self).buf() == old(self).buf(),
    )]
    pub(crate) fn push_child(&mut self, id: NodeId) {
        self.stack.push(id);
    }

    /// Whether `id` is a sequence or a mapping.
    #[verus_spec(r =>
        requires
            (id as int) < self.count(),
        ensures
            r == is_collection(kind_of(self.recs()[id as int].meta)),
    )]
    pub(crate) fn holds_children(&self, id: NodeId) -> bool {
        let kind = self.recs[id as usize].meta & KIND_MASK;
        kind == SEQ || kind == MAP
    }

    /// Drops the last child pushed: a mapping's key without a value.
    #[verus_spec(
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).grew_from(old(self)),
            final(self).count() == old(self).count(),
            old(self).stack().len() > 0 ==> final(self).stack() == old(self).stack().drop_last(),
    )]
    pub(crate) fn pop_child(&mut self) {
        self.stack.pop();
    }

    /// Closes the collection opened at `base`: a mapping when `map`. Its children are the ones
    /// pushed since, each an earlier node, so the collection's id is above all of them.
    #[verus_spec(r =>
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).grew_from(old(self)),
            r is Ok ==> r->Ok_0 == old(self).count() && final(self).count() == old(self).count() + 1,
            r is Err ==> final(self).count() == old(self).count(),
            r is Ok ==> {
                let rec = final(self).recs()[r->Ok_0 as int];
                let n = old(self).stack().len() - base;
                &&& base <= old(self).stack().len()
                &&& kind_of(rec.meta) == if map {
                    MAP
                } else {
                    SEQ
                }
                &&& rec.start == start
                &&& rec.end == end
                &&& rec.written == NO_WRITTEN
                &&& pair_spec(rec.payload).0 == old(self).kids().len()
                &&& child_count(rec) == if map {
                    2 * (n / 2)
                } else {
                    n
                }
                &&& final(self).kids() == old(self).kids() + old(self).stack().skip(base as int)
                &&& final(self).stack() == old(self).stack().take(base as int)
            },
    )]
    pub(crate) fn close(
        &mut self,
        map: bool,
        base: usize,
        start: Mark,
        end: Mark,
    ) -> Result<NodeId, Overflow> {
        let first = small(self.kids.len())?;
        let stack_len = self.stack.len();
        // `begin` gave `base`: the children pushed since are on the stack.
        if base > stack_len {
            return Err(Overflow);
        }
        let count = stack_len - base;
        // `first + count` is below `u32::MAX` too.
        if count >= (u32::MAX - first) as usize {
            return Err(Overflow);
        }
        let (kind, len) = if map {
            (MAP, small(count / 2)?)
        } else {
            (SEQ, small(count)?)
        };
        proof_decl! { let ghost (old_kids, old_stack) = (self.kids@, self.stack@); }
        self.kids.extend_from_slice(&self.stack[base..]);
        self.stack.truncate(base);
        proof! {
            assert(self.kids@ =~= old_kids + old_stack.skip(base as int));
            let bytes = encode_utf8(self.text@);
            assert forall|id: int| 0 <= id < self.recs@.len() implies #[trigger] rec_wf(
                self.recs@,
                self.kids@,
                bytes,
                id,
            ) by {
                assert(rec_wf(self.recs@, old_kids, bytes, id));
                let rec = self.recs@[id];
                if is_collection(kind_of(rec.meta)) {
                    assert forall|k: int|
                        pair_spec(rec.payload).0 <= k < pair_spec(rec.payload).0 + child_count(rec)
                        implies #[trigger] self.kids@[k] < id by {
                        assert(self.kids@[k] == old_kids[k]);
                    }
                }
            }
            assert forall|k: int| first <= k < first + count implies #[trigger] self.kids@[k]
                < self.recs@.len() by {
                assert(self.kids@[k] == old_stack[base + (k - first)]);
            }
        }
        self.record(kind, pack(first, len), start, end, None)
    }

    /// Marks `id` shared: an alias refers to it.
    #[verus_spec(
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).grew_from(old(self)),
            final(self).stack() == old(self).stack(),
            final(self).count() == old(self).count(),
    )]
    pub(crate) fn share(&mut self, id: NodeId) {
        if (id as usize) < self.recs.len() {
            let mut rec = self.recs[id as usize];
            proof! {
                lemma_share(rec.meta);
            }
            rec.meta |= SHARED;
            proof_decl! { let ghost old_recs = self.recs@; }
            self.recs.set(id as usize, rec);
            proof! {
                let bytes = encode_utf8(self.text@);
                assert forall|i: int| 0 <= i < self.recs@.len() implies #[trigger] rec_wf(
                    self.recs@,
                    self.kids@,
                    bytes,
                    i,
                ) by {
                    assert(rec_wf(old_recs, self.kids@, bytes, i));
                }
            };
        }
    }

    /// The records of the tree written, its buffers cut to what they hold.
    #[verus_spec(r => requires self.wf(), ensures r.recs() == self.recs(), r.buf() == self.buf())]
    pub(crate) fn into_nodes(self) -> Nodes {
        let mut recs = self.recs;
        let mut kids = self.kids;
        let mut text = self.text;
        recs.shrink_to_fit();
        kids.shrink_to_fit();
        text.shrink_to_fit();
        Nodes { recs, kids, text }
    }
}

/// A collection of the source being copied: its node, its next child, and its base on the stack.
#[verus_verify]
#[derive(Clone, Copy)]
struct Open {
    id: NodeId,
    next: usize,
    base: usize,
}

/// Records that `copied` is the copy of the shared node `id` of a source of `len` nodes: the table
/// is empty until the source has a shared node to copy, and then `len` long.
#[expect(clippy::len_zero, reason = "Verus reasons about `len`, not `is_empty`")]
#[verus_spec(
    requires
        old(memo)@.len() == 0 || old(memo)@.len() == len,
        (id as int) < len,
    ensures
        final(memo)@.len() == len,
        forall|i: int|
            0 <= i < len ==> #[trigger] final(memo)@[i] == if i == id as int {
                Some(copied)
            } else if old(memo)@.len() == 0 {
                None
            } else {
                old(memo)@[i]
            },
)]
fn remember(memo: &mut Vec<Option<NodeId>>, len: usize, id: NodeId, copied: NodeId) {
    if memo.len() == 0 {
        let mut n = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n <= len,
                memo@.len() == n,
                forall|i: int| 0 <= i < n ==> #[trigger] memo@[i] is None,
            decreases len - n,
        ))]
        while n < len {
            memo.push(None);
            n += 1;
        }
    }
    memo.set(id as usize, Some(copied));
}

#[verus_verify]
impl Writer {
    /// Copies the scalar `id` of `src`, its text and its written text included, as a new node.
    #[verus_spec(r =>
        requires
            old(self).wf(),
            (id as int) < src.recs().len(),
            !is_collection(kind_of(src.recs()[id as int].meta)),
        ensures
            final(self).wf(),
            final(self).count() >= old(self).count(),
            final(self).grew_from(old(self)),
            r is Ok ==> (r->Ok_0 as int) < final(self).count(),
            r is Ok ==> same_tree(src.buf(), id, final(self).buf(), r->Ok_0),
            r is Ok ==> final(self).count() == old(self).count() + 1,
            final(self).stack() == old(self).stack(),
    )]
    pub(crate) fn copy_scalar(&mut self, src: &Nodes, id: NodeId) -> Result<NodeId, Overflow> {
        proof! {
            use_type_invariant(src);
            assert(rec_wf(src.recs@, src.kids@, src.bytes(), id as int));
        }
        proof_decl! { let ghost s = src.buf(); }
        proof_decl! { let ghost a = src.recs()[id as int]; }
        let rec = *src.rec(id);
        let kind = rec.meta & KIND_MASK;
        let text = if kind == STR || kind == DATETIME {
            Some(self.push_text(src.str_of(id))?)
        } else {
            None
        };
        proof_decl! { let ghost w1 = self.buf(); }
        let written = match src.written_of(id) {
            None => None,
            Some(written) => {
                let range = self.push_text(written)?;
                proof! {
                    let bytes = self.bytes();
                    assert(bytes.subrange(range.0 as int, range.0 + range.1) == written_text(
                        s.bytes,
                        a,
                    ));
                    assert(range.1 == written_len(a.meta));
                }
                Some(range)
            }
        };
        proof_decl! { let ghost w2 = self.buf(); }
        proof! {
            assert(written matches Some(range) ==> range.1 == written_len(a.meta) && w2.bytes.subrange(
                range.0 as int,
                range.0 + range.1,
            ) == written_text(s.bytes, a));
            assert(w1.grows_to(w2));
            if let Some(range) = text {
                assert(w2.bytes.subrange(range.0 as int, range.0 + range.1) =~= w1.bytes.subrange(
                    range.0 as int,
                    range.0 + range.1,
                ));
            }
        }
        let copied = if let Some(range) = text {
            self.text_node(kind == DATETIME, range, rec.start, rec.end, written)?
        } else if kind == BOOL {
            self.bits(Bits::Bool(rec.payload != 0), rec.start, rec.end, written)?
        } else if kind == INT {
            self.bits(Bits::Int(rec.payload), rec.start, rec.end, written)?
        } else if kind == FLOAT {
            self.bits(Bits::Float(rec.payload), rec.start, rec.end, written)?
        } else {
            self.bits(Bits::Null, rec.start, rec.end, written)?
        };
        proof_decl! { let ghost w3 = self.buf(); }
        proof! {
            assert(w2.grows_to(w3));
            assert(w3.wf());
            let b = w3.recs[copied as int];
            assert(kind_of(a.meta) == kind);
            assert(kind_of(b.meta) == kind_of(a.meta));
            assert(b.start == a.start);
            assert(b.end == a.end);
            assert(is_text(kind_of(a.meta)) ==> text_of(s.bytes, a.payload) == text_of(w3.bytes, b.payload));
            assert((!is_text(kind_of(a.meta)) && !is_collection(kind_of(a.meta))) ==> a.payload == b.payload);
            assert((a.written == NO_WRITTEN) == (b.written == NO_WRITTEN));
            assert(a.written != NO_WRITTEN ==> written_len(a.meta) == written_len(b.meta));
            assert(a.written != NO_WRITTEN ==> written_text(s.bytes, a) == written_text(w3.bytes, b));
            assert(same_node(s, id, w3, copied));
            assert(same_tree(s, id, w3, copied));
        }
        if rec.meta & SHARED != 0 {
            self.share(copied);
        }
        proof! {
            lemma_same_tree_grows(s, id, w3, self.buf(), copied);
        }
        Ok(copied)
    }

    /// Copies the node `root` of the tree `src`, as a new node of this one, without recursion. A
    /// shared node (an anchor) is copied once per `memo`, so a DAG stays a DAG and the copy is as
    /// small as the original; a node no alias shares is copied without a lookup.
    ///
    /// `memo[id]` is the copy of the shared node `id` of `src`, if one was made. It is empty
    /// until `src` has a shared node to copy, and then `src.len()` long (every id is below
    /// that), so a tree with no alias never pays for the table. It belongs to `src` alone:
    /// another tree's copies are another table's.
    #[expect(clippy::len_zero, reason = "Verus reasons about `len`, not `is_empty`")]
    #[expect(
        clippy::too_many_lines,
        reason = "the termination proof's ghost code is most of the body"
    )]
    #[verus_spec(r =>
        requires
            old(self).wf(),
            (root as int) < src.recs().len(),
            old(memo)@.len() == 0 || old(memo)@.len() == src.recs().len(),
            memo_below(old(memo)@, old(self).count()),
            memo_same(old(memo)@, src.buf(), old(self).buf()),
        ensures
            final(self).wf(),
            final(self).grew_from(old(self)),
            r is Ok ==> (r->Ok_0 as int) < final(self).count(),
            r is Ok ==> same_tree(src.buf(), root, final(self).buf(), r->Ok_0),
            r is Ok ==> final(self).count() as int - old(self).count() as int == walk(
                src.recs(),
                src.kids(),
                old(memo)@,
                Set::empty(),
                root,
            ).0 as int,
            r is Ok ==> memo_rel(
                src.recs(),
                final(memo)@,
                old(memo)@,
                walk(src.recs(), src.kids(), old(memo)@, Set::empty(), root).1,
            ),
            memo_same(final(memo)@, src.buf(), final(self).buf()),
            memo_below(final(memo)@, final(self).count()),
            final(memo)@.len() == 0 || final(memo)@.len() == src.recs().len(),
    )]
    pub(crate) fn copy(
        &mut self,
        src: &Nodes,
        root: NodeId,
        memo: &mut Vec<Option<NodeId>>,
    ) -> Result<NodeId, Overflow> {
        proof! {
            use_type_invariant(src);
        }
        proof_decl! { let ghost s = src.buf(); }
        proof_decl! { let ghost recs = src.recs@; }
        proof_decl! { let ghost kids = src.kids@; }
        proof_decl! { let ghost bytes = encode_utf8(src.text@); }
        proof_decl! { let ghost count0 = self.count(); }
        proof_decl! { let ghost entry = old(memo)@; }
        proof_decl! { let ghost total = walk(recs, kids, entry, Set::empty(), root); }
        proof_decl! { let ghost mut seen: Set<int> = Set::empty(); }
        proof! { assert(count0 == old(self).count()); }
        proof! { assert(memo_rel(recs, memo@, entry, seen)); }
        let mut open: Vec<Open> = Vec::new();
        let mut current = root;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                self.wf(),
                self.grew_from(old(self)),
                nodes_wf(recs, kids, bytes),
                recs == src.recs@,
                kids == src.kids@,
                s == src.buf(),
                count0 == old(self).count(),
                entry == old(memo)@,
                total == walk(src.recs(), src.kids(), old(memo)@, Set::empty(), root),
                memo_rel(recs, memo@, entry, seen),
                self.count() as int - count0 as int + rest_walk(
                    recs,
                    kids,
                    entry,
                    seen,
                    current,
                    open@,
                ).0 as int == total.0 as int,
                rest_walk(recs, kids, entry, seen, current, open@).1 == total.1,
                (current as int) < src.recs().len(),
                memo@.len() == 0 || memo@.len() == src.recs().len(),
                memo_below(memo@, self.count()),
                memo_same(memo@, s, self.buf()),
                forall|k: int| 0 <= k < open@.len() ==> frame_wf(recs, #[trigger] open@[k]),
                frames_ok(s, self.buf(), self.stack(), open@, 1),
                open@.len() == 0 ==> current == root,
                open@.len() > 0 ==> open@[0].id == root,
                open@.len() > 0 ==> current == s.kids[frame_first(s, open@.last())
                    + open@.last().next - 1],
            decreases tree_size(recs, kids, current) + left_of(recs, kids, open@),
        ))]
        loop {
            proof_decl! { let ghost m0 = tree_size(recs, kids, current) + left_of(recs, kids, open@); }
            proof! {
                lemma_size_unfold(recs, kids, bytes, current);
            }
            let rec = *src.rec(current);
            let shared = rec.meta & SHARED != 0;
            let kind = rec.meta & KIND_MASK;
            let known = if shared && (current as usize) < memo.len() {
                memo[current as usize]
            } else {
                None
            };
            proof_decl! { let ghost mut fsrc = current; }
            let mut finished = match known {
                Some(copied) => {
                    proof! {
                        assert(holds(memo@, current as int));
                        assert(found(recs, entry, seen, current));
                        assert(walk(recs, kids, entry, seen, current) == (0nat, seen));
                    };
                    Some(copied)
                }
                None => {
                    proof! {
                        assert(holds(memo@, current as int) == (holds(entry, current as int)
                            || seen.contains(current as int)));
                        assert(!found(recs, entry, seen, current));
                    };
                    if kind == SEQ || kind == MAP {
                        let base = self.begin();
                        proof! {
                            let f = Open { id: current, next: 0, base };
                            assert(open@.push(f).drop_last() =~= open@);
                            assert(is_collection(kind_of(recs[current as int].meta)));
                            lemma_walk_open(recs, kids, entry, seen, current);
                            assert(open@.push(f).last() == f);
                            lemma_left_walk_unfold(recs, kids, entry, seen, open@.push(f));
                            assert(left_walk(recs, kids, entry, seen, open@.push(f)) == rest_walk(
                                recs,
                                kids,
                                entry,
                                seen,
                                current,
                                open@,
                            ));
                            lemma_frames_open(s, self.buf(), self.stack(), open@, f);
                            if open@.len() > 0 {
                                assert(open@.push(f)[0] == open@[0]);
                            }
                        }
                        open.push(Open {
                            id: current,
                            next: 0,
                            base,
                        });
                        None
                    } else {
                        proof_decl! { let ghost w0 = self.buf(); }
                        proof_decl! { let ghost stack0 = self.stack(); }
                        proof_decl! { let ghost c0 = self.count(); }
                        let res = self.copy_scalar(src, current);
                        proof! {
                            lemma_memo_grows(memo@, s, w0, self.buf());
                            lemma_frames_grows(s, w0, self.buf(), stack0, open@, 1);
                        }
                        let copied = res?;
                        if shared {
                            proof_decl! { let ghost old_memo = memo@; }
                            remember(memo, src.len(), current, copied);
                            proof! {
                                lemma_memo_remember(
                                    old_memo,
                                    memo@,
                                    s,
                                    self.buf(),
                                    current,
                                    copied,
                                );
                                lemma_remember_rel(recs, entry, old_memo, memo@, seen, current, copied);
                            };
                        }
                        proof! {
                            seen = seen_after(recs, seen, current);
                        };
                        Some(copied)
                    }
                }
            };
            proof! {
                if let Some(copied) = known {
                    assert(memo@[current as int] == Some(copied));
                    assert(current as int as NodeId == current);
                }
            }
            // Attach what is finished; close what has no child left; stop at the next child.
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    self.wf(),
                    self.grew_from(old(self)),
                    nodes_wf(recs, kids, bytes),
                    recs == src.recs@,
                    kids == src.kids@,
                    s == src.buf(),
                    count0 == old(self).count(),
                    entry == old(memo)@,
                    total == walk(src.recs(), src.kids(), old(memo)@, Set::empty(), root),
                    (current as int) < src.recs().len(),
                    memo@.len() == 0 || memo@.len() == src.recs().len(),
                    memo_below(memo@, self.count()),
                    memo_same(memo@, s, self.buf()),
                    memo_rel(recs, memo@, entry, seen),
                    forall|k: int| 0 <= k < open@.len() ==> frame_wf(recs, #[trigger] open@[k]),
                    open@.len() > 0 ==> open@[0].id == root,
                    finished is Some ==> (finished->Some_0 as int) < self.count(),
                    finished is None ==> open@.len() > 0,
                    left_of(recs, kids, open@) < m0,
                invariant_except_break
                    self.count() as int - count0 as int + left_walk(
                        recs,
                        kids,
                        entry,
                        seen,
                        open@,
                    ).0 as int == total.0 as int,
                    left_walk(recs, kids, entry, seen, open@).1 == total.1,
                    frames_ok(s, self.buf(), self.stack(), open@, if finished is Some {
                        1int
                    } else {
                        0int
                    }),
                    finished is Some ==> same_tree(s, fsrc, self.buf(), finished->Some_0),
                    finished is Some && open@.len() == 0 ==> fsrc == root,
                    finished is Some && open@.len() > 0 ==> fsrc == s.kids[frame_first(
                        s,
                        open@.last(),
                    ) + open@.last().next - 1],
                ensures
                    open@.len() > 0,
                    self.count() as int - count0 as int + rest_walk(
                        recs,
                        kids,
                        entry,
                        seen,
                        current,
                        open@,
                    ).0 as int == total.0 as int,
                    rest_walk(recs, kids, entry, seen, current, open@).1 == total.1,
                    tree_size(recs, kids, current) + left_of(recs, kids, open@) < m0,
                    frames_ok(s, self.buf(), self.stack(), open@, 1),
                    open@.len() > 0 ==> current == s.kids[frame_first(s, open@.last())
                        + open@.last().next - 1],
                decreases left_of(recs, kids, open@), open@.len(),
            ))]
            loop {
                if let Some(id) = finished {
                    if open.len() == 0 {
                        proof! {
                            assert(left_walk(recs, kids, entry, seen, open@) == (0nat, seen));
                        };
                        return Ok(id);
                    }
                    proof! {
                        lemma_frames_push(s, self.buf(), self.stack(), open@, id, fsrc);
                    }
                    self.push_child(id);
                }
                let at = open.len() - 1;
                let top = open[at];
                let kids_of_top = src.children(top.id);
                if top.next < kids_of_top.len() {
                    let child = kids_of_top[top.next];
                    proof_decl! { let ghost next = Open { id: top.id, next: (top.next + 1) as usize, base: top.base }; }
                    proof! {
                        lemma_frame_step(recs, kids, bytes, top, child);
                        lemma_frame_walk_step(recs, kids, bytes, entry, seen, top, child);
                        assert(open@.last() == top);
                        assert(open@.update(at as int, next).drop_last() =~= open@.drop_last());
                        assert(open@.update(at as int, next).last() == next);
                        lemma_left_walk_unfold(recs, kids, entry, seen, open@);
                        lemma_left_walk_unfold(
                            recs,
                            kids,
                            entry,
                            walk(recs, kids, entry, seen, child).1,
                            open@.update(at as int, next),
                        );
                        assert(open@.update(at as int, next).drop_last() =~= open@.drop_last());
                        lemma_frames_take(s, self.buf(), self.stack(), open@);
                        if at > 0 {
                            assert(open@.update(at as int, next)[0] == open@[0]);
                        }
                    }
                    open.set(
                        at,
                        Open {
                            id: top.id,
                            next: top.next + 1,
                            base: top.base,
                        },
                    );
                    current = child;
                    break;
                }
                proof! {
                    lemma_frame_done(recs, kids, top);
                    assert(open@.last() == top);
                    lemma_frame_walk_done(recs, kids, entry, seen, top);
                    lemma_left_walk_unfold(recs, kids, entry, seen, open@);
                }
                proof_decl! { let ghost count_a = self.count(); }
                proof_decl! { let ghost wa = self.buf(); }
                proof_decl! { let ghost stack_a = self.stack(); }
                proof_decl! { let ghost open_a = open@; }
                open.pop();
                let rec = *src.rec(top.id);
                let res = self.close(rec.meta & KIND_MASK == MAP, top.base, rec.start, rec.end);
                proof! {
                    lemma_memo_grows(memo@, s, wa, self.buf());
                }
                let copied = res?;
                proof! {
                    assert(rec_wf(recs, kids, bytes, top.id as int));
                    assert(open_a[at as int] == top);
                    assert(frame_ok(s, wa, stack_a, open_a, at as int, 0));
                    lemma_frames_close(s, wa, self.buf(), stack_a, open_a);
                    lemma_close_tree(s, wa, self.buf(), stack_a, open_a, copied);
                }
                proof_decl! { let ghost wb = self.buf(); }
                if rec.meta & SHARED != 0 {
                    self.share(copied);
                    proof! {
                        lemma_same_tree_grows(s, top.id, wb, self.buf(), copied);
                        lemma_frames_grows(s, wb, self.buf(), self.stack(), open@, 1);
                        lemma_memo_grows(memo@, s, wb, self.buf());
                    }
                    proof_decl! { let ghost old_memo = memo@; }
                    remember(memo, src.len(), top.id, copied);
                    proof! {
                        lemma_memo_remember(old_memo, memo@, s, self.buf(), top.id, copied);
                        lemma_remember_rel(recs, entry, old_memo, memo@, seen, top.id, copied);
                    };
                }
                proof! {
                    seen = seen_after(recs, seen, top.id);
                }
                finished = Some(copied);
                proof! {
                    fsrc = top.id;
                    if open@.len() > 0 {
                        let k = open@.len() - 1;
                        assert(frame_ok(s, wa, stack_a, open_a, k, 0));
                    }
                };
            }
        }
    }
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

/// A node's index in its tree's records.
pub type NodeId = u32;

/// A record's kind.
pub open spec fn kind_of(meta: u32) -> u32 {
    meta & 0b1111u32
}

/// The length of a record's written text.
pub open spec fn written_len(meta: u32) -> u32 {
    meta >> 5u32
}

/// A payload's two `u32`s: a collection's first child and length, a string's offset and length.
pub open spec fn pair_spec(payload: u64) -> (nat, nat) {
    (((payload >> 32u64) as u32) as nat, (payload as u32) as nat)
}

/// A sequence or a mapping.
pub open spec fn is_collection(kind: u32) -> bool {
    kind == SEQ || kind == MAP
}

/// A string or a date-time: a range of the text buffer.
pub open spec fn is_text(kind: u32) -> bool {
    kind == STR || kind == DATETIME
}

/// How many ids a collection's children slice holds: a mapping's key and value alternate.
pub open spec fn child_count(rec: Rec) -> nat {
    if kind_of(rec.meta) == MAP {
        2 * pair_spec(rec.payload).1
    } else {
        pair_spec(rec.payload).1
    }
}

/// `len` bytes of `bytes` from `off`, starting and ending on a char boundary: a `&str` of it.
pub open spec fn text_range(bytes: Seq<u8>, off: int, len: int) -> bool {
    &&& 0 <= off && 0 <= len && off + len <= bytes.len()
    &&& is_char_boundary(bytes, off)
    &&& is_char_boundary(bytes, off + len)
}

/// Record `id` is in bounds: a known kind; a collection with no written text; a boolean's payload 0 or 1, a null's 0; a collection's children in the children buffer, each
/// lower than `id`; a string's range and the written text's on char boundaries of the text.
pub open spec fn rec_wf(recs: Seq<Rec>, kids: Seq<NodeId>, bytes: Seq<u8>, id: int) -> bool {
    let rec = recs[id];
    &&& kind_of(rec.meta) <= MAP
    &&& is_collection(kind_of(rec.meta)) ==> {
        &&& pair_spec(rec.payload).0 + child_count(rec) <= kids.len()
        &&& forall|k: int|
            pair_spec(rec.payload).0 <= k < pair_spec(rec.payload).0 + child_count(rec)
                ==> #[trigger] kids[k] < id
    }
    &&& is_text(kind_of(rec.meta)) ==> text_range(
        bytes,
        pair_spec(rec.payload).0 as int,
        pair_spec(rec.payload).1 as int,
    )
    &&& is_collection(kind_of(rec.meta)) ==> rec.written == NO_WRITTEN
    &&& kind_of(rec.meta) == BOOL ==> rec.payload <= 1
    &&& kind_of(rec.meta) == NULL ==> rec.payload == 0
    &&& rec.written != NO_WRITTEN ==> text_range(
        bytes,
        rec.written as int,
        written_len(rec.meta) as int,
    )
}

/// A tree's buffers in bounds (`Tree::wf` of #2605): every id, child index and text offset fits
/// a `u32`, and every record is [`rec_wf`].
pub open spec fn nodes_wf(recs: Seq<Rec>, kids: Seq<NodeId>, bytes: Seq<u8>) -> bool {
    &&& recs.len() <= u32::MAX
    &&& kids.len() < u32::MAX
    &&& bytes.len() < u32::MAX
    &&& forall|id: int| 0 <= id < recs.len() ==> #[trigger] rec_wf(recs, kids, bytes, id)
}

/// A record's kind, shared bit and written length never overlap: each reads back as written.
pub(crate) proof fn lemma_meta(kind: u32, shared: u32, len: u32)
    by (bit_vector)
    requires
        kind <= 15,
        shared == 0 || shared == 16,
        len <= 0x7FF_FFFF,
    ensures
        (kind | shared | (len << 5u32)) & 0b1111u32 == kind,
        (kind | shared | (len << 5u32)) & 16u32 == shared,
        (kind | shared | (len << 5u32)) >> 5u32 == len,
{
}

/// Setting the shared bit keeps the kind and the written length.
proof fn lemma_share(meta: u32)
    by (bit_vector)
    ensures
        (meta | 16u32) & 0b1111u32 == meta & 0b1111u32,
        (meta | 16u32) >> 5u32 == meta >> 5u32,
{
}

/// [`pack`] then [`pair`] is the identity.
pub(crate) proof fn lemma_pack(first: u32, len: u32)
    by (bit_vector)
    ensures
        ((((first as u64) << 32u64) | (len as u64)) >> 32u64) as u32 == first,
        (((first as u64) << 32u64) | (len as u64)) as u32 == len,
{
}

/// A char boundary of a text stays one when text is appended.
proof fn lemma_boundary_append(a: Seq<char>, b: Seq<char>, i: int)
    requires
        0 <= i <= encode_utf8(a).len(),
        is_char_boundary(encode_utf8(a), i),
    ensures
        is_char_boundary(encode_utf8(a + b), i),
{
    let (ea, eb) = (encode_utf8(a), encode_utf8(b));
    encode_utf8_concat(a, b);
    encode_utf8_valid_utf8(a);
    encode_utf8_valid_utf8(b);
    encode_utf8_valid_utf8(a + b);
    let whole = encode_utf8(a + b);
    if i < ea.len() {
        is_char_boundary_iff_not_is_continuation_byte(ea, i);
        is_char_boundary_iff_not_is_continuation_byte(whole, i);
    } else if eb.len() == 0 {
        is_char_boundary_start_end_of_seq(whole);
    } else {
        is_char_boundary_start_end_of_seq(eb);
        is_char_boundary_iff_not_is_continuation_byte(eb, 0);
        is_char_boundary_iff_not_is_continuation_byte(whole, i);
        assert(whole[i] == eb[0]);
    }
}

/// A char boundary at or after `off`, itself a boundary, is one of the text from `off`.
proof fn lemma_boundary_suffix(bytes: Seq<u8>, off: int, j: int)
    requires
        valid_utf8(bytes),
        0 <= off <= j <= bytes.len(),
        is_char_boundary(bytes, off),
        is_char_boundary(bytes, j),
    ensures
        valid_utf8(bytes.subrange(off, bytes.len() as int)),
        is_char_boundary(bytes.subrange(off, bytes.len() as int), j - off),
{
    valid_utf8_split(bytes, off);
    let rest = bytes.subrange(off, bytes.len() as int);
    if j < bytes.len() {
        is_char_boundary_iff_not_is_continuation_byte(bytes, j);
        is_char_boundary_iff_not_is_continuation_byte(rest, j - off);
        assert(rest[j - off] == bytes[j]);
    } else {
        is_char_boundary_start_end_of_seq(rest);
    }
}

/// Appending `b` keeps every range of `a`'s text, and adds `b`'s own.
proof fn lemma_append(a: Seq<char>, b: Seq<char>)
    ensures
        encode_utf8(a + b) == encode_utf8(a) + encode_utf8(b),
        forall|off: int, len: int| #[trigger]
            text_range(encode_utf8(a), off, len) ==> text_range(encode_utf8(a + b), off, len),
        text_range(encode_utf8(a + b), encode_utf8(a).len() as int, encode_utf8(b).len() as int),
{
    encode_utf8_concat(a, b);
    encode_utf8_valid_utf8(a);
    encode_utf8_valid_utf8(a + b);
    assert forall|off: int, len: int| #[trigger]
        text_range(encode_utf8(a), off, len) implies text_range(encode_utf8(a + b), off, len) by {
        lemma_boundary_append(a, b, off);
        lemma_boundary_append(a, b, off + len);
    }
    is_char_boundary_start_end_of_seq(encode_utf8(a));
    lemma_boundary_append(a, b, encode_utf8(a).len() as int);
    is_char_boundary_start_end_of_seq(encode_utf8(a + b));
}

impl Nodes {
    /// The records, children and text are in bounds.
    #[verifier::type_invariant]
    spec fn inv(&self) -> bool {
        nodes_wf(self.recs@, self.kids@, encode_utf8(self.text@))
    }

    /// The records.
    pub(crate) closed spec fn recs(&self) -> Seq<Rec> {
        self.recs@
    }

    /// The children buffer.
    pub(crate) closed spec fn kids(&self) -> Seq<NodeId> {
        self.kids@
    }

    /// The text buffer's bytes.
    pub(crate) closed spec fn bytes(&self) -> Seq<u8> {
        encode_utf8(self.text@)
    }

    /// The three buffers.
    pub(crate) open spec fn buf(&self) -> Buf {
        Buf { recs: self.recs(), kids: self.kids(), bytes: self.bytes() }
    }

    /// The buffers of any nodes are in bounds.
    pub(crate) proof fn lemma_wf(tracked &self)
        ensures
            self.buf().wf(),
    {
        use_type_invariant(self);
    }
}

/// Two records are the same but for the shared bit: the payload, the marks, the written text's
/// place, and the kind and written length in `meta`.
pub open spec fn same_core(a: Rec, b: Rec) -> bool {
    &&& a.payload == b.payload
    &&& a.start == b.start
    &&& a.end == b.end
    &&& a.written == b.written
    &&& kind_of(a.meta) == kind_of(b.meta)
    &&& written_len(a.meta) == written_len(b.meta)
}

/// The buffers `b` are the buffers `a` with more written after: every record is the same but
/// for its shared bit, and the children and the text are `a`'s followed by more. What a node
/// reads, in `a`, it reads the same in `b`.
pub open spec fn grows(
    ar: Seq<Rec>,
    ak: Seq<NodeId>,
    ab: Seq<u8>,
    br: Seq<Rec>,
    bk: Seq<NodeId>,
    bb: Seq<u8>,
) -> bool {
    &&& ar.len() <= br.len()
    &&& forall|i: int| 0 <= i < ar.len() ==> same_core(#[trigger] ar[i], br[i])
    &&& ak.len() <= bk.len()
    &&& forall|i: int| 0 <= i < ak.len() ==> (#[trigger] ak[i]) == bk[i]
    &&& ab.len() <= bb.len()
    &&& forall|i: int| 0 <= i < ab.len() ==> (#[trigger] ab[i]) == bb[i]
}

/// `grows` is reflexive.
pub(crate) proof fn lemma_grows_refl(r: Seq<Rec>, k: Seq<NodeId>, b: Seq<u8>)
    ensures
        grows(r, k, b, r, k, b),
{
}

/// `grows` is transitive.
pub(crate) proof fn lemma_grows_trans(
    ar: Seq<Rec>,
    ak: Seq<NodeId>,
    ab: Seq<u8>,
    br: Seq<Rec>,
    bk: Seq<NodeId>,
    bb: Seq<u8>,
    cr: Seq<Rec>,
    ck: Seq<NodeId>,
    cb: Seq<u8>,
)
    requires
        grows(ar, ak, ab, br, bk, bb),
        grows(br, bk, bb, cr, ck, cb),
    ensures
        grows(ar, ak, ab, cr, ck, cb),
{
    assert forall|i: int| 0 <= i < ar.len() implies same_core(#[trigger] ar[i], cr[i]) by {
        assert(same_core(ar[i], br[i]));
        assert(same_core(br[i], cr[i]));
    }
    assert forall|i: int| 0 <= i < ak.len() implies (#[trigger] ak[i]) == ck[i] by {
        assert(ak[i] == bk[i]);
    }
    assert forall|i: int| 0 <= i < ab.len() implies (#[trigger] ab[i]) == cb[i] by {
        assert(ab[i] == bb[i]);
    }
}

/// The text of a string or date-time with this payload.
pub open spec fn text_of(bytes: Seq<u8>, payload: u64) -> Seq<u8> {
    bytes.subrange(
        pair_spec(payload).0 as int,
        (pair_spec(payload).0 + pair_spec(payload).1) as int,
    )
}

/// The written text of a record that has some.
pub open spec fn written_text(bytes: Seq<u8>, rec: Rec) -> Seq<u8> {
    bytes.subrange(rec.written as int, (rec.written + written_len(rec.meta)) as int)
}

impl Buf {
    /// The buffers are in bounds.
    pub(crate) open spec fn wf(self) -> bool {
        nodes_wf(self.recs, self.kids, self.bytes)
    }

    /// `o` is these with more written after.
    pub(crate) open spec fn grows_to(self, o: Buf) -> bool {
        grows(self.recs, self.kids, self.bytes, o.recs, o.kids, o.bytes)
    }
}

/// `n` as it reads in `a` (`id`) and in `b` (`c`): the same kind and marks, the same text if it
/// has some, the same payload bits if it is a scalar without text, and the same written text.
/// The shared bit and where a text lies in its buffer are not compared.
pub open spec fn same_node(s: Buf, id: NodeId, w: Buf, c: NodeId) -> bool {
    let a = s.recs[id as int];
    let b = w.recs[c as int];
    &&& kind_of(a.meta) == kind_of(b.meta)
    &&& a.start == b.start
    &&& a.end == b.end
    &&& is_text(kind_of(a.meta)) ==> text_of(s.bytes, a.payload) == text_of(w.bytes, b.payload)
    &&& (!is_text(kind_of(a.meta)) && !is_collection(kind_of(a.meta))) ==> a.payload == b.payload
    &&& (a.written == NO_WRITTEN) == (b.written == NO_WRITTEN)
    &&& a.written != NO_WRITTEN ==> {
        &&& written_len(a.meta) == written_len(b.meta)
        &&& written_text(s.bytes, a) == written_text(w.bytes, b)
    }
}

/// The subtree of `s` at `id` and the one of `w` at `c` have the same records, in the same shape:
/// each node `same_node`, each collection with as many children, pairwise the same.
pub open spec fn same_tree(s: Buf, id: NodeId, w: Buf, c: NodeId) -> bool
    decreases id,
{
    &&& (id as int) < s.recs.len()
    &&& (c as int) < w.recs.len()
    &&& same_node(s, id, w, c)
    &&& is_collection(kind_of(s.recs[id as int].meta)) ==> {
        &&& child_count(s.recs[id as int]) == child_count(w.recs[c as int])
        &&& forall|x: int|
            pair_spec(s.recs[id as int].payload).0 <= x < pair_spec(s.recs[id as int].payload).0
                + child_count(s.recs[id as int]) ==> {
                let y = x - pair_spec(s.recs[id as int].payload).0 + pair_spec(
                    w.recs[c as int].payload,
                ).0;
                (x < s.kids.len() && 0 <= y < w.kids.len() && #[trigger] s.kids[x] < id)
                    ==> same_tree(s, s.kids[x], w, w.kids[y])
            }
    }
}

/// A node's subtree is the same as itself.
pub(crate) proof fn lemma_same_tree_refl(s: Buf, id: NodeId)
    requires
        (id as int) < s.recs.len(),
        s.wf(),
    ensures
        same_tree(s, id, s, id),
    decreases id,
{
    assert(rec_wf(s.recs, s.kids, s.bytes, id as int));
    let a = s.recs[id as int];
    if is_collection(kind_of(a.meta)) {
        assert forall|x: int|
            pair_spec(a.payload).0 <= x < pair_spec(a.payload).0 + child_count(a) && x
                < s.kids.len() && #[trigger] s.kids[x] < id implies same_tree(
            s,
            s.kids[x],
            s,
            s.kids[x],
        ) by {
            lemma_same_tree_refl(s, s.kids[x]);
        }
    }
}

/// What `same_tree` says of a node still holds after the buffers grow.
#[verifier::allow(assert_forall_implication)]
pub(crate) proof fn lemma_same_tree_grows(s: Buf, id: NodeId, wa: Buf, wb: Buf, c: NodeId)
    requires
        wa.wf(),
        wa.grows_to(wb),
        same_tree(s, id, wa, c),
    ensures
        same_tree(s, id, wb, c),
    decreases id,
{
    assert(rec_wf(wa.recs, wa.kids, wa.bytes, c as int));
    assert(same_core(wa.recs[c as int], wb.recs[c as int]));
    let a = s.recs[id as int];
    let b = wa.recs[c as int];
    let b2 = wb.recs[c as int];
    assert(wb.recs.len() >= wa.recs.len());
    if is_text(kind_of(a.meta)) {
        assert(text_of(wb.bytes, b.payload) =~= text_of(wa.bytes, b.payload));
    }
    if b.written != NO_WRITTEN {
        assert(written_text(wb.bytes, b2) =~= written_text(wa.bytes, b));
    }
    assert(same_node(s, id, wb, c));
    if is_collection(kind_of(a.meta)) {
        assert forall|x: int|
            pair_spec(a.payload).0 <= x < pair_spec(a.payload).0 + child_count(a) implies {
            let y = x - pair_spec(a.payload).0 + pair_spec(b2.payload).0;
            (x < s.kids.len() && 0 <= y < wb.kids.len() && #[trigger] s.kids[x] < id) ==> same_tree(
                s,
                s.kids[x],
                wb,
                wb.kids[y],
            )
        } by {
            let y = x - pair_spec(a.payload).0 + pair_spec(b2.payload).0;
            if x < s.kids.len() && 0 <= y < wb.kids.len() && s.kids[x] < id {
                assert(y < wa.kids.len());
                assert(wa.kids[y] == wb.kids[y]);
                lemma_same_tree_grows(s, s.kids[x], wa, wb, wa.kids[y]);
            }
        }
    }
}

/// The kind a scalar's bits are written as.
pub(crate) open spec fn bits_kind(bits: Bits) -> u32 {
    match bits {
        Bits::Null => NULL,
        Bits::Bool(_) => BOOL,
        Bits::Int(_) => INT,
        Bits::Float(_) => FLOAT,
    }
}

/// The payload a scalar's bits are written as.
pub(crate) open spec fn bits_payload(bits: Bits) -> u64 {
    match bits {
        Bits::Null => 0,
        Bits::Bool(flag) => if flag {
            1
        } else {
            0
        },
        Bits::Int(bits) => bits,
        Bits::Float(bits) => bits,
    }
}

impl Writer {
    /// The invariant every method keeps: the buffers are [`nodes_wf`], and every child on the
    /// stack is a node already written.
    pub(crate) closed spec fn wf(&self) -> bool {
        &&& nodes_wf(self.recs@, self.kids@, encode_utf8(self.text@))
        &&& forall|i: int|
            0 <= i < self.stack@.len() ==> #[trigger] self.stack@[i] < self.recs@.len()
    }

    /// A well-formed writer's buffers are in bounds.
    pub(crate) broadcast proof fn lemma_wf(&self)
        requires
            #[trigger] self.wf(),
        ensures
            self.buf().wf(),
            self.count() == self.buf().recs.len(),
            forall|i: int|
                0 <= i < self.stack().len() ==> #[trigger] self.stack()[i] < self.count(),
    {
    }

    /// The nodes written so far.
    pub(crate) closed spec fn count(&self) -> nat {
        self.recs@.len()
    }

    /// The text buffer's bytes.
    pub(crate) closed spec fn bytes(&self) -> Seq<u8> {
        encode_utf8(self.text@)
    }

    /// The records.
    pub(crate) closed spec fn recs(&self) -> Seq<Rec> {
        self.recs@
    }

    /// The children buffer.
    pub(crate) closed spec fn kids(&self) -> Seq<NodeId> {
        self.kids@
    }

    /// The three buffers.
    pub(crate) open spec fn buf(&self) -> Buf {
        Buf { recs: self.recs(), kids: self.kids(), bytes: self.bytes() }
    }

    /// What this writer wrote, `before` had written already, unchanged but for shared bits.
    pub(crate) open spec fn grew_from(&self, before: &Writer) -> bool {
        before.buf().grows_to(self.buf())
    }

    /// The children of the collections open, on the scratch stack.
    pub(crate) closed spec fn stack(&self) -> Seq<NodeId> {
        self.stack@
    }

    /// A range [`Self::push_text`] returned: on char boundaries of the text.
    pub(crate) open spec fn text_at(&self, range: (u32, u32)) -> bool {
        text_range(self.bytes(), range.0 as int, range.1 as int)
    }
}

/// `memo` holds a copy of the node `i`.
pub open spec fn holds(memo: Seq<Option<NodeId>>, i: int) -> bool {
    0 <= i < memo.len() && memo[i] is Some
}

/// The walk finds the copy of `id`: `id` is shared, and `entry`, the memo the copy began with, or
/// an earlier step of the walk (`seen`, the shared nodes it has copied) holds its copy.
pub open spec fn found(
    recs: Seq<Rec>,
    entry: Seq<Option<NodeId>>,
    seen: Set<int>,
    id: NodeId,
) -> bool {
    &&& (id as int) < recs.len()
    &&& recs[id as int].meta & SHARED != 0
    &&& (holds(entry, id as int) || seen.contains(id as int))
}

/// `seen` once the walk has copied `id`: a shared node is then in the memo, any other is not.
pub open spec fn seen_after(recs: Seq<Rec>, seen: Set<int>, id: NodeId) -> Set<int> {
    if (id as int) < recs.len() && recs[id as int].meta & SHARED != 0 {
        seen.insert(id as int)
    } else {
        seen
    }
}

/// The walk of copying `id`, written from the source alone: the records it writes, and the
/// shared nodes it has copied by then. A node found costs nothing, so a shared node costs its
/// subtree once, and no more however many places read it; any other node is copied each time it
/// is read. A collection is copied after its children, and a shared node enters `seen` then.
pub open spec fn walk(
    recs: Seq<Rec>,
    kids: Seq<NodeId>,
    entry: Seq<Option<NodeId>>,
    seen: Set<int>,
    id: NodeId,
) -> (nat, Set<int>)
    decreases 2 * (id as int) + 1, 1int,
{
    if found(recs, entry, seen, id) {
        (0, seen)
    } else if (id as int) < recs.len() && is_collection(kind_of(recs[id as int].meta)) {
        let (c, s) = kids_walk(
            recs,
            kids,
            entry,
            seen,
            id,
            pair_spec(recs[id as int].payload).0 as int,
            (pair_spec(recs[id as int].payload).0 + child_count(recs[id as int])) as int,
        );
        (1 + c, seen_after(recs, s, id))
    } else {
        (1, seen_after(recs, seen, id))
    }
}

/// The walk of copying the children `from..to` of the collection `bound`, one after another.
pub open spec fn kids_walk(
    recs: Seq<Rec>,
    kids: Seq<NodeId>,
    entry: Seq<Option<NodeId>>,
    seen: Set<int>,
    bound: NodeId,
    from: int,
    to: int,
) -> (nat, Set<int>)
    decreases
            2 * (bound as int),
            if from < to {
                to - from
            } else {
                0int
            },
{
    if 0 <= from && from < to && from < kids.len() {
        let (c1, s1) = if kids[from] < bound {
            walk(recs, kids, entry, seen, kids[from])
        } else {
            (0nat, seen)
        };
        let (c2, s2) = kids_walk(recs, kids, entry, s1, bound, from + 1, to);
        (c1 + c2, s2)
    } else {
        (0, seen)
    }
}

/// What a frame has left to do: its children from `next`, then the copy of the collection.
spec fn frame_walk(
    recs: Seq<Rec>,
    kids: Seq<NodeId>,
    entry: Seq<Option<NodeId>>,
    seen: Set<int>,
    f: Open,
) -> (nat, Set<int>) {
    if (f.id as int) < recs.len() {
        let (c, s) = kids_walk(
            recs,
            kids,
            entry,
            seen,
            f.id,
            (pair_spec(recs[f.id as int].payload).0 + f.next) as int,
            (pair_spec(recs[f.id as int].payload).0 + child_count(recs[f.id as int])) as int,
        );
        (1 + c, seen_after(recs, s, f.id))
    } else {
        (1, seen)
    }
}

/// What every open frame has left to do, the innermost first.
spec fn left_walk(
    recs: Seq<Rec>,
    kids: Seq<NodeId>,
    entry: Seq<Option<NodeId>>,
    seen: Set<int>,
    open: Seq<Open>,
) -> (nat, Set<int>)
    decreases open.len(),
{
    if open.len() == 0 {
        (0, seen)
    } else {
        let (c1, s1) = frame_walk(recs, kids, entry, seen, open.last());
        let (c2, s2) = left_walk(recs, kids, entry, s1, open.drop_last());
        (c1 + c2, s2)
    }
}

/// What is left to do with `current` about to be read and `open` frames waiting.
spec fn rest_walk(
    recs: Seq<Rec>,
    kids: Seq<NodeId>,
    entry: Seq<Option<NodeId>>,
    seen: Set<int>,
    current: NodeId,
    open: Seq<Open>,
) -> (nat, Set<int>) {
    let (c1, s1) = walk(recs, kids, entry, seen, current);
    let (c2, s2) = left_walk(recs, kids, entry, s1, open);
    (c1 + c2, s2)
}

/// `memo` holds a copy of exactly the nodes `entry` held and the walk has copied.
pub open spec fn memo_rel(
    recs: Seq<Rec>,
    memo: Seq<Option<NodeId>>,
    entry: Seq<Option<NodeId>>,
    seen: Set<int>,
) -> bool {
    forall|i: int|
        0 <= i < recs.len() ==> (#[trigger] holds(memo, i)) == (holds(entry, i) || seen.contains(i))
}

/// `remember` adds the copy of `id`, as the walk does.
proof fn lemma_remember_rel(
    recs: Seq<Rec>,
    entry: Seq<Option<NodeId>>,
    old_memo: Seq<Option<NodeId>>,
    new_memo: Seq<Option<NodeId>>,
    seen: Set<int>,
    id: NodeId,
    copied: NodeId,
)
    requires
        (id as int) < recs.len(),
        old_memo.len() == 0 || old_memo.len() == recs.len(),
        new_memo.len() == recs.len(),
        forall|i: int|
            0 <= i < recs.len() ==> #[trigger] new_memo[i] == if i == id as int {
                Some(copied)
            } else if old_memo.len() == 0 {
                None
            } else {
                old_memo[i]
            },
        memo_rel(recs, old_memo, entry, seen),
    ensures
        memo_rel(recs, new_memo, entry, seen.insert(id as int)),
{
    assert forall|i: int| 0 <= i < recs.len() implies (#[trigger] holds(new_memo, i)) == (holds(
        entry,
        i,
    ) || seen.insert(id as int).contains(i)) by {
        if i != id as int {
            assert(holds(old_memo, i) == (holds(entry, i) || seen.contains(i)));
        }
    }
}

/// A frame with a child left: the child's walk, then the frame's walk after it.
proof fn lemma_frame_walk_step(
    recs: Seq<Rec>,
    kids: Seq<NodeId>,
    bytes: Seq<u8>,
    entry: Seq<Option<NodeId>>,
    seen: Set<int>,
    f: Open,
    child: NodeId,
)
    requires
        nodes_wf(recs, kids, bytes),
        frame_wf(recs, f),
        f.next < child_count(recs[f.id as int]),
        child == kids[pair_spec(recs[f.id as int].payload).0 + f.next],
    ensures
        ({
            let (c1, s1) = walk(recs, kids, entry, seen, child);
            let next = Open { id: f.id, next: (f.next + 1) as usize, base: f.base };
            frame_walk(recs, kids, entry, seen, f) == (
                (c1 + frame_walk(recs, kids, entry, s1, next).0) as nat,
                frame_walk(recs, kids, entry, s1, next).1,
            )
        }),
{
    assert(rec_wf(recs, kids, bytes, f.id as int));
}

/// The frames' walk is the innermost's, then the rest's.
proof fn lemma_left_walk_unfold(
    recs: Seq<Rec>,
    kids: Seq<NodeId>,
    entry: Seq<Option<NodeId>>,
    seen: Set<int>,
    open: Seq<Open>,
)
    requires
        open.len() > 0,
    ensures
        left_walk(recs, kids, entry, seen, open) == ({
            let (c1, s1) = frame_walk(recs, kids, entry, seen, open.last());
            let (c2, s2) = left_walk(recs, kids, entry, s1, open.drop_last());
            ((c1 + c2) as nat, s2)
        }),
{
}

/// A frame with no child left only copies its collection.
proof fn lemma_frame_walk_done(
    recs: Seq<Rec>,
    kids: Seq<NodeId>,
    entry: Seq<Option<NodeId>>,
    seen: Set<int>,
    f: Open,
)
    requires
        frame_wf(recs, f),
        f.next >= child_count(recs[f.id as int]),
    ensures
        frame_walk(recs, kids, entry, seen, f) == (1nat, seen_after(recs, seen, f.id)),
{
}

/// A node not found, which is a collection, is its frame with no child read.
proof fn lemma_walk_open(
    recs: Seq<Rec>,
    kids: Seq<NodeId>,
    entry: Seq<Option<NodeId>>,
    seen: Set<int>,
    id: NodeId,
)
    requires
        (id as int) < recs.len(),
        !found(recs, entry, seen, id),
        is_collection(kind_of(recs[id as int].meta)),
    ensures
        walk(recs, kids, entry, seen, id) == frame_walk(
            recs,
            kids,
            entry,
            seen,
            Open { id, next: 0, base: 0 },
        ),
{
}

/// Every copy `memo` holds is a node below `n`.
pub open spec fn memo_below(memo: Seq<Option<NodeId>>, n: nat) -> bool {
    forall|i: int|
        0 <= i < memo.len() ==> (#[trigger] memo[i]) is Some ==> (memo[i]->Some_0 as int) < n
}

/// The nodes the unfolded tree under `id` has: 1 for a scalar, and 1 plus its children's (a
/// shared node counted at each place it is read) for a collection. Total: a child that is not
/// lower than `bound`, or not in the buffers, counts 0, which a well-formed tree never has
/// (`nodes_wf`), and which makes the recursion end on the id alone.
pub open spec fn tree_size(recs: Seq<Rec>, kids: Seq<NodeId>, id: NodeId) -> nat
    decreases 2 * (id as int) + 1, 0int,
{
    if (id as int) < recs.len() && is_collection(kind_of(recs[id as int].meta)) {
        1 + kids_size(
            recs,
            kids,
            id,
            pair_spec(recs[id as int].payload).0 as int,
            (pair_spec(recs[id as int].payload).0 + child_count(recs[id as int])) as int,
        )
    } else {
        1
    }
}

/// The unfolded sizes of the children `from..to` of the collection `bound`.
pub open spec fn kids_size(
    recs: Seq<Rec>,
    kids: Seq<NodeId>,
    bound: NodeId,
    from: int,
    to: int,
) -> nat
    decreases
            2 * (bound as int),
            if from < to {
                to - from
            } else {
                0int
            },
{
    if 0 <= from && from < to && from < kids.len() {
        (if kids[from] < bound {
            tree_size(recs, kids, kids[from])
        } else {
            0
        }) + kids_size(recs, kids, bound, from + 1, to)
    } else {
        0
    }
}

/// What a frame of the walk has left to copy: its children from `next` on.
spec fn frame_left(recs: Seq<Rec>, kids: Seq<NodeId>, f: Open) -> nat {
    if (f.id as int) < recs.len() {
        kids_size(
            recs,
            kids,
            f.id,
            (pair_spec(recs[f.id as int].payload).0 + f.next) as int,
            (pair_spec(recs[f.id as int].payload).0 + child_count(recs[f.id as int])) as int,
        )
    } else {
        0
    }
}

/// What every open frame has left to copy.
spec fn left_of(recs: Seq<Rec>, kids: Seq<NodeId>, open: Seq<Open>) -> nat
    decreases open.len(),
{
    if open.len() == 0 {
        0
    } else {
        frame_left(recs, kids, open.last()) + left_of(recs, kids, open.drop_last())
    }
}

/// A frame reads a collection of the source, `next` children in.
spec fn frame_wf(recs: Seq<Rec>, f: Open) -> bool {
    &&& (f.id as int) < recs.len()
    &&& is_collection(kind_of(recs[f.id as int].meta))
    &&& f.next <= child_count(recs[f.id as int])
}

/// A collection's unfolded size is one more than its children's, and every node's is at least
/// one: where the pending root and an open frame meet.
proof fn lemma_size_unfold(recs: Seq<Rec>, kids: Seq<NodeId>, bytes: Seq<u8>, id: NodeId)
    requires
        nodes_wf(recs, kids, bytes),
        (id as int) < recs.len(),
    ensures
        tree_size(recs, kids, id) >= 1,
        is_collection(kind_of(recs[id as int].meta)) ==> tree_size(recs, kids, id) == 1
            + frame_left(recs, kids, Open { id, next: 0, base: 0 }),
{
}

/// A frame with a child left: the child's size and the frame's left after it make the frame's
/// left before.
proof fn lemma_frame_step(recs: Seq<Rec>, kids: Seq<NodeId>, bytes: Seq<u8>, f: Open, child: NodeId)
    requires
        nodes_wf(recs, kids, bytes),
        frame_wf(recs, f),
        f.next < child_count(recs[f.id as int]),
        child == kids[pair_spec(recs[f.id as int].payload).0 + f.next],
    ensures
        child < f.id,
        frame_left(recs, kids, f) == tree_size(recs, kids, child) + frame_left(
            recs,
            kids,
            Open { id: f.id, next: (f.next + 1) as usize, base: f.base },
        ),
{
    assert(rec_wf(recs, kids, bytes, f.id as int));
}

/// A frame with no child left has nothing left.
proof fn lemma_frame_done(recs: Seq<Rec>, kids: Seq<NodeId>, f: Open)
    requires
        frame_wf(recs, f),
        f.next >= child_count(recs[f.id as int]),
    ensures
        frame_left(recs, kids, f) == 0,
{
}

/// Every copy `memo` holds is a copy of its source node: the same subtree.
pub open spec fn memo_same(memo: Seq<Option<NodeId>>, s: Buf, w: Buf) -> bool {
    forall|i: int|
        0 <= i < memo.len() ==> (#[trigger] memo[i]) is Some ==> same_tree(
            s,
            i as NodeId,
            w,
            memo[i]->Some_0,
        )
}

/// `memo_same` still holds after the buffers grow.
#[verifier::allow(assert_forall_implication)]
pub(crate) proof fn lemma_memo_grows(memo: Seq<Option<NodeId>>, s: Buf, wa: Buf, wb: Buf)
    requires
        wa.wf(),
        wa.grows_to(wb),
        memo_same(memo, s, wa),
    ensures
        memo_same(memo, s, wb),
{
    assert forall|i: int| 0 <= i < memo.len() implies (#[trigger] memo[i]) is Some ==> same_tree(
        s,
        i as NodeId,
        wb,
        memo[i]->Some_0,
    ) by {
        if memo[i] is Some {
            lemma_same_tree_grows(s, i as NodeId, wa, wb, memo[i]->Some_0);
        }
    }
}

/// What a frame of the walk has copied: the children before its `next` (less `pend` while the
/// child it took is not on the stack yet) are on the writer's stack, from the frame's base to
/// the next frame's (or the stack's top), each a copy of the source's.
spec fn frame_ok(
    s: Buf,
    w: Buf,
    stack: Seq<NodeId>,
    open: Seq<Open>,
    k: int,
    pend_top: int,
) -> bool {
    let f = open[k];
    let pend = if k + 1 < open.len() {
        1int
    } else {
        pend_top
    };
    let first = pair_spec(s.recs[f.id as int].payload).0 as int;
    let end = if k + 1 < open.len() {
        open[k + 1].base as int
    } else {
        stack.len() as int
    };
    &&& f.next as int >= pend
    &&& end == f.base as int + f.next as int - pend
    &&& end <= stack.len()
    &&& k + 1 < open.len() ==> open[k + 1].id == s.kids[first + f.next as int - 1]
    &&& forall|p: int|
        f.base <= p < end ==> same_tree(s, s.kids[first + (p - f.base)], w, #[trigger] stack[p])
}

/// Every open frame's `frame_ok`; `pend_top` is 1 while the top frame's last child is not on the
/// stack, 0 once it is.
spec fn frames_ok(s: Buf, w: Buf, stack: Seq<NodeId>, open: Seq<Open>, pend_top: int) -> bool {
    forall|k: int| 0 <= k < open.len() ==> #[trigger] frame_ok(s, w, stack, open, k, pend_top)
}

/// The first child of the frame's collection in the source's children buffer.
spec fn frame_first(s: Buf, f: Open) -> int {
    pair_spec(s.recs[f.id as int].payload).0 as int
}

/// The frames' bases never fall, from the first frame to the last.
proof fn lemma_bases(s: Buf, w: Buf, stack: Seq<NodeId>, open: Seq<Open>, pend: int, i: int, j: int)
    requires
        frames_ok(s, w, stack, open, pend),
        0 <= i <= j < open.len(),
    ensures
        open[i].base <= open[j].base,
    decreases j - i,
{
    if i < j {
        assert(frame_ok(s, w, stack, open, i, pend));
        lemma_bases(s, w, stack, open, pend, i + 1, j);
    }
}

/// Frames' copies survive the writer growing.
proof fn lemma_frames_grows(
    s: Buf,
    wa: Buf,
    wb: Buf,
    stack: Seq<NodeId>,
    open: Seq<Open>,
    pend: int,
)
    requires
        wa.wf(),
        wa.grows_to(wb),
        frames_ok(s, wa, stack, open, pend),
    ensures
        frames_ok(s, wb, stack, open, pend),
{
    assert forall|k: int| 0 <= k < open.len() implies #[trigger] frame_ok(
        s,
        wb,
        stack,
        open,
        k,
        pend,
    ) by {
        assert(frame_ok(s, wa, stack, open, k, pend));
        let f = open[k];
        let first = frame_first(s, f);
        let end = if k + 1 < open.len() {
            open[k + 1].base as int
        } else {
            stack.len() as int
        };
        assert forall|p: int| f.base <= p < end implies same_tree(
            s,
            s.kids[first + (p - f.base)],
            wb,
            #[trigger] stack[p],
        ) by {
            lemma_same_tree_grows(s, s.kids[first + (p - f.base)], wa, wb, stack[p]);
        }
    }
}

/// The child just copied goes on the stack as the top frame's next child.
proof fn lemma_frames_push(
    s: Buf,
    w: Buf,
    stack: Seq<NodeId>,
    open: Seq<Open>,
    id: NodeId,
    fsrc: NodeId,
)
    requires
        open.len() > 0,
        frames_ok(s, w, stack, open, 1),
        same_tree(s, fsrc, w, id),
        fsrc == s.kids[frame_first(s, open.last()) + open.last().next - 1],
    ensures
        frames_ok(s, w, stack.push(id), open, 0),
{
    let m = open.len() as int;
    assert forall|k: int| 0 <= k < m implies #[trigger] frame_ok(
        s,
        w,
        stack.push(id),
        open,
        k,
        0,
    ) by {
        assert(frame_ok(s, w, stack, open, k, 1));
        let f = open[k];
        let first = frame_first(s, f);
        let end = if k + 1 < m {
            open[k + 1].base as int
        } else {
            stack.push(id).len() as int
        };
        assert forall|p: int| f.base <= p < end implies same_tree(
            s,
            s.kids[first + (p - f.base)],
            w,
            #[trigger] stack.push(id)[p],
        ) by {
            if p < stack.len() {
                assert(stack.push(id)[p] == stack[p]);
            } else {
                assert(k == m - 1);
                assert(stack.push(id)[p] == id);
            }
        }
    }
}

/// The top frame takes its next child: its `next` goes up by one, the child not on the stack yet.
proof fn lemma_frames_take(s: Buf, w: Buf, stack: Seq<NodeId>, open: Seq<Open>)
    requires
        open.len() > 0,
        open.last().next < usize::MAX,
        frames_ok(s, w, stack, open, 0),
    ensures
        frames_ok(
            s,
            w,
            stack,
            open.update(
                open.len() - 1,
                Open {
                    id: open.last().id,
                    next: (open.last().next + 1) as usize,
                    base: open.last().base,
                },
            ),
            1,
        ),
{
    let m = open.len() as int;
    let top = open.last();
    let open2 = open.update(
        m - 1,
        Open { id: top.id, next: (top.next + 1) as usize, base: top.base },
    );
    assert forall|k: int| 0 <= k < m implies #[trigger] frame_ok(s, w, stack, open2, k, 1) by {
        assert(frame_ok(s, w, stack, open, k, 0));
        if k < m - 1 {
            assert(open2[k] == open[k]);
            if k + 1 < m - 1 {
                assert(open2[k + 1] == open[k + 1]);
            } else {
                assert(open2[k + 1].base == open[k + 1].base);
            }
        } else {
            assert(open[m - 1] == top);
            assert(open2[m - 1] == Open {
                id: top.id,
                next: (top.next + 1) as usize,
                base: top.base,
            });
            let first = frame_first(s, top);
            assert forall|p: int| top.base <= p < stack.len() implies same_tree(
                s,
                s.kids[first + (p - top.base)],
                w,
                #[trigger] stack[p],
            ) by {}
        }
    }
}

/// A new frame, at the stack's top, takes the place of the one reading its collection.
proof fn lemma_frames_open(s: Buf, w: Buf, stack: Seq<NodeId>, open: Seq<Open>, f: Open)
    requires
        frames_ok(s, w, stack, open, 1),
        f.base == stack.len(),
        f.next == 0,
        (f.id as int) < s.recs.len(),
        open.len() > 0 ==> f.id == s.kids[frame_first(s, open.last()) + open.last().next - 1],
    ensures
        frames_ok(s, w, stack, open.push(f), 0),
{
    let m = open.len() as int;
    assert forall|k: int| 0 <= k <= m implies #[trigger] frame_ok(
        s,
        w,
        stack,
        open.push(f),
        k,
        0,
    ) by {
        if k < m {
            assert(frame_ok(s, w, stack, open, k, 1));
            assert(open.push(f)[k] == open[k]);
            if k + 1 < m {
                assert(open.push(f)[k + 1] == open[k + 1]);
            }
        }
    }
}

/// A frame with all its children copied closes: the stack falls to its base, and the frames
/// below keep what they had.
proof fn lemma_frames_close(s: Buf, wa: Buf, wb: Buf, stack: Seq<NodeId>, open: Seq<Open>)
    requires
        wa.wf(),
        wa.grows_to(wb),
        open.len() > 0,
        frames_ok(s, wa, stack, open, 0),
    ensures
        frames_ok(s, wb, stack.take(open.last().base as int), open.drop_last(), 1),
{
    let m = open.len() as int;
    let top = open.last();
    assert(frame_ok(s, wa, stack, open, m - 1, 0));
    let stack2 = stack.take(top.base as int);
    let open2 = open.drop_last();
    assert forall|k: int| 0 <= k < m - 1 implies #[trigger] frame_ok(
        s,
        wb,
        stack2,
        open2,
        k,
        1,
    ) by {
        assert(frame_ok(s, wa, stack, open, k, 0));
        lemma_bases(s, wa, stack, open, 0, k + 1, m - 1);
        assert(open2[k] == open[k]);
        if k + 1 < m - 1 {
            assert(open2[k + 1] == open[k + 1]);
        } else {
            assert(open[k + 1] == top);
        }
        let f = open[k];
        let first = frame_first(s, f);
        let end = if k + 1 < m - 1 {
            open[k + 1].base as int
        } else {
            top.base as int
        };
        assert forall|p: int| f.base <= p < end implies same_tree(
            s,
            s.kids[first + (p - f.base)],
            wb,
            #[trigger] stack2[p],
        ) by {
            assert(stack2[p] == stack[p]);
            lemma_same_tree_grows(s, s.kids[first + (p - f.base)], wa, wb, stack[p]);
        }
    }
}

/// A collection whose children are all copied, and closed over them, is a copy of the source's.
#[verifier::allow(assert_forall_implication)]
proof fn lemma_close_tree(s: Buf, wa: Buf, wb: Buf, stack: Seq<NodeId>, open: Seq<Open>, c: NodeId)
    requires
        wa.wf(),
        wa.grows_to(wb),
        open.len() > 0,
        frames_ok(s, wa, stack, open, 0),
        frame_wf(s.recs, open.last()),
        open.last().next == child_count(s.recs[open.last().id as int]),
        (c as int) < wb.recs.len(),
        ({
            let a = s.recs[open.last().id as int];
            let rec = wb.recs[c as int];
            &&& kind_of(rec.meta) == kind_of(a.meta)
            &&& rec.start == a.start
            &&& rec.end == a.end
            &&& rec.written == NO_WRITTEN
            &&& a.written == NO_WRITTEN
            &&& pair_spec(rec.payload).0 == wa.kids.len()
            &&& child_count(rec) == child_count(a)
            &&& wb.kids == wa.kids + stack.skip(open.last().base as int)
        }),
    ensures
        same_tree(s, open.last().id, wb, c),
{
    let m = open.len() as int;
    let top = open.last();
    assert(open[m - 1] == top);
    assert(frame_ok(s, wa, stack, open, m - 1, 0));
    let a = s.recs[top.id as int];
    let rec = wb.recs[c as int];
    let first = frame_first(s, top);
    assert(same_node(s, top.id, wb, c));
    assert forall|x: int|
        pair_spec(a.payload).0 <= x < pair_spec(a.payload).0 + child_count(a) implies {
        let y = x - pair_spec(a.payload).0 + pair_spec(rec.payload).0;
        (x < s.kids.len() && 0 <= y < wb.kids.len() && #[trigger] s.kids[x] < top.id) ==> same_tree(
            s,
            s.kids[x],
            wb,
            wb.kids[y],
        )
    } by {
        let y = x - pair_spec(a.payload).0 + pair_spec(rec.payload).0;
        if x < s.kids.len() && 0 <= y < wb.kids.len() && s.kids[x] < top.id {
            let p = top.base as int + (x - first);
            assert(wb.kids[y] == stack.skip(top.base as int)[x - first]);
            assert(wb.kids[y] == stack[p]);
            lemma_same_tree_grows(s, s.kids[x], wa, wb, stack[p]);
        }
    }
    assert(same_tree(s, top.id, wb, c));
}

/// `remember` keeps `memo_same`, given the copy it adds is one.
#[verifier::allow(assert_forall_implication)]
proof fn lemma_memo_remember(
    old_memo: Seq<Option<NodeId>>,
    new_memo: Seq<Option<NodeId>>,
    s: Buf,
    w: Buf,
    id: NodeId,
    copied: NodeId,
)
    requires
        memo_same(old_memo, s, w),
        same_tree(s, id, w, copied),
        old_memo.len() == 0 || old_memo.len() == s.recs.len(),
        new_memo.len() == s.recs.len(),
        (id as int) < s.recs.len(),
        forall|i: int|
            0 <= i < new_memo.len() ==> #[trigger] new_memo[i] == if i == id as int {
                Some(copied)
            } else if old_memo.len() == 0 {
                None
            } else {
                old_memo[i]
            },
    ensures
        memo_same(new_memo, s, w),
{
    assert forall|i: int| 0 <= i < new_memo.len() implies (#[trigger] new_memo[i]) is Some
        ==> same_tree(s, i as NodeId, w, new_memo[i]->Some_0) by {
        if new_memo[i] is Some {
            if i != id as int {
                assert(old_memo[i] == new_memo[i]);
            } else {
                assert(i as NodeId == id);
            }
        }
    }
}

} // verus!

impl Default for Nodes {
    fn default() -> Self {
        Self::new()
    }
}

impl Default for Writer {
    fn default() -> Self {
        Self::new()
    }
}

impl Nodes {
    /// The bytes the node buffers hold.
    #[cfg(test)]
    pub(crate) fn capacity_bytes(&self) -> usize {
        self.recs.capacity() * std::mem::size_of::<Rec>()
            + self.kids.capacity() * std::mem::size_of::<NodeId>()
            + self.text.capacity()
    }
}

#[cfg(target_pointer_width = "64")]
const _: () = assert!(std::mem::size_of::<Rec>() == 40);

// The layout of `meta`, which the proofs read from the literals: the kind in bits 0 to 3, the
// shared flag in bit 4, the written length in the 27 bits above.
const _: () = assert!(
    KIND_MASK == (1 << 4) - 1 && SHARED == 1 << 4 && MAX_WRITTEN == (1 << (32 - WRITTEN_SHIFT)) - 1
);
