//! Verus: proved in #4262
//!
//! The opentide marker (#4228, RFC 0041) by which deploy finds, on a tenant,
//! a rule it created but whose vendor id it did not record, and the matcher
//! a tenant's listing is read with.
//!
//! Where the marker is a description line, it is the description's last
//! non-empty line, trimmed: exactly `opentide: <uuid>`, the UUID in its
//! 8-4-4-4-12 hexadecimal shape. A line ends at `\n`, `\r\n` or a lone `\r`
//! ([`opentide_core::text::line_bounds`]). A marker line anywhere else, a line
//! that mentions the marker among other words, or a longer or cut UUID is not
//! one. Deploy writes the lowercase canonical UUID, and markers are compared
//! exactly: a UUID held in another case is not the rule's marker.
//!
//! Where the whole last line is matched instead (Rapid7), [`with_marker`]
//! writes the marker and [`final_line_uuid`] reads it: proved, it is
//! `final_marker`, and what the writer writes for a lowercase uuid reads back
//! as that uuid, whatever the description (`lemma_final_marker_read_back`).
//!
//! Proved with Verus (#4262, `.agents/skills/verus/SKILL.md`), for every text
//! and listing: [`description_uuid`] is `last_marker`, the plain reading of the
//! rule above, and what it gives is a piece of the text (`lemma_marker_within`);
//! a text that ends with the line [`description_line`] writes for a hyphenated
//! UUID, on a line of its own, reads back as that UUID, whatever the lines
//! before it (`lemma_marker_read_back`); [`ids_marked`] is `marked_ids`: every
//! rule that holds the UUID, no other, in listing order, each id once. A normal
//! build erases the specs and proofs.

#[cfg(verus_keep_ghost)]
use opentide_core::ids::shaped;
use opentide_core::ids::{is_canonical, is_hyphenated};
#[cfg(verus_keep_ghost)]
use opentide_core::text::{bounds_wf, is_break_byte, line_break_len};
use opentide_core::text::{cut, line_bounds};
#[cfg(verus_keep_ghost)]
use opentide_spec::{
    is_break_char, lemma_encode_scalar, lemma_encode_utf8_take, std_specs::trim_end,
    std_specs::trim_start, std_specs::trimmed,
};
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::char::is_white_space;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;
#[cfg(verus_keep_ghost)]
use vstd::utf8::{
    decode_utf8, decode_utf8_encode_utf8, encode_scalar, encode_utf8, encode_utf8_concat,
    encode_utf8_decode_utf8, encode_utf8_valid_utf8, is_ascii_chars, is_ascii_chars_encode_utf8,
    is_char_boundary, is_char_boundary_iff_not_is_continuation_byte,
    is_char_boundary_start_end_of_seq, valid_utf8_split,
};

/// What a marker line starts with.
#[verus_verify]
pub const DESCRIPTION_MARKER: &str = "opentide: ";

/// The marker line of the rule called *uuid*: `opentide: <uuid>`.
#[must_use]
#[verus_spec(r => ensures r@ == marker_line(uuid@))]
pub fn description_line(uuid: &str) -> String {
    let mut line = String::new();
    line.push_str(DESCRIPTION_MARKER);
    line.push_str(uuid);
    proof! { assert(line@ =~= marker_line(uuid@)); }
    line
}

/// The UUID, as held, of the marker *text* ends with: its last non-empty
/// line, trimmed, when that line is exactly the prefix and a whole UUID.
#[must_use]
#[verus_spec(r =>
    ensures
        r is Some <==> last_marker(text@) is Some,
        r matches Some(uuid) ==> last_marker(text@) == Some(uuid@),
)]
pub fn description_uuid(text: &str) -> Option<&str> {
    let bounds = line_bounds(text);
    let mut i = bounds.len();
    proof_decl! { let ghost b = text.spec_bytes(); }
    proof! {
        encode_utf8_valid_utf8(text@);
        encode_utf8_decode_utf8(text@);
        assert(b.take(b.len() as int) =~= b);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            b == text.spec_bytes(),
            b == encode_utf8(text@),
            bounds_wf(b, bounds@),
            i <= bounds@.len(),
            i == 0 ==> last_filled_line(text@) == Seq::<char>::empty(),
            i > 0 ==> last_filled_line(text@) == last_filled_line(
                decode_utf8(b.take(bounds@[i - 1].1 as int)),
            ),
        decreases i,
    ))]
    while i > 0 {
        i -= 1;
        let (start, end) = bounds[i];
        let written = cut(text, start, end);
        let line = written.trim();
        proof! {
            encode_utf8_valid_utf8(text@);
            lemma_line_read(b, bounds@, i as int, written@);
        }
        if !line.is_empty() {
            return marker_uuid(line);
        }
    }
    proof! { reveal_strlit("opentide: "); }
    None
}

/// *description* with the marker line of *uuid* below it, a blank line
/// between: what a deploy sends where the whole last line is matched
/// (rapid7-1.0, "Pull-request staging"). [`final_line_uuid`] reads it back.
#[must_use]
#[verus_spec(r => ensures r@ == marked(description@, uuid@))]
pub fn with_marker(description: &str, uuid: &str) -> String {
    let mut out = String::new();
    out.push_str(description);
    out.push_str("\n\n");
    out.push_str(&description_line(uuid));
    proof! { assert(out@ =~= marked(description@, uuid@)); }
    out
}

/// The UUID of the marker *text* ends with, matched as a whole line: what
/// follows its last line break is `opentide: ` and a lowercase UUID, with
/// nothing around them. Stricter than [`description_uuid`]: no white space is
/// trimmed, no blank line follows and the UUID is in lower case.
#[must_use]
#[verus_spec(r =>
    ensures
        r is Some <==> final_marker(text@) is Some,
        r matches Some(uuid) ==> final_marker(text@) == Some(uuid@),
)]
pub fn final_line_uuid(text: &str) -> Option<&str> {
    let bounds = line_bounds(text);
    let (start, end) = bounds[bounds.len() - 1];
    let line = cut(text, start, end);
    proof! {
        encode_utf8_valid_utf8(text@);
        encode_utf8_decode_utf8(text@);
        lemma_last_bound(text.spec_bytes(), bounds@, line@);
    }
    let uuid = marker_uuid(line)?;
    if is_canonical(uuid) { Some(uuid) } else { None }
}

/// The UUID of the marker line *line* is, when it is one.
#[verus_spec(r =>
    ensures
        r is Some <==> marker_of(line@) is Some,
        r matches Some(uuid) ==> marker_of(line@) == Some(uuid@),
)]
fn marker_uuid(line: &str) -> Option<&str> {
    let prefix = DESCRIPTION_MARKER.len();
    proof! {
        reveal_strlit("opentide: ");
        is_ascii_chars_encode_utf8(DESCRIPTION_MARKER@);
        encode_utf8_valid_utf8(line@);
        if marker_of(line@) is Some {
            lemma_split_at_prefix(line@);
        }
    }
    if !line.is_char_boundary(prefix) {
        return None;
    }
    let (head, uuid) = line.split_at(prefix);
    proof! {
        assert(encode_utf8(head@) + encode_utf8(uuid@) =~= encode_utf8(line@));
        encode_utf8_concat(head@, uuid@);
        encode_utf8_decode_utf8(head@ + uuid@);
        encode_utf8_decode_utf8(line@);
        assert(line@ == head@ + uuid@);
        if head@ == DESCRIPTION_MARKER@ {
            assert(line@.take(10) =~= head@);
            assert(line@.skip(10) =~= uuid@);
        } else if marker_of(line@) is Some {
            encode_utf8_decode_utf8(head@);
            encode_utf8_decode_utf8(line@.take(10));
            assert(encode_utf8(head@) =~= encode_utf8(line@).take(10));
        }
    }
    if head == DESCRIPTION_MARKER && is_uuid(uuid) {
        Some(uuid)
    } else {
        None
    }
}

/// Whether *text* ends with the marker line of the rule called *uuid*.
#[must_use]
#[verus_spec(r => ensures r == (last_marker(text@) == Some(uuid@)))]
pub fn description_marks(text: &str, uuid: &str) -> bool {
    match description_uuid(text) {
        Some(held) => held == uuid,
        None => false,
    }
}

/// One rule of a tenant's listing: its vendor id and the UUIDs its markers
/// carry, as held, whatever the platform's marker is.
#[verus_verify]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Marked {
    /// The vendor's id of the rule.
    pub id: String,
    /// The UUIDs of its markers, as held.
    pub uuids: Vec<String>,
}

/// The ids of the listed rules a marker of the rule called *uuid* is on,
/// compared exactly, in listing order, each once.
#[must_use]
#[verus_spec(r =>
    ensures
        texts(r@) == marked_ids(listing@, uuid@),
        texts(r@).no_duplicates(),
        forall|id: Seq<char>| #[trigger] texts(r@).contains(id) <==> marks(listing@, uuid@, id),
)]
pub fn ids_marked<'a>(listing: &'a [Marked], uuid: &str) -> Vec<&'a str> {
    let mut ids: Vec<&str> = Vec::new();
    let mut i = 0;
    proof! { assert(texts(ids@) =~= marked_ids(listing@.take(0), uuid@)); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= listing@.len(),
            texts(ids@) == marked_ids(listing@.take(i as int), uuid@),
        decreases listing@.len() - i,
    ))]
    while i < listing.len() {
        let rule = &listing[i];
        proof! {
            assert(listing@.take(i + 1).drop_last() =~= listing@.take(i as int));
            assert(listing@.take(i + 1).last() == rule);
        }
        if holds(&rule.uuids, uuid) && !lists(&ids, rule.id.as_str()) {
            proof_decl! { let ghost before = ids@; }
            ids.push(rule.id.as_str());
            proof! { assert(texts(ids@) =~= texts(before).push(rule.id@)); }
        }
        i += 1;
    }
    proof! {
        assert(listing@.take(i as int) =~= listing@);
        lemma_marked_ids(listing@, uuid@);
    }
    ids
}

/// Whether *uuid* is one of *uuids*, compared exactly.
#[verus_spec(r => ensures r == held(uuids@, uuid@))]
fn holds(uuids: &[String], uuid: &str) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= uuids@.len(),
            forall|k: int| 0 <= k < i ==> #[trigger] uuids@[k]@ != uuid@,
        decreases uuids@.len() - i,
    ))]
    while i < uuids.len() {
        if uuids[i].as_str() == uuid {
            return true;
        }
        i += 1;
    }
    false
}

/// Whether *id* is one of *ids*.
#[verus_spec(r => ensures r == texts(ids@).contains(id@))]
fn lists(ids: &[&str], id: &str) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= ids@.len(),
            forall|k: int| 0 <= k < i ==> #[trigger] ids@[k]@ != id@,
        decreases ids@.len() - i,
    ))]
    while i < ids.len() {
        if ids[i] == id {
            proof! { assert(texts(ids@)[i as int] == id@); }
            return true;
        }
        i += 1;
    }
    proof! {
        assert forall|k: int| 0 <= k < texts(ids@).len() implies texts(ids@)[k] != id@ by {
            assert(texts(ids@)[k] == ids@[k]@);
        }
    }
    false
}

/// Whether *text* is a UUID: 32 hexadecimal digits in groups of 8, 4, 4, 4
/// and 12 joined by `-` ([`is_hyphenated`]).
#[must_use]
#[verus_spec(r => ensures r == shaped(text@, false))]
pub fn is_uuid(text: &str) -> bool {
    is_hyphenated(text)
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

/// The marker line of `uuid`.
pub open spec fn marker_line(uuid: Seq<char>) -> Seq<char> {
    "opentide: "@ + uuid
}

/// What follows the last `\n` or `\r` of `t`: its last line.
pub open spec fn last_line(t: Seq<char>) -> Seq<char>
    decreases t.len(),
{
    if t.len() == 0 || is_break_char(t.last()) {
        Seq::empty()
    } else {
        last_line(t.drop_last()).push(t.last())
    }
}

/// The last line of `t` that is not blank, trimmed: empty when every line is
/// blank. (A `\r\n` read as two breaks has a blank line inside, which changes
/// nothing here.)
pub open spec fn last_filled_line(t: Seq<char>) -> Seq<char>
    decreases t.len(),
{
    let line = last_line(t);
    if trimmed(line).len() > 0 || line.len() >= t.len() {
        trimmed(line)
    } else {
        last_filled_line(t.take(t.len() - line.len() - 1))
    }
}

/// The uuid of `line`, when it is exactly `opentide: ` and a uuid
/// (`opentide_core::ids::shaped`: 8-4-4-4-12 hex digits, in either case).
pub open spec fn marker_of(line: Seq<char>) -> Option<Seq<char>> {
    if line.len() >= 10 && line.take(10) == "opentide: "@ && shaped(line.skip(10), false) {
        Some(line.skip(10))
    } else {
        None
    }
}

/// The uuid of the marker `t` ends with.
pub open spec fn last_marker(t: Seq<char>) -> Option<Seq<char>> {
    marker_of(last_filled_line(t))
}

/// The texts of `s`.
pub open spec fn texts(s: Seq<&str>) -> Seq<Seq<char>> {
    s.map_values(|t: &str| t@)
}

/// Whether a text of `uuids` is `uuid`.
pub open spec fn held(uuids: Seq<String>, uuid: Seq<char>) -> bool {
    exists|k: int| 0 <= k < uuids.len() && #[trigger] uuids[k]@ == uuid
}

/// Whether a listed rule with the id `id` holds `uuid`.
pub open spec fn marks(listing: Seq<Marked>, uuid: Seq<char>, id: Seq<char>) -> bool {
    exists|k: int|
        0 <= k < listing.len() && (#[trigger] listing[k]).id@ == id && held(listing[k].uuids@, uuid)
}

/// The ids of the rules of `listing` that hold `uuid`, in its order, each
/// where it first comes.
pub open spec fn marked_ids(listing: Seq<Marked>, uuid: Seq<char>) -> Seq<Seq<char>>
    decreases listing.len(),
{
    if listing.len() == 0 {
        Seq::empty()
    } else {
        let before = marked_ids(listing.drop_last(), uuid);
        let rule = listing.last();
        if held(rule.uuids@, uuid) && !before.contains(rule.id@) {
            before.push(rule.id@)
        } else {
            before
        }
    }
}

/// `marked_ids` loses no rule that holds the uuid, adds no other, and lists
/// no id twice.
proof fn lemma_marked_ids(listing: Seq<Marked>, uuid: Seq<char>)
    ensures
        marked_ids(listing, uuid).no_duplicates(),
        forall|id: Seq<char>| #[trigger]
            marked_ids(listing, uuid).contains(id) <==> marks(listing, uuid, id),
    decreases listing.len(),
{
    if listing.len() > 0 {
        let init = listing.drop_last();
        let rule = listing.last();
        let before = marked_ids(init, uuid);
        let all = marked_ids(listing, uuid);
        lemma_marked_ids(init, uuid);
        assert forall|id: Seq<char>| #[trigger] all.contains(id) <==> marks(listing, uuid, id) by {
            assert(before.contains(id) <==> marks(init, uuid, id));
            if marks(init, uuid, id) {
                let k = choose|k: int|
                    0 <= k < init.len() && (#[trigger] init[k]).id@ == id && held(
                        init[k].uuids@,
                        uuid,
                    );
                assert(listing[k] == init[k]);
            }
            if marks(listing, uuid, id) {
                let k = choose|k: int|
                    0 <= k < listing.len() && (#[trigger] listing[k]).id@ == id && held(
                        listing[k].uuids@,
                        uuid,
                    );
                if k < init.len() {
                    assert(init[k] == listing[k]);
                }
            }
            if all.len() > before.len() {
                assert(all == before.push(rule.id@));
                assert(all[before.len() as int] == rule.id@);
                assert(listing[listing.len() - 1] == rule);
                if before.contains(id) {
                    let k = before.index_of(id);
                    assert(all[k] == id);
                }
                if all.contains(id) {
                    let k = all.index_of(id);
                    if k < before.len() {
                        assert(before[k] == id);
                    }
                }
            }
        }
    }
}

/// `last_line` of a text whose tail after a break, or whole, is `line`.
proof fn lemma_last_line(head: Seq<char>, line: Seq<char>)
    requires
        head.len() == 0 || is_break_char(head.last()),
        forall|k: int| 0 <= k < line.len() ==> !is_break_char(#[trigger] line[k]),
    ensures
        last_line(head + line) == line,
    decreases line.len(),
{
    if line.len() == 0 {
        assert(head + line =~= head);
        assert(line =~= Seq::<char>::empty());
    } else {
        let t = head + line;
        assert(t.last() == line.last());
        assert(line[line.len() - 1] == line.last());
        assert(t.drop_last() =~= head + line.drop_last());
        lemma_last_line(head, line.drop_last());
        assert(line.drop_last().push(line.last()) =~= line);
    }
}

/// A break at the end of a text adds no filled line.
proof fn lemma_break_at_end(t: Seq<char>, c: char)
    requires
        is_break_char(c),
    ensures
        last_filled_line(t.push(c)) == last_filled_line(t),
{
    let s = t.push(c);
    assert(last_line(s) == Seq::<char>::empty());
    assert(s.take(s.len() - 1) =~= t);
}

/// `last_filled_line` of `head` and a last line `line`: that line trimmed, or
/// the last filled line of `head` when it is blank.
proof fn lemma_filled_step(head: Seq<char>, line: Seq<char>)
    requires
        head.len() == 0 || is_break_char(head.last()),
        forall|k: int| 0 <= k < line.len() ==> !is_break_char(#[trigger] line[k]),
    ensures
        trimmed(line).len() > 0 ==> last_filled_line(head + line) == trimmed(line),
        trimmed(line).len() == 0 ==> last_filled_line(head + line) == last_filled_line(head),
{
    let t = head + line;
    lemma_last_line(head, line);
    if trimmed(line).len() == 0 {
        assert(trimmed(line) =~= Seq::<char>::empty());
        assert(trimmed(Seq::<char>::empty()) =~= Seq::<char>::empty());
        if head.len() > 0 {
            assert(t.take(t.len() - line.len() - 1) =~= head.drop_last());
            assert(head.drop_last().push(head.last()) =~= head);
            lemma_break_at_end(head.drop_last(), head.last());
        } else {
            assert(last_line(head) == Seq::<char>::empty());
        }
    }
}

/// A text whose bytes hold no break byte has no break.
proof fn lemma_no_break(line: Seq<char>)
    requires
        forall|k: int|
            0 <= k < encode_utf8(line).len() ==> !is_break_byte(#[trigger] encode_utf8(line)[k]),
    ensures
        forall|k: int| 0 <= k < line.len() ==> !is_break_char(#[trigger] line[k]),
{
    assert forall|k: int| 0 <= k < line.len() implies !is_break_char(#[trigger] line[k]) by {
        lemma_encode_utf8_take(line, k);
        opentide_spec::lemma_lead_byte(line, k);
        lemma_encode_scalar(line[k]);
        let at = opentide_spec::utf8_len(line.take(k)) as int;
        assert(encode_utf8(line)[at + 0] == encode_scalar(line[k] as u32)[0]);
        assert(!is_break_byte(encode_utf8(line)[at]));
    }
}

/// Line `i` of a text, read from the end: the text up to the line's end ends
/// with it, and without it and the break before it is the text up to the end
/// of line `i - 1`.
proof fn lemma_line_read(b: Seq<u8>, bounds: Seq<(usize, usize)>, i: int, line: Seq<char>)
    requires
        vstd::utf8::valid_utf8(b),
        bounds_wf(b, bounds),
        0 <= i < bounds.len(),
        encode_utf8(line) == b.subrange(bounds[i].0 as int, bounds[i].1 as int),
    ensures
        trimmed(line).len() > 0 ==> last_filled_line(decode_utf8(b.take(bounds[i].1 as int)))
            == trimmed(line),
        trimmed(line).len() == 0 && i == 0 ==> last_filled_line(
            decode_utf8(b.take(bounds[i].1 as int)),
        ) == Seq::<char>::empty(),
        trimmed(line).len() == 0 && i > 0 ==> last_filled_line(
            decode_utf8(b.take(bounds[i].1 as int)),
        ) == last_filled_line(decode_utf8(b.take(bounds[i - 1].1 as int))),
{
    let start = bounds[i].0 as int;
    let end = bounds[i].1 as int;
    let head = decode_utf8(b.take(start));
    valid_utf8_split(b, start);
    assert(b[..start] =~= b.take(start));
    decode_utf8_encode_utf8(b.take(start));
    encode_utf8_concat(head, line);
    assert(b.take(start) + b.subrange(start, end) =~= b.take(end));
    encode_utf8_decode_utf8(head + line);
    assert(decode_utf8(b.take(end)) == head + line);
    assert forall|k: int| 0 <= k < encode_utf8(line).len() implies !is_break_byte(
        #[trigger] encode_utf8(line)[k],
    ) by {
        assert(encode_utf8(line)[k] == b[start + k]);
        assert(bounds[i].0 <= start + k < bounds[i].1);
    }
    lemma_no_break(line);
    if i == 0 {
        assert(b.take(0) =~= Seq::<u8>::empty());
        assert(head =~= Seq::<char>::empty());
        lemma_filled_step(head, line);
        assert(last_line(head) == Seq::<char>::empty());
        assert(trimmed(head) =~= Seq::<char>::empty());
    } else {
        let prev = bounds[i - 1].1 as int;
        assert(bounds[(i - 1) + 1].0 == bounds[i - 1].1 + line_break_len(b, prev));
        let before = decode_utf8(b.take(prev));
        assert(vstd::utf8::is_char_boundary(b, bounds[i - 1].0 as int));
        valid_utf8_split(b, prev);
        assert(b[..prev] =~= b.take(prev));
        decode_utf8_encode_utf8(b.take(prev));
        let brk = if line_break_len(b, prev) == 2 {
            seq!['\r', '\n']
        } else if b[prev] == 13u8 {
            seq!['\r']
        } else {
            seq!['\n']
        };
        assert(is_ascii_chars(brk));
        is_ascii_chars_encode_utf8(brk);
        assert(encode_utf8(brk) =~= b.subrange(prev, start));
        encode_utf8_concat(before, brk);
        assert(b.take(prev) + b.subrange(prev, start) =~= b.take(start));
        encode_utf8_decode_utf8(before + brk);
        assert(head == before + brk);
        lemma_filled_step(head, line);
        lemma_break_at_end(before, brk[0]);
        if brk.len() == 2 {
            lemma_break_at_end(before.push(brk[0]), brk[1]);
            assert(before + brk =~= before.push(brk[0]).push(brk[1]));
        } else {
            assert(before + brk =~= before.push(brk[0]));
        }
    }
}

/// The end of a marker line's prefix is a char boundary of it.
proof fn lemma_split_at_prefix(line: Seq<char>)
    requires
        line.len() >= 10,
        line.take(10) == "opentide: "@,
    ensures
        encode_utf8(line).len() >= 10,
        is_char_boundary(encode_utf8(line), 10),
        encode_utf8(line.take(10)) == encode_utf8(line).take(10),
{
    reveal_strlit("opentide: ");
    let bytes = encode_utf8(line);
    is_ascii_chars_encode_utf8(line.take(10));
    assert(line =~= line.take(10) + line.skip(10));
    encode_utf8_concat(line.take(10), line.skip(10));
    assert(bytes.take(10) =~= encode_utf8(line.take(10)));
    encode_utf8_valid_utf8(line);
    if line.len() == 10 {
        assert(line.skip(10) =~= Seq::<char>::empty());
        is_char_boundary_start_end_of_seq(bytes);
    } else {
        let rest = line.skip(10);
        lemma_encode_utf8_take(rest, 0);
        opentide_spec::lemma_lead_byte(rest, 0);
        assert(rest.take(0) =~= Seq::<char>::empty());
        lemma_encode_scalar(rest[0]);
        assert(encode_utf8(rest)[0int + 0] == encode_scalar(rest[0] as u32)[0]);
        assert(bytes[10] == encode_utf8(rest)[0]);
        is_char_boundary_iff_not_is_continuation_byte(bytes, 10);
    }
}

/// A text without its surrounding white space is a piece of it.
proof fn lemma_trimmed_within(s: Seq<char>)
    ensures
        exists|a: int, z: int| 0 <= a <= z <= s.len() && trimmed(s) == #[trigger] s.subrange(a, z),
{
    lemma_trim_start(s);
    let u = trim_start(s);
    lemma_trim_end(u);
    let v = trim_end(u);
    assert(v =~= s.subrange(s.len() - u.len(), s.len() - u.len() + v.len()));
}

proof fn lemma_trim_start(s: Seq<char>)
    ensures
        trim_start(s).len() <= s.len(),
        trim_start(s) == s.skip(s.len() - trim_start(s).len()),
    decreases s.len(),
{
    if s.len() > 0 && is_white_space(s[0]) {
        lemma_trim_start(s.skip(1));
        assert(trim_start(s) =~= s.skip(s.len() - trim_start(s).len()));
    } else {
        assert(s.skip(0) =~= s);
    }
}

proof fn lemma_trim_end(s: Seq<char>)
    ensures
        trim_end(s).len() <= s.len(),
        trim_end(s) == s.take(trim_end(s).len() as int),
    decreases s.len(),
{
    if s.len() > 0 && is_white_space(s.last()) {
        lemma_trim_end(s.drop_last());
        assert(trim_end(s) =~= s.take(trim_end(s).len() as int));
    } else {
        assert(s.take(s.len() as int) =~= s);
    }
}

/// `last_line` is the end of the text.
proof fn lemma_last_line_within(t: Seq<char>)
    ensures
        last_line(t).len() <= t.len(),
        last_line(t) == t.skip(t.len() - last_line(t).len()),
    decreases t.len(),
{
    if t.len() == 0 || is_break_char(t.last()) {
        assert(t.skip(t.len() as int) =~= Seq::<char>::empty());
    } else {
        lemma_last_line_within(t.drop_last());
        assert(last_line(t) =~= t.skip(t.len() - last_line(t).len()));
    }
}

/// The last filled line, trimmed, is a piece of the text.
proof fn lemma_filled_within(t: Seq<char>)
    ensures
        exists|a: int, z: int|
            0 <= a <= z <= t.len() && last_filled_line(t) == #[trigger] t.subrange(a, z),
    decreases t.len(),
{
    let line = last_line(t);
    lemma_last_line_within(t);
    if trimmed(line).len() > 0 || line.len() >= t.len() {
        lemma_trimmed_within(line);
        let (a, z) = choose|a: int, z: int|
            0 <= a <= z <= line.len() && trimmed(line) == #[trigger] line.subrange(a, z);
        let o = t.len() - line.len();
        assert(line.subrange(a, z) =~= t.subrange(o + a, o + z));
    } else {
        let rest = t.take(t.len() - line.len() - 1);
        lemma_filled_within(rest);
        let (a, z) = choose|a: int, z: int|
            0 <= a <= z <= rest.len() && last_filled_line(rest) == #[trigger] rest.subrange(a, z);
        assert(rest.subrange(a, z) =~= t.subrange(a, z));
    }
}

/// The uuid read is a piece of the text, 36 characters long.
pub proof fn lemma_marker_within(t: Seq<char>)
    requires
        last_marker(t) is Some,
    ensures
        exists|a: int|
            0 <= a <= t.len() - 36 && last_marker(t) == Some(#[trigger] t.subrange(a, a + 36)),
{
    lemma_filled_within(t);
    let line = last_filled_line(t);
    let (a, z) = choose|a: int, z: int|
        0 <= a <= z <= t.len() && line == #[trigger] t.subrange(a, z);
    assert(line.skip(10).len() == 36);
    assert(line.skip(10) =~= t.subrange(a + 10, a + 10 + 36));
}

/// A text that ends with the marker line of a uuid, on a line of its own, reads
/// back as that uuid, whatever stands before it.
pub proof fn lemma_marker_read_back(before: Seq<char>, uuid: Seq<char>)
    requires
        before.len() == 0 || is_break_char(before.last()),
        shaped(uuid, false),
    ensures
        last_marker(before + marker_line(uuid)) == Some(uuid),
{
    reveal_strlit("opentide: ");
    let line = marker_line(uuid);
    assert(line.len() == 46);
    assert forall|k: int| 0 <= k < line.len() implies !is_break_char(#[trigger] line[k]) by {
        if k >= 10 {
            assert(line[k] == uuid[k - 10]);
        }
    }
    assert(line[45] == uuid[35]);
    assert(!is_white_space(line.last()));
    assert(!is_white_space(line[0]));
    assert(trimmed(line) == line);
    lemma_filled_step(before, line);
    assert(line.take(10) =~= "opentide: "@);
    assert(line.skip(10) =~= uuid);
}

/// What [`with_marker`] writes.
pub open spec fn marked(description: Seq<char>, uuid: Seq<char>) -> Seq<char> {
    description + "\n\n"@ + marker_line(uuid)
}

/// The uuid of the marker `t` ends with, its last line matched whole and the
/// uuid in lower case.
pub open spec fn final_marker(t: Seq<char>) -> Option<Seq<char>> {
    match marker_of(last_line(t)) {
        Some(uuid) if shaped(uuid, true) => Some(uuid),
        _ => None,
    }
}

/// The last of a text's lines is what follows its last break.
proof fn lemma_last_bound(b: Seq<u8>, bounds: Seq<(usize, usize)>, line: Seq<char>)
    requires
        vstd::utf8::valid_utf8(b),
        bounds_wf(b, bounds),
        encode_utf8(line) == b.subrange(bounds.last().0 as int, bounds.last().1 as int),
    ensures
        last_line(decode_utf8(b)) == line,
{
    let i = bounds.len() - 1;
    let start = bounds[i].0 as int;
    let end = bounds[i].1 as int;
    assert(end == b.len());
    let head = decode_utf8(b.take(start));
    valid_utf8_split(b, start);
    assert(b[..start] =~= b.take(start));
    decode_utf8_encode_utf8(b.take(start));
    encode_utf8_concat(head, line);
    assert(b.take(start) + b.subrange(start, end) =~= b);
    encode_utf8_decode_utf8(head + line);
    assert(decode_utf8(b) == head + line);
    assert forall|k: int| 0 <= k < encode_utf8(line).len() implies !is_break_byte(
        #[trigger] encode_utf8(line)[k],
    ) by {
        assert(encode_utf8(line)[k] == b[start + k]);
        assert(bounds[i].0 <= start + k < bounds[i].1);
    }
    lemma_no_break(line);
    if i == 0 {
        assert(b.take(0) =~= Seq::<u8>::empty());
        assert(head =~= Seq::<char>::empty());
    } else {
        let prev = bounds[i - 1].1 as int;
        assert(bounds[(i - 1) + 1].0 == bounds[i - 1].1 + line_break_len(b, prev));
        let before = decode_utf8(b.take(prev));
        assert(vstd::utf8::is_char_boundary(b, bounds[i - 1].0 as int));
        valid_utf8_split(b, prev);
        assert(b[..prev] =~= b.take(prev));
        decode_utf8_encode_utf8(b.take(prev));
        let brk = if line_break_len(b, prev) == 2 {
            seq!['\r', '\n']
        } else if b[prev] == 13u8 {
            seq!['\r']
        } else {
            seq!['\n']
        };
        assert(is_ascii_chars(brk));
        is_ascii_chars_encode_utf8(brk);
        assert(encode_utf8(brk) =~= b.subrange(prev, start));
        encode_utf8_concat(before, brk);
        assert(b.take(prev) + b.subrange(prev, start) =~= b.take(start));
        encode_utf8_decode_utf8(before + brk);
        assert(head == before + brk);
        assert(is_break_char(head.last()));
    }
    lemma_last_line(head, line);
}

/// What [`with_marker`] writes for a lowercase uuid reads back as it, whatever
/// the description.
pub proof fn lemma_final_marker_read_back(description: Seq<char>, uuid: Seq<char>)
    requires
        shaped(uuid, true),
    ensures
        final_marker(marked(description, uuid)) == Some(uuid),
{
    reveal_strlit("opentide: ");
    reveal_strlit("\n\n");
    let line = marker_line(uuid);
    let head = description + "\n\n"@;
    assert(line.len() == 46);
    assert forall|k: int| 0 <= k < line.len() implies !is_break_char(#[trigger] line[k]) by {
        if k >= 10 {
            assert(line[k] == uuid[k - 10]);
        }
    }
    assert(head.last() == '\n');
    lemma_last_line(head, line);
    assert(line.take(10) =~= "opentide: "@);
    assert(line.skip(10) =~= uuid);
}

} // verus!

#[cfg(test)]
mod tests {
    use super::{
        Marked, description_line, description_marks, description_uuid, final_line_uuid, ids_marked,
        is_uuid, with_marker,
    };

    const U: &str = "abcdef01-0000-4000-8003-00000000005a";

    #[test]
    fn the_whole_last_line_marker() {
        for description in ["", "Finds X.", "a\r\nb\n", "opentide: "] {
            assert_eq!(final_line_uuid(&with_marker(description, U)), Some(U));
        }
        let upper = U.to_uppercase();
        for text in [
            format!("opentide: {U}\n"),
            format!("opentide: {U} "),
            format!("  opentide: {U}"),
            format!("x opentide: {U}"),
            format!("opentide: {upper}"),
            format!("Opentide: {U}"),
            String::new(),
        ] {
            assert_eq!(final_line_uuid(&text), None, "{text:?}");
        }
        assert_eq!(final_line_uuid(&format!("x\ropentide: {U}")), Some(U));
    }

    #[test]
    fn the_line_is_the_prefix_and_the_uuid() {
        assert_eq!(description_line(U), format!("opentide: {U}"));
    }

    #[test]
    fn the_marker_is_the_last_non_empty_line_trimmed() {
        assert_eq!(
            description_uuid(&format!("Finds X.\n\nopentide: {U}")),
            Some(U)
        );
        assert_eq!(
            description_uuid(&format!("Finds X.\r\n  opentide: {U}  \r\n")),
            Some(U)
        );
        assert_eq!(
            description_uuid(&format!("opentide: {U}\n\n \n\t\n")),
            Some(U)
        );
        assert_eq!(description_uuid(&format!("opentide: {U}")), Some(U));
    }

    /// #4262: a lone `\r` ends a line, as in every other line reader here.
    #[test]
    fn a_marker_after_a_lone_carriage_return_is_on_its_own_line() {
        assert_eq!(
            description_uuid(&format!("Finds X.\ropentide: {U}")),
            Some(U)
        );
        assert_eq!(description_uuid(&format!("opentide: {U}\rmore")), None);
    }

    #[test]
    fn a_marker_line_before_the_last_non_empty_line_is_not_one() {
        assert_eq!(description_uuid(&format!("opentide: {U}\nmore")), None);
        assert_eq!(description_uuid(&format!("opentide: {U}\n\nmore\n")), None);
        assert_eq!(description_uuid(""), None);
        assert_eq!(description_uuid(" \n\n"), None);
    }

    #[test]
    fn a_last_line_that_is_not_exactly_the_marker_is_none() {
        assert_eq!(description_uuid(&format!("opentide: {U}0")), None);
        assert_eq!(
            description_uuid("opentide: abcdef01-0000-4000-8003-00000000005"),
            None
        );
        assert_eq!(description_uuid(&format!("see opentide: {U}")), None);
        assert_eq!(description_uuid(&format!("opentide: {U} (copy)")), None);
        assert_eq!(description_uuid(&format!("opentide:{U}")), None);
        assert_eq!(description_uuid(&format!("OpenTide: {U}")), None);
        assert_eq!(description_uuid("opentide: "), None);
        assert_eq!(description_uuid("opentide"), None);
        assert_eq!(description_uuid(&format!("opentide:é{U}")), None);
    }

    #[test]
    fn a_uuid_in_another_case_is_read_as_held() {
        let upper = U.to_uppercase();
        assert_eq!(
            description_uuid(&format!("opentide: {upper}")),
            Some(upper.as_str())
        );
    }

    #[test]
    fn marks_compares_the_last_line_s_uuid_exactly() {
        let text = format!("x\nopentide: {U}");
        assert!(description_marks(&text, U));
        assert!(!description_marks(&text, &U.to_uppercase()));
        assert!(!description_marks(
            &format!("x\nopentide: {}", U.to_uppercase()),
            U
        ));
        assert!(!description_marks(
            &text,
            "abcdef01-0000-4000-8003-00000000005b"
        ));
        assert!(!description_marks(&format!("opentide: {U}\nx"), U));
        assert!(!description_marks("x", U));
    }

    fn marked(id: &str, uuids: &[&str]) -> Marked {
        Marked {
            id: id.to_owned(),
            uuids: uuids.iter().map(|uuid| (*uuid).to_owned()).collect(),
        }
    }

    #[test]
    fn ids_marked_are_every_rule_holding_the_uuid_in_order_each_once() {
        let other = "00000000-0000-4000-8003-000000000052";
        let listing = [
            marked("7", &[other]),
            marked("3", &[other, U]),
            marked("9", &[]),
            marked("5", &[U]),
            marked("3", &[U]),
        ];
        assert_eq!(ids_marked(&listing, U), vec!["3", "5"]);
        assert!(ids_marked(&listing, &U.to_uppercase()).is_empty());
        assert_eq!(ids_marked(&listing, other), vec!["7", "3"]);
        assert!(ids_marked(&listing, "00000000-0000-4000-8003-000000000053").is_empty());
        assert!(ids_marked(&[], U).is_empty());
    }

    #[test]
    fn a_uuid_is_five_hex_groups_of_8_4_4_4_12() {
        assert!(is_uuid(U));
        assert!(is_uuid("ABCDEF01-2345-6789-abcd-ef0123456789"));
        assert!(!is_uuid("00000000-0000-4000-8003-00000000005g"));
        assert!(!is_uuid("00000000-0000-4000-8003"));
        assert!(!is_uuid("00000000-0000-4000-8003-000000000051-00"));
        assert!(!is_uuid("000000000-000-4000-8003-000000000051"));
        assert!(!is_uuid("00000000-00000-400-8003-000000000051"));
        assert!(!is_uuid(""));
    }
}
