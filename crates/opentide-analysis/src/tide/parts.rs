//! The parts of an assembled injection (HarfangLab's decomposed YARA rule:
//! text from several fields and text deploy writes), and the builder that
//! makes them.
//!
//! Proved with Verus (#2652, `.agents/skills/verus/SKILL.md`):
//!
//! - **`map.len() == text.len()` always.** [`Builder`] is the only way the
//!   assembled text and its map are made, and holds the equality as a type
//!   invariant (a `debug_assert_eq!` held it before: a release build with a
//!   map of the wrong length desynchronised the map and gave wrong rename and
//!   diagnostic spans, or a panic). A map shorter than the text it is pushed
//!   with is filled up with its last entry, a longer one is cut, so for
//!   any call the map has a byte for each byte of the text.
//! - **The parts are sorted, disjoint and cover the text** (`parts_wf`, also a
//!   type invariant): each part is non-empty, ends where or before the next
//!   starts, and every byte of the text is in one.
//! - **[`part_at`] is the one part holding an offset**, the first that does,
//!   and [`host_spans`] never indexes out of bounds, for any parts and any
//!   map; on well formed parts it gives each written part's source span.

use opentide_core::ByteSpan;
use vstd::prelude::*;

use crate::tide::repair::note_repair;
use crate::tide::span_map::host_end;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;
#[cfg(verus_keep_ghost)]
use vstd::utf8::{encode_utf8, encode_utf8_concat};

/// A region of an assembled [`crate::tide::InjectedQuery`]'s text.
#[verus_verify]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct InjectionPart {
    /// Byte range in `inner`.
    pub start: usize,
    /// The end of the byte range.
    pub end: usize,
    /// The YAML field the region comes from.
    pub field_path: Vec<String>,
    /// Text deploy writes (headers, generated meta): no field holds it, so
    /// it gets no token, no cursor, and no finding of its own.
    pub synthetic: bool,
}

/// Whether two field paths are the same. It only decides whether two parts
/// next to each other merge into one, so no contract rests on its answer.
/// Trusted: docs/internal/proofs.md.
#[verus_verify(external_body)]
fn same_path(a: &Vec<String>, b: &[String]) -> bool {
    a.as_slice() == b
}

/// A field path, copied. Trusted: docs/internal/proofs.md.
#[verus_verify(external_body)]
fn copy_path(path: &[String]) -> Vec<String> {
    path.to_vec()
}

/// The assembled text and its map, built part by part.
///
/// Proved: the map has one entry per byte of the text, and the parts are
/// sorted, disjoint and cover the text (`parts_wf`), after any sequence of
/// pushes.
#[verus_verify]
#[derive(Debug)]
pub struct Builder {
    text: String,
    map: Vec<usize>,
    parts: Vec<InjectionPart>,
}

#[verus_verify]
impl Builder {
    /// An empty text.
    #[must_use]
    #[verus_spec(r => ensures r.map_view().len() == 0, r.parts_view().len() == 0)]
    pub fn new() -> Self {
        Self {
            text: String::new(),
            map: Vec::new(),
            parts: Vec::new(),
        }
    }

    /// The text, its map (one entry per byte of the text) and its parts.
    #[must_use]
    #[verus_spec(r =>
        ensures
            r.1@ == self.map_view(),
            r.1@.len() == encode_utf8(r.0@).len(),
            r.2@ == self.parts_view(),
            parts_wf(r.2@, r.1@.len() as int),
    )]
    pub fn into_parts(self) -> (String, Vec<usize>, Vec<InjectionPart>) {
        proof! {
            use_type_invariant(&self);
        }
        (self.text, self.map, self.parts)
    }

    /// The text `s`, whose bytes come from the source bytes `map`, as the
    /// field `path`'s (`synthetic` for text deploy writes). Merges with the
    /// part before it when that is the same field. An empty `s` adds no part.
    ///
    /// Proved: the text is the one before it and `s`, and with one entry per
    /// byte of `s` the map is the one before it and `map`.
    ///
    /// `map` has one entry per byte of `s`; a shorter one is filled up with its
    /// last entry (the previous text's, if it is empty), a longer one is cut.
    #[must_use]
    #[expect(
        clippy::too_many_lines,
        reason = "the proof that the parts stay in order and cover the text is most of it"
    )]
    #[verus_spec(r =>
        ensures
            r.map_view().len() == self.map_view().len() + encode_utf8(s@).len(),
            r.text_view() == self.text_view() + s@,
            map@.len() == encode_utf8(s@).len() ==> r.map_view() == self.map_view() + map@,
    )]
    pub fn push(self, s: &str, map: &[usize], path: &[String], synthetic: bool) -> Self {
        proof! {
            use_type_invariant(&self);
        }
        proof_decl! { let ghost before = self.text@; }
        proof_decl! { let ghost parts0 = self.parts@; }
        let mut text = self.text;
        let mut all = self.map;
        let parts = self.parts;
        let start = all.len();
        #[expect(
            clippy::needless_as_bytes,
            reason = "`s.len()` has no exact spec in vstd, the slice's does"
        )]
        let n = s.as_bytes().len();
        proof! {
            assert(parts@ == parts0);
            assert(parts_wf(parts0, start as int));
        }
        text.push_str(s);
        proof! {
            encode_utf8_concat(before, s@);
            assert(s.spec_bytes() == encode_utf8(s@));
            assert(text@ == before + s@);
        }
        let given = map.len();
        if given != n {
            // a map of another length than its text: filled up or cut
            note_repair();
        }
        let fill = if given > 0 {
            map[given - 1]
        } else if start > 0 {
            all[start - 1]
        } else {
            0
        };
        all.reserve(n);
        let mut k: usize = 0;
        proof_decl! { let ghost map0 = all@; }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                k <= n,
                map0.len() == start,
                all@.len() == start + k,
                all@.take(start as int) == map0,
                forall|j: int| 0 <= j < k && j < map@.len() ==> all@[start + j] == #[trigger] map@[j],
            decreases n - k,
        ))]
        while k < n {
            let v = if k < map.len() { map[k] } else { fill };
            all.push(v);
            k += 1;
            proof! {
                assert(all@.take(start as int) =~= map0);
            }
        }
        proof! {
            if map@.len() == n {
                assert(all@ =~= map0 + map@);
            }
        }
        if n == 0 {
            proof! {
                assert(all@.len() == start);
                assert forall|o: int| 0 <= o < all@.len() implies #[trigger] covered(parts@, o) by {
                    assert(covered(parts0, o));
                }
            }
            return Self {
                text,
                map: all,
                parts,
            };
        }
        let total = all.len();
        let mut parts = parts;
        proof_decl! { let ghost old_parts = parts@; }
        let held = parts.len();
        let merge = held > 0 && {
            let last = &parts[held - 1];
            last.synthetic == synthetic && last.end == start && same_path(&last.field_path, path)
        };
        if merge {
            proof_decl! { let ghost at = (parts.len() - 1) as int; }
            let mut last = parts.pop().unwrap_or(unreachable_part());
            last.end = total;
            parts.push(last);
            proof! {
                assert(parts@.len() == old_parts.len());
                assert(old_parts[at].end <= start);
                assert forall|i: int| 0 <= i < parts@.len() implies (#[trigger] parts@[i]).start
                    < parts@[i].end && parts@[i].end <= total by {
                    if i == at {
                        assert(parts@[i].start == old_parts[i].start);
                    } else {
                        assert(parts@[i] == old_parts[i]);
                    }
                }
                assert forall|i: int, j: int| 0 <= i < j < parts@.len() implies (
                #[trigger] parts@[i]).end <= (#[trigger] parts@[j]).start by {
                    if i == at || j == at {
                        assert(parts@[j].start == old_parts[j].start);
                        assert(parts@[i].end <= start || i == at);
                    }
                    assert(parts@[j].start == old_parts[j].start);
                    if i != at {
                        assert(parts@[i] == old_parts[i]);
                    }
                }
                assert forall|o: int| 0 <= o < total implies #[trigger] covered(parts@, o) by {
                    if o < start {
                        assert(covered(old_parts, o));
                        let i = choose|i: int|
                            0 <= i < old_parts.len() && (#[trigger] old_parts[i]).start <= o && o
                                < old_parts[i].end;
                        if i == at {
                            assert(parts@[i].end == total);
                        } else {
                            assert(parts@[i] == old_parts[i]);
                        }
                        assert(parts@[i].start <= o && o < parts@[i].end);
                    } else {
                        assert(old_parts[at].end <= start);
                        assert(parts@[at].start == old_parts[at].start);
                    }
                }
            };
        } else {
            parts.push(InjectionPart {
                start,
                end: total,
                field_path: copy_path(path),
                synthetic,
            });
            proof! {
                let last = old_parts.len() as int;
                assert(parts@[last].start == start);
                assert forall|i: int| 0 <= i < parts@.len() implies (#[trigger] parts@[i]).start
                    < parts@[i].end && parts@[i].end <= total by {
                    if i < last {
                        assert(parts@[i] == old_parts[i]);
                    }
                }
                assert forall|i: int, j: int| 0 <= i < j < parts@.len() implies (
                #[trigger] parts@[i]).end <= (#[trigger] parts@[j]).start by {
                    if j == last {
                        assert(parts@[i] == old_parts[i]);
                    } else {
                        assert(parts@[i] == old_parts[i]);
                        assert(parts@[j] == old_parts[j]);
                    }
                }
                assert forall|o: int| 0 <= o < total implies #[trigger] covered(parts@, o) by {
                    if o < start {
                        assert(covered(old_parts, o));
                        let i = choose|i: int|
                            0 <= i < old_parts.len() && (#[trigger] old_parts[i]).start <= o && o
                                < old_parts[i].end;
                        assert(parts@[i] == old_parts[i]);
                    }
                }
            };
        }
        Self {
            text,
            map: all,
            parts,
        }
    }
}

/// A part, where `Vec::pop` of a non-empty vector gave none: never reached.
#[verus_verify]
fn unreachable_part() -> InjectionPart {
    InjectionPart {
        start: 0,
        end: 0,
        field_path: Vec::new(),
        synthetic: true,
    }
}

/// The index of the part holding text byte `offset`: the first part that does,
/// else, right after the text's end, the last written part that ends at
/// `offset` (where the cursor is while its last line is typed).
///
/// Proved: on parts that cover a text, every offset inside it is in the one
/// part it is in, and nowhere else; just past its end is the last part
/// when it is written; further, none.
#[verus_spec(r =>
    ensures
        r matches Some(i) ==> i < parts@.len(),
        (exists|i: int| 0 <= i < parts@.len() && holds(#[trigger] parts@[i], offset as int))
            ==> (r matches Some(i) && holds(parts@[i as int], offset as int) && forall|j: int|
            0 <= j < i ==> !holds(#[trigger] parts@[j], offset as int)),
        (forall|i: int| 0 <= i < parts@.len() ==> !holds(#[trigger] parts@[i], offset as int))
            ==> match r {
            Some(i) => parts@[i as int].end == offset && !parts@[i as int].synthetic,
            None => forall|j: int|
                0 <= j < parts@.len() ==> !((#[trigger] parts@[j]).end == offset
                    && !parts@[j].synthetic),
        },
)]
pub fn part_at(parts: &[InjectionPart], offset: usize) -> Option<usize> {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= parts@.len(),
            forall|j: int| 0 <= j < i ==> !holds(#[trigger] parts@[j], offset as int),
        decreases parts.len() - i,
    ))]
    while i < parts.len() {
        if parts[i].start <= offset && offset < parts[i].end {
            return Some(i);
        }
        i += 1;
    }
    let mut j = parts.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            j <= parts@.len(),
            forall|i: int| 0 <= i < parts@.len() ==> !holds(#[trigger] parts@[i], offset as int),
            forall|k: int|
                j <= k < parts@.len() ==> !((#[trigger] parts@[k]).end == offset
                    && !parts@[k].synthetic),
        decreases j,
    ))]
    while j > 0 {
        j -= 1;
        if parts[j].end == offset && !parts[j].synthetic {
            return Some(j);
        }
    }
    None
}

/// The source spans an assembled injection's own text covers: its written
/// parts, each from the source of its first byte to the end of what produced
/// its last, or, for a text of one scalar (no parts), `host_span`.
///
/// Proved: no panic and no index out of bounds, for any parts and any map
/// (a part past the map is skipped); on parts that cover the map's text each
/// written part gives exactly one span.
#[verus_spec(r =>
    ensures
        parts@.len() == 0 ==> r@.len() == 1 && r@[0] == host_span,
        parts@.len() > 0 ==> r@.len() <= count_written(parts@),
        parts@.len() > 0 && parts_wf(parts@, map@.len() as int) ==> r@.len() == count_written(
            parts@,
        ),
        parts@.len() > 0 && parts_wf(parts@, map@.len() as int) ==> forall|k: int|
            #![trigger r@[k]]
            0 <= k < r@.len() ==> exists|i: int|
                0 <= i < parts@.len() && written(#[trigger] parts@[i]) && r@[k].start
                    == map@[parts@[i].start as int],
)]
pub fn host_spans(
    parts: &[InjectionPart],
    map: &[usize],
    escapes: &[ByteSpan],
    host_span: ByteSpan,
) -> Vec<ByteSpan> {
    let mut out: Vec<ByteSpan> = Vec::new();
    let held = parts.len();
    if held == 0 {
        out.push(host_span);
        return out;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= parts@.len(),
            out@.len() <= count_to(parts@, i as int),
            parts_wf(parts@, map@.len() as int) ==> out@.len() == count_to(parts@, i as int),
            parts_wf(parts@, map@.len() as int) ==> forall|k: int|
                #![trigger out@[k]]
                0 <= k < out@.len() ==> exists|a: int|
                    0 <= a < i && written(#[trigger] parts@[a]) && out@[k].start
                        == map@[parts@[a].start as int],
        decreases parts.len() - i,
    ))]
    while i < parts.len() {
        let p = &parts[i];
        proof_decl! { let ghost old_out = out@; }
        if !p.synthetic && p.end > p.start && p.start < map.len() && p.end <= map.len() {
            let start = map[p.start];
            let end = match host_end(map, escapes, p.end - 1) {
                Some(e) => e,
                None => host_span.end,
            };
            out.push(ByteSpan { start, end });
        }
        i += 1;
        proof! {
            let last = (i - 1) as int;
            assert(count_to(parts@, i as int) == count_to(parts@, last) + if written(parts@[last]) {
                1nat
            } else {
                0nat
            });
            if parts_wf(parts@, map@.len() as int) {
                assert(parts@[last].end <= map@.len());
                if written(parts@[last]) {
                    assert(out@.len() == old_out.len() + 1);
                    assert(out@[old_out.len() as int].start == map@[parts@[last].start as int]);
                }
                assert forall|k: int| #![trigger out@[k]] 0 <= k < out@.len() implies exists|a: int|
                    0 <= a < i && written(#[trigger] parts@[a]) && out@[k].start
                        == map@[parts@[a].start as int] by {
                    if k < old_out.len() {
                        assert(out@[k] == old_out[k]);
                        let a = choose|a: int|
                            0 <= a < i - 1 && written(#[trigger] parts@[a]) && old_out[k].start
                                == map@[parts@[a].start as int];
                        assert(0 <= a < i && written(parts@[a]) && out@[k].start
                            == map@[parts@[a].start as int]);
                    } else {
                        assert(written(parts@[last]));
                        assert(out@[k].start == map@[parts@[last].start as int]);
                    }
                }
            }
        };
    }
    out
}

#[verus_verify]
impl Builder {
    /// Text deploy writes, all from source byte `host`: each of its bytes
    /// maps onto `host`.
    #[must_use]
    #[verus_spec(r => ensures r.map_view().len() == self.map_view().len() + encode_utf8(s@).len())]
    pub fn synthetic(self, s: &str, host: usize, path: &[String]) -> Self {
        #[expect(
            clippy::needless_as_bytes,
            reason = "`s.len()` has no exact spec in vstd, the slice's does"
        )]
        let n = s.as_bytes().len();
        let map = vec![host; n];
        self.push(s, &map, path, true)
    }
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

/// `parts` are the parts of a text of `len` bytes: sorted, disjoint and
/// covering it.
pub open spec fn parts_wf(parts: Seq<InjectionPart>, len: int) -> bool {
    // each part is a non-empty range inside the text
    &&& forall|i: int|
        0 <= i < parts.len() ==> (#[trigger] parts[i]).start < parts[i].end && parts[i].end
            <= len
        // sorted and disjoint
    &&& forall|i: int, j: int|
        0 <= i < j < parts.len() ==> (#[trigger] parts[i]).end <= (
        #[trigger] parts[j]).start
    // every byte is in a part
    &&& forall|o: int| 0 <= o < len ==> #[trigger] covered(parts, o)
}

/// Some part holds text byte `o`.
pub open spec fn covered(parts: Seq<InjectionPart>, o: int) -> bool {
    exists|i: int| 0 <= i < parts.len() && (#[trigger] parts[i]).start <= o && o < parts[i].end
}

/// `p` holds text byte `offset`.
pub open spec fn holds(p: InjectionPart, offset: int) -> bool {
    p.start <= offset && offset < p.end
}

/// A part of text from a field of the document: deploy writes nothing of
/// it, and it is not empty.
pub open spec fn written(p: InjectionPart) -> bool {
    !p.synthetic && p.end > p.start
}

/// How many of the first `n` parts are `written`.
pub open spec fn count_to(parts: Seq<InjectionPart>, n: int) -> nat
    decreases n,
    when n >= 0
{
    if n == 0 {
        0
    } else {
        count_to(parts, n - 1) + if 0 < n <= parts.len() && written(parts[n - 1]) {
            1nat
        } else {
            0nat
        }
    }
}

/// How many parts are `written`.
pub open spec fn count_written(parts: Seq<InjectionPart>) -> nat {
    count_to(parts, parts.len() as int)
}

impl Builder {
    /// The map is the text's, and the parts are its parts.
    #[verifier::type_invariant]
    spec fn wf(self) -> bool {
        &&& self.map@.len() == encode_utf8(self.text@).len()
        &&& parts_wf(self.parts@, self.map@.len() as int)
    }

    /// The text's UTF-8 length, which is also the map's.
    pub closed spec fn text_len(self) -> nat {
        encode_utf8(self.text@).len()
    }

    /// The text's view.
    pub closed spec fn text_view(self) -> Seq<char> {
        self.text@
    }

    /// The map's view.
    pub closed spec fn map_view(self) -> Seq<usize> {
        self.map@
    }

    /// The parts' view.
    pub closed spec fn parts_view(self) -> Seq<InjectionPart> {
        self.parts@
    }
}

/// On parts that cover a text, `part_at` finds the part of every offset
/// inside it, and past its end the last part, if written.
pub proof fn lemma_part_at_covers(parts: Seq<InjectionPart>, len: int, offset: int)
    requires
        parts_wf(parts, len),
        0 <= offset <= len,
    ensures
        offset < len ==> exists|i: int| 0 <= i < parts.len() && holds(#[trigger] parts[i], offset),
        offset < len ==> forall|i: int, j: int|
            0 <= i < parts.len() && 0 <= j < parts.len() && holds(#[trigger] parts[i], offset)
                && holds(#[trigger] parts[j], offset) ==> i == j,
        offset == len && len > 0 ==> parts.len() > 0 && (parts.last().end == len),
{
    if offset < len {
        assert(covered(parts, offset));
        let c = choose|i: int|
            0 <= i < parts.len() && (#[trigger] parts[i]).start <= offset && offset < parts[i].end;
        assert(holds(parts[c], offset));
        assert forall|i: int, j: int|
            0 <= i < parts.len() && 0 <= j < parts.len() && holds(#[trigger] parts[i], offset)
                && holds(#[trigger] parts[j], offset) implies i == j by {
            if i < j {
                assert(parts[i].end <= parts[j].start);
            } else if j < i {
                assert(parts[j].end <= parts[i].start);
            }
        }
    }
    if offset == len && len > 0 {
        let o = len - 1;
        assert(covered(parts, o));
        let i = choose|i: int|
            0 <= i < parts.len() && (#[trigger] parts[i]).start <= o && o < parts[i].end;
        assert(parts.len() > 0);
        let l = parts.len() - 1;
        if i != l {
            assert(parts[i].end <= parts[l].start);
        }
        assert(parts[l].end <= len);
        assert(parts[l].end > o) by {
            if i == l {
            } else {
                assert(parts[l].start < parts[l].end);
                assert(parts[i].end <= parts[l].start);
            }
        }
    }
}

} // verus!

impl Default for Builder {
    /// An empty text: what a push takes the place of while it gives the
    /// builder back.
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn paths(names: &[&str]) -> Vec<String> {
        names.iter().map(|name| (*name).to_owned()).collect()
    }

    /// The parts as the builder makes them are in order, disjoint, and cover the
    /// text, and the map has a byte for each byte of it, whatever lengths the
    /// maps pushed have (#2652: a `debug_assert_eq!` held this).
    #[test]
    fn the_builder_keeps_the_map_and_the_parts_whole() {
        let a = paths(&["a"]);
        let b = paths(&["b"]);
        let repairs = crate::tide::repair::thread_repairs();
        let builder = Builder::new()
            .synthetic("rule {\n", 7, &a)
            .push("x = 1", &[10, 11, 12, 13, 14], &b, false)
            // a map too short for its text: filled with its last entry
            .push("yz", &[20], &b, false)
            // a map too long: cut
            .push("w", &[30, 31, 32], &a, false)
            .push("", &[], &a, false)
            .synthetic("}", 40, &a);
        let (text, map, parts) = builder.into_parts();
        // The short map and the long one: two repairs.
        assert_eq!(crate::tide::repair::thread_repairs(), repairs + 2);
        assert_eq!(text, "rule {\nx = 1yzw}");
        assert_eq!(map.len(), text.len());
        assert_eq!(&map[7..], [10, 11, 12, 13, 14, 20, 20, 30, 40]);
        // The two pushes of `b` are one part.
        let ends: Vec<_> = parts
            .iter()
            .map(|p| (p.start, p.end, p.synthetic))
            .collect();
        assert_eq!(
            ends,
            [
                (0, 7, true),
                (7, 14, false),
                (14, 15, false),
                (15, 16, true)
            ]
        );
        assert_eq!(parts[1].field_path, b);
        assert!(parts.windows(2).all(|pair| pair[0].end == pair[1].start));
        assert_eq!(parts.last().unwrap().end, text.len());
    }

    /// `part_at` is what the iterator version it replaces answered, for every
    /// offset of a text and past it.
    #[test]
    fn part_at_is_the_first_part_holding_the_offset() {
        let a = paths(&["a"]);
        let b = paths(&["b"]);
        let parts = Builder::new()
            .synthetic("head", 0, &a)
            .push("body", &[5, 6, 7, 8], &b, false)
            .synthetic("tail", 0, &a)
            .into_parts()
            .2;
        let reference = |offset: usize| {
            parts
                .iter()
                .position(|p| offset >= p.start && offset < p.end)
                .or_else(|| parts.iter().rposition(|p| p.end == offset && !p.synthetic))
        };
        for offset in 0..16 {
            assert_eq!(part_at(&parts, offset), reference(offset), "{offset}");
        }
        assert_eq!(part_at(&parts, 5), Some(1));
        // Right after the text's end: the last part is synthetic here, so none.
        assert_eq!(part_at(&parts, 12), None);
        // After a written last part, its end belongs to it.
        let written = Builder::new().push("ab", &[1, 2], &b, false).into_parts().2;
        assert_eq!(part_at(&written, 2), Some(0));
        assert_eq!(part_at(&written, 3), None);
    }

    /// `host_spans` of well formed parts is one span per written part, and for
    /// any parts and map it neither panics nor reads out of bounds.
    #[test]
    fn host_spans_are_the_written_parts_and_never_panic() {
        let a = paths(&["a"]);
        let b = paths(&["b"]);
        let (_, map, parts) = Builder::new()
            .synthetic("head", 3, &a)
            .push("body", &[5, 6, 7, 8], &b, false)
            .synthetic("tail", 0, &a)
            .into_parts();
        let whole = ByteSpan::new(5, 9);
        assert_eq!(host_spans(&parts, &map, &[], whole), [ByteSpan::new(5, 9)]);
        assert_eq!(host_spans(&[], &map, &[], whole), [whole]);
        // A part past the map is skipped, not indexed.
        assert!(host_spans(&parts, &map[..6], &[], whole).len() <= 1);
        assert!(host_spans(&parts, &[], &[], whole).is_empty());
    }
}
