//! Comparing one path with many.
//!
//! `Path`'s equality compares component by component, from the end: it
//! parses the last component of both paths before it can say they differ. A
//! keystroke in a workspace of thousands of objects compares the open file
//! with each of them, and every object's path shares a long prefix with it
//! (#2122). [`Needle`] answers the same question, first by the text of the
//! path and then by how the paths end, and compares component by component
//! only the paths that could be equal.

use std::path::{Component, Path};

use vstd::prelude::*;

/// Whether `b` separates components (`is_sep`).
#[verus_spec(r => ensures r == is_sep(windows, verbatim, b))]
fn is_sep_byte(windows: bool, verbatim: bool, b: u8) -> bool {
    if !windows {
        b == 47u8
    } else if verbatim {
        b == 92u8
    } else {
        b == 47u8 || b == 92u8
    }
}

/// The tag of the component `p[lo..hi]` is as a segment, `None` when it is
/// none (`segment`).
#[verus_spec(r =>
    requires
        lo <= hi <= p.len(),
    ensures
        r is None <==> segment(verbatim, p@.subrange(lo as int, hi as int)).len() == 0,
        r is Some ==> segment(verbatim, p@.subrange(lo as int, hi as int)).len() == 1
            && segment(verbatim, p@.subrange(lo as int, hi as int))[0] == (
            r->Some_0 as int,
            p@.subrange(lo as int, hi as int),
        ),
)]
fn segment_tag(p: &[u8], lo: usize, hi: usize, verbatim: bool) -> Option<u8> {
    proof_decl! { let ghost seg = p@.subrange(lo as int, hi as int); }
    if hi == lo {
        return None;
    }
    if hi - lo == 1 && p[lo] == 46u8 {
        proof! {
            assert(seg =~= dot());
        }
        return if verbatim { Some(2) } else { None };
    }
    if hi - lo == 2 && p[lo] == 46u8 && p[lo + 1] == 46u8 {
        proof! {
            assert(seg =~= dot_dot());
        }
        return Some(3);
    }
    proof! {
        assert(seg != dot()) by {
            if seg == dot() {
                assert(seg.len() == 1 && seg[0] == p@[lo as int]);
            }
        }
        assert(seg != dot_dot()) by {
            if seg == dot_dot() {
                assert(seg.len() == 2 && seg[0] == p@[lo as int] && seg[1] == p@[lo + 1]);
            }
        }
    }
    Some(4)
}

/// Where the last component of the path `p` is, when it is a name
/// (`Path::file_name`, from the bytes): `pre` is the length of its prefix,
/// `verbatim` whether that prefix is verbatim. Read from the end: only the
/// last segments are looked at.
#[verus_spec(r =>
    requires
        pre <= p.len(),
    ensures
        r is Some <==> file_name(windows, pre as int, verbatim, p@) is Some,
        r is Some ==> r->Some_0.0 <= r->Some_0.1 <= p.len() && file_name(
            windows,
            pre as int,
            verbatim,
            p@,
        ) == Some(p@.subrange(r->Some_0.0 as int, r->Some_0.1 as int)),
)]
pub(crate) fn name_range(
    p: &[u8],
    windows: bool,
    pre: usize,
    verbatim: bool,
) -> Option<(usize, usize)> {
    proof_decl! { let ghost rest = p@.skip(pre as int); }
    proof_decl! { let ghost whole = body(windows, verbatim, rest); }
    proof_decl! { let ghost cs = components(windows, pre as int, verbatim, p@); }
    proof! {
        lemma_head_has_no_name(windows, pre as int, verbatim, p@);
        assert(p@.subrange(pre as int, p.len() as int) =~= rest);
        assert(p@.subrange(p.len() as int, p.len() as int) =~= Seq::<u8>::empty());
    }
    let mut i: usize = p.len();
    let mut e: usize = p.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            pre <= i <= e <= p.len(),
            rest == p@.skip(pre as int),
            whole == body(windows, verbatim, rest),
            cs == components(windows, pre as int, verbatim, p@),
            whole == body_with(
                windows,
                verbatim,
                p@.subrange(pre as int, i as int),
                p@.subrange(i as int, e as int),
            ),
        decreases i,
    ))]
    while i > pre {
        proof_decl! { let ghost before = p@.subrange(pre as int, i as int); }
        proof! {
            assert(before.drop_last() =~= p@.subrange(pre as int, i - 1));
            assert(before.last() == p@[i - 1]);
            assert(seq![p@[i - 1]] + p@.subrange(i as int, e as int) =~= p@.subrange(
                i - 1,
                e as int,
            ));
        }
        if is_sep_byte(windows, verbatim, p[i - 1]) {
            let tag = segment_tag(p, i, e, verbatim);
            proof_decl! { let ghost seg = p@.subrange(i as int, e as int); }
            proof_decl! {
                let ghost left = body_with(
                    windows,
                    verbatim,
                    p@.subrange(pre as int, i - 1),
                    Seq::empty(),
                );
            }
            proof! {
                assert(whole == left + segment(verbatim, seg));
            }
            if let Some(tag) = tag {
                proof! {
                    assert(whole.last() == (tag as int, seg));
                    assert(cs.last() == whole.last());
                }
                return if tag == 4 { Some((i, e)) } else { None };
            }
            proof! {
                assert(whole =~= left);
                assert(p@.subrange(i - 1, i - 1) =~= Seq::<u8>::empty());
            }
            e = i - 1;
        }
        i -= 1;
    }
    proof! {
        assert(p@.subrange(pre as int, i as int) =~= Seq::<u8>::empty());
        assert(whole == segment(verbatim, p@.subrange(i as int, e as int)));
    }
    let tag = segment_tag(p, i, e, verbatim);
    match tag {
        Some(tag) => {
            proof! {
                assert(cs.last() == whole.last());
            }
            if tag == 4 { Some((i, e)) } else { None }
        }
        None => {
            proof! {
                assert(whole.len() == 0);
                assert(cs =~= head(windows, pre as int, verbatim, p@));
            }
            None
        }
    }
}

/// Whether `a` and `b` are the same bytes, compared from the end: paths that
/// differ share their start (the workspace's folder) and differ at the end.
#[verus_spec(r => ensures r == (a@ == b@))]
fn bytes_eq(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut i: usize = a.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= a.len(),
            a.len() == b.len(),
            forall|j: int| i <= j < a.len() ==> a@[j] == b@[j],
        decreases i,
    ))]
    while i > 0 {
        if a[i - 1] != b[i - 1] {
            return false;
        }
        i -= 1;
    }
    proof! {
        assert(a@ =~= b@);
    }
    true
}

/// Whether `s` ends with `suffix`.
#[verus_spec(r => ensures r == ends_with(s@, suffix@))]
fn ends_with_bytes(s: &[u8], suffix: &[u8]) -> bool {
    if s.len() < suffix.len() {
        return false;
    }
    let off = s.len() - suffix.len();
    // From the end, as `bytes_eq`.
    let mut i: usize = suffix.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= suffix.len(),
            off + suffix.len() == s.len(),
            forall|j: int| i <= j < suffix.len() ==> s@[off as int + j] == suffix@[j],
        decreases i,
    ))]
    while i > 0 {
        if s[off + i - 1] != suffix[i - 1] {
            proof! {
                assert(s@.skip(off as int)[i - 1] != suffix@[i - 1]);
            }
            return false;
        }
        i -= 1;
    }
    proof! {
        assert(s@.skip(off as int) =~= suffix@);
    }
    true
}

/// What the text of two paths says of their equality, when it says
/// anything: `Some(true)` when the text is the same, `Some(false)` when the
/// other path's text ends plainly and not with this one's last component,
/// `None` when they are to be compared component by component.
///
/// `name` is the path's last component (`name_range`); `_pre` and
/// `_verbatim` are its prefix, as std parses it, and `_windows` the
/// platform (docs/internal/proofs.md): the contract's, not read at run time.
/// The answer holds whatever `other`'s prefix is.
#[verus_spec(r =>
    requires
        _pre <= path.len(),
        name is Some ==> file_name(_windows, _pre as int, _verbatim, path@) == Some(name->Some_0@),
    ensures
        r == Some(true) ==> path@ == other@,
        r == Some(false) ==> forall|q: int, other_verbatim: bool|
            0 <= q <= other@.len() ==> #[trigger] components(_windows, q, other_verbatim, other@)
                != components(_windows, _pre as int, _verbatim, path@),
)]
pub(crate) fn fast_answer(
    path: &[u8],
    name: Option<&[u8]>,
    other: &[u8],
    _windows: bool,
    _pre: usize,
    _verbatim: bool,
) -> Option<bool> {
    if bytes_eq(path, other) {
        return Some(true);
    }
    if let Some(name) = name {
        // Equal paths have the same last component, and the text of a
        // path ends with it unless it ends in a separator or a `.`
        // (`a/b`, `a/b/` and `a/b/.` are one path): those are compared
        // in full.
        let plain_end = other.is_empty()
            || !(other[other.len() - 1] == 47u8
                || other[other.len() - 1] == 92u8
                || other[other.len() - 1] == 46u8);
        if plain_end && !ends_with_bytes(other, name) {
            proof! {
                assert forall|q: int, other_verbatim: bool|
                    0 <= q <= other@.len() implies #[trigger] components(
                    _windows,
                    q,
                    other_verbatim,
                    other@,
                ) != components(_windows, _pre as int, _verbatim, path@) by {
                    lemma_name_must_end_the_text(
                        _windows,
                        _pre as int,
                        _verbatim,
                        path@,
                        name@,
                        q,
                        other_verbatim,
                        other@,
                    );
                }
            }
            return Some(false);
        }
    }
    None
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

// The spec: what `Path`'s equality compares, as the text of a path, on both
// platforms. A path is its components; two paths are equal when their
// components are (`Path::components`). The model has two parameters, which
// std's parse of the path gives (docs/internal/proofs.md, the trusted base):
// `pre`, the length of a Windows prefix (`C:`, `\\server\share`, `\\?\C:`;
// 0 on Unix), and `verbatim`, whether that prefix is verbatim (`\\?\`).
// After the prefix: a root when the rest starts with a separator, or a
// leading `.` component, then the body, the segments between separators. A
// separator is `/` on Unix; `/` or `\` on Windows, only `\` after a verbatim
// prefix. A segment is no component when it is empty, or `.` outside a
// verbatim path; `.` (verbatim) and `..` are components of their own; any
// other is a name. A component is a tag and its bytes.
/// The tag of a prefix component.
pub open spec fn prefix_tag() -> int {
    0
}

/// The tag of the root component.
pub open spec fn root_tag() -> int {
    1
}

/// The tag of a `.` component.
pub open spec fn cur_tag() -> int {
    2
}

/// The tag of a `..` component.
pub open spec fn parent_tag() -> int {
    3
}

/// The tag of a name.
pub open spec fn normal_tag() -> int {
    4
}

/// `b` separates components: `/` on Unix; `/` or `\` on Windows, only `\`
/// in a verbatim path.
pub open spec fn is_sep(windows: bool, verbatim: bool, b: u8) -> bool {
    if !windows {
        b == 47u8
    } else if verbatim {
        b == 92u8
    } else {
        b == 47u8 || b == 92u8
    }
}

/// The text `.`.
pub open spec fn dot() -> Seq<u8> {
    seq![46u8]
}

/// The text `..`.
pub open spec fn dot_dot() -> Seq<u8> {
    seq![46u8, 46u8]
}

/// The component a segment between separators is, if any.
pub open spec fn segment(verbatim: bool, seg: Seq<u8>) -> Seq<(int, Seq<u8>)> {
    if seg.len() == 0 {
        Seq::empty()
    } else if seg == dot() {
        if verbatim {
            seq![(cur_tag(), seg)]
        } else {
            Seq::empty()
        }
    } else if seg == dot_dot() {
        seq![(parent_tag(), seg)]
    } else {
        seq![(normal_tag(), seg)]
    }
}

/// The body components of `p` and then of the segment `seg`, which no
/// separator parts from the end of `p`: read from the end, byte by byte.
pub open spec fn body_with(windows: bool, verbatim: bool, p: Seq<u8>, seg: Seq<u8>) -> Seq<
    (int, Seq<u8>),
>
    decreases p.len(),
{
    if p.len() == 0 {
        segment(verbatim, seg)
    } else if is_sep(windows, verbatim, p.last()) {
        body_with(windows, verbatim, p.drop_last(), Seq::empty()) + segment(verbatim, seg)
    } else {
        body_with(windows, verbatim, p.drop_last(), seq![p.last()] + seg)
    }
}

/// The components of `rest`, the text after any prefix: one for each
/// segment between separators that is one.
pub open spec fn body(windows: bool, verbatim: bool, rest: Seq<u8>) -> Seq<(int, Seq<u8>)> {
    body_with(windows, verbatim, rest, Seq::empty())
}

/// The components before the body: the prefix (`p`'s first `pre` bytes),
/// then the root or a leading `.`. None of them is a name.
pub open spec fn head(windows: bool, pre: int, verbatim: bool, p: Seq<u8>) -> Seq<(int, Seq<u8>)> {
    let rest = p.skip(pre);
    let prefix: Seq<(int, Seq<u8>)> = if pre > 0 {
        seq![(prefix_tag(), p.take(pre))]
    } else {
        Seq::empty()
    };
    let root = rest.len() > 0 && is_sep(windows, verbatim, rest[0]);
    let cur = !root && rest.len() > 0 && rest[0] == 46u8 && (rest.len() == 1 || is_sep(
        windows,
        verbatim,
        rest[1],
    ));
    prefix + if root {
        seq![(root_tag(), Seq::<u8>::empty())]
    } else if cur {
        seq![(cur_tag(), dot())]
    } else {
        Seq::empty()
    }
}

/// The components of the path whose text is `p`.
pub open spec fn components(windows: bool, pre: int, verbatim: bool, p: Seq<u8>) -> Seq<
    (int, Seq<u8>),
> {
    head(windows, pre, verbatim, p) + body(windows, verbatim, p.skip(pre))
}

/// The path's last component, when it is a name (`Path::file_name`).
pub open spec fn file_name(windows: bool, pre: int, verbatim: bool, p: Seq<u8>) -> Option<Seq<u8>> {
    let cs = components(windows, pre, verbatim, p);
    if cs.len() > 0 && cs.last().0 == normal_tag() {
        Some(cs.last().1)
    } else {
        None
    }
}

/// `s` ends with `suffix`.
pub open spec fn ends_with(s: Seq<u8>, suffix: Seq<u8>) -> bool {
    s.len() >= suffix.len() && s.skip(s.len() - suffix.len()) == suffix
}

/// The text of a path ends with a character that is not a separator on
/// either platform and not a `.`, or is empty.
pub open spec fn plain_end(s: Seq<u8>) -> bool {
    s.len() == 0 || (s.last() != 47u8 && s.last() != 92u8 && s.last() != 46u8)
}

/// No component before the body is a name.
proof fn lemma_head_has_no_name(windows: bool, pre: int, verbatim: bool, p: Seq<u8>)
    ensures
        forall|j: int|
            0 <= j < head(windows, pre, verbatim, p).len() ==> (#[trigger] head(
                windows,
                pre,
                verbatim,
                p,
            )[j]).0 != normal_tag(),
{
}

/// A segment that does not end with `.` (so is neither `.` nor `..`),
/// after `p`, ends the body as a name: a suffix of `p` and the segment.
proof fn lemma_body_ends_with_name(windows: bool, verbatim: bool, p: Seq<u8>, seg: Seq<u8>)
    requires
        seg.len() > 0,
        seg.last() != 46u8,
    ensures
        body_with(windows, verbatim, p, seg).len() > 0,
        body_with(windows, verbatim, p, seg).last().0 == normal_tag(),
        ends_with(p + seg, body_with(windows, verbatim, p, seg).last().1),
    decreases p.len(),
{
    assert(seg != dot()) by {
        if seg == dot() {
            assert(seg.last() == 46u8);
        }
    }
    assert(seg != dot_dot()) by {
        if seg == dot_dot() {
            assert(seg.last() == 46u8);
        }
    }
    if p.len() == 0 {
        assert(p + seg =~= seg);
        assert(seg.skip(0) =~= seg);
    } else if is_sep(windows, verbatim, p.last()) {
        let b = body_with(windows, verbatim, p.drop_last(), Seq::empty());
        assert(body_with(windows, verbatim, p, seg) == b + seq![(normal_tag(), seg)]);
        assert((b + seq![(normal_tag(), seg)]).last() == (normal_tag(), seg));
        assert((p + seg).skip((p + seg).len() - seg.len()) =~= seg);
    } else {
        let next = seq![p.last()] + seg;
        assert(next.last() == seg.last());
        lemma_body_ends_with_name(windows, verbatim, p.drop_last(), next);
        assert(p.drop_last() + next =~= p + seg);
    }
}

/// A text with a body that ends with neither a separator nor `.` ends with
/// its last component, a name, whatever its prefix and whether it is
/// verbatim.
proof fn lemma_plain_text_ends_with_name(windows: bool, pre: int, verbatim: bool, p: Seq<u8>)
    requires
        0 <= pre < p.len(),
        plain_end(p),
    ensures
        components(windows, pre, verbatim, p).len() > 0,
        components(windows, pre, verbatim, p).last().0 == normal_tag(),
        ends_with(p, components(windows, pre, verbatim, p).last().1),
{
    let rest = p.skip(pre);
    assert(rest.last() == p.last());
    assert(!is_sep(windows, verbatim, rest.last()));
    let seg = seq![rest.last()];
    assert(seq![rest.last()] + Seq::<u8>::empty() =~= seg);
    assert(body(windows, verbatim, rest) == body_with(windows, verbatim, rest.drop_last(), seg));
    lemma_body_ends_with_name(windows, verbatim, rest.drop_last(), seg);
    assert(rest.drop_last() + seg =~= rest);
    let b = body(windows, verbatim, rest);
    let cs = components(windows, pre, verbatim, p);
    assert(cs.last() == b.last());
    let n = b.last().1;
    assert(p.skip(p.len() - n.len()) =~= rest.skip(rest.len() - n.len()));
}

/// If a path's name `name` is not what the text of `other` ends with, and
/// `other`'s text ends plainly, the paths are not equal: whatever `other`'s
/// prefix and whether it is verbatim.
proof fn lemma_name_must_end_the_text(
    windows: bool,
    pre: int,
    verbatim: bool,
    path: Seq<u8>,
    name: Seq<u8>,
    q: int,
    other_verbatim: bool,
    other: Seq<u8>,
)
    requires
        file_name(windows, pre, verbatim, path) == Some(name),
        0 <= q <= other.len(),
        plain_end(other),
        !ends_with(other, name),
    ensures
        components(windows, pre, verbatim, path) != components(windows, q, other_verbatim, other),
{
    let cs = components(windows, pre, verbatim, path);
    let co = components(windows, q, other_verbatim, other);
    if cs == co {
        assert(cs.last() == (normal_tag(), name));
        if q < other.len() {
            lemma_plain_text_ends_with_name(windows, q, other_verbatim, other);
        } else {
            assert(other.skip(q).len() == 0);
            assert(body(windows, other_verbatim, other.skip(q)) =~= Seq::<(int, Seq<u8>)>::empty());
            lemma_head_has_no_name(windows, q, other_verbatim, other);
            let h = head(windows, q, other_verbatim, other);
            assert(co =~= h);
            assert(co.last() == h[h.len() - 1]);
        }
    }
}

} // verus!

/// Whether paths are Windows paths: the separators and prefixes of the
/// model.
const WINDOWS: bool = cfg!(windows);

/// The length of `path`'s prefix and whether it is verbatim, as std parses
/// it (`0` and `false` on Unix): the model's parameters.
fn prefix_of(path: &Path) -> (usize, bool) {
    match path.components().next() {
        Some(Component::Prefix(prefix)) => (prefix.as_os_str().len(), prefix.kind().is_verbatim()),
        _ => (0, false),
    }
}

/// A path that other paths are compared with: `Needle::is(other)` is
/// `path == other`, always.
#[derive(Debug, Clone, Copy)]
pub(crate) struct Needle<'a> {
    path: &'a Path,
    /// The path's last component, which an equal path ends with
    /// (`name_range`, from the bytes).
    name: Option<&'a [u8]>,
    /// The length of the path's prefix (Windows).
    pre: usize,
    /// Whether that prefix is verbatim (`\\?\`).
    verbatim: bool,
}

impl<'a> Needle<'a> {
    pub(crate) fn new(path: &'a Path) -> Self {
        let bytes = path.as_os_str().as_encoded_bytes();
        let (pre, verbatim) = prefix_of(path);
        let pre = pre.min(bytes.len());
        let name = name_range(bytes, WINDOWS, pre, verbatim)
            .and_then(|(start, end)| bytes.get(start..end));
        Self {
            path,
            name,
            pre,
            verbatim,
        }
    }

    /// `needle == other`, as `Path` compares them.
    pub(crate) fn is(&self, other: &Path) -> bool {
        #[cfg(test)]
        counts::CALLS.set(counts::CALLS.get() + 1);
        // The text of the two paths answers, or the paths are compared in
        // full: `fast_answer` is proved against `Path`'s equality.
        if let Some(answer) = fast_answer(
            self.path.as_os_str().as_encoded_bytes(),
            self.name,
            other.as_os_str().as_encoded_bytes(),
            WINDOWS,
            self.pre,
            self.verbatim,
        ) {
            return answer;
        }
        #[cfg(test)]
        counts::IN_FULL.set(counts::IN_FULL.get() + 1);
        self.path == other
    }
}

/// How often [`Needle::is`] was asked, and how often it compared in full:
/// what a test reads to see a run keep to the text of the paths.
#[cfg(test)]
pub(crate) mod counts {
    use std::cell::Cell;

    thread_local! {
        pub(crate) static CALLS: Cell<usize> = const { Cell::new(0) };
        pub(crate) static IN_FULL: Cell<usize> = const { Cell::new(0) };
    }
}

/// `needles` as [`Needle`]s.
pub(crate) fn needles<'a, P: AsRef<Path> + 'a>(
    paths: impl IntoIterator<Item = &'a P>,
) -> Vec<Needle<'a>> {
    paths
        .into_iter()
        .map(|path| Needle::new(path.as_ref()))
        .collect()
}

/// Whether any of `needles` is `path`.
pub(crate) fn any_is(needles: &[Needle<'_>], path: &Path) -> bool {
    needles.iter().any(|needle| needle.is(path))
}

#[cfg(test)]
mod tests {
    use std::ffi::OsStr;

    use super::*;

    /// `prefix_of` reads what std parses as a prefix: only a Windows build has one, so only there
    /// can a test tell it from `(0, false)` (on Unix `C:\a` is a plain file name).
    #[cfg(windows)]
    #[test]
    fn a_windows_path_has_its_prefix_read_by_std() {
        assert_eq!(prefix_of(Path::new(r"C:\a\b")), (2, false));
        assert_eq!(prefix_of(Path::new(r"\\?\C:\a")), (6, true));
        assert_eq!(prefix_of(Path::new(r"a\b")), (0, false));
        let needle = Needle::new(Path::new(r"\\?\C:\a\b.yaml"));
        assert_eq!((needle.pre, needle.verbatim), (6, true));
    }

    #[cfg(not(windows))]
    #[test]
    fn a_unix_path_has_no_prefix() {
        for path in [r"C:\a\b", r"\\?\C:\a", "/a/b", "a"] {
            assert_eq!(prefix_of(Path::new(path)), (0, false), "{path}");
        }
    }

    /// `Needle::is` is `==`, for every pair of these spellings: the same file
    /// written with doubled, trailing and `.` separators, files that end the
    /// same way, and ones that do not.
    #[test]
    fn a_needle_agrees_with_path_equality() {
        let paths = [
            "a/b.yaml",
            "a//b.yaml",
            "a/./b.yaml",
            "./a/b.yaml",
            "a/b.yaml/",
            "a/b.yaml//",
            "a/b.yaml/.",
            "a/b.yaml/./.",
            "/a/b.yaml",
            "c/a/b.yaml",
            "a/xb.yaml",
            "a/b.yaml.bak",
            "a/b.yam",
            "a/B.yaml",
            "b.yaml",
            "/b.yaml",
            "a/..",
            "a/../b.yaml",
            "..",
            ".",
            "/",
            "",
            "a/b.",
            "a/b./",
            "a/b",
            "a/b/.",
        ];
        for needle in paths {
            let needle = Needle::new(Path::new(needle));
            for other in paths {
                assert_eq!(
                    needle.is(Path::new(other)),
                    needle.path == Path::new(other),
                    "{:?} against {other:?}",
                    needle.path
                );
            }
        }
    }

    proptest::proptest! {
        /// `Needle::is` is `==` for paths built from the pieces that make
        /// spellings differ (the cross-check of the proved Unix model).
        #[test]
        fn a_needle_agrees_with_path_equality_everywhere(
            a in proptest::collection::vec(
                proptest::sample::select(vec!["a", "b.yaml", "..", ".", "", "xb.yaml", "/"]),
                0..6,
            ),
            b in proptest::collection::vec(
                proptest::sample::select(vec!["a", "b.yaml", "..", ".", "", "xb.yaml", "/"]),
                0..6,
            ),
        ) {
            let (a, b) = (a.join("/"), b.join("/"));
            let needle = Needle::new(Path::new(&a));
            proptest::prop_assert_eq!(needle.is(Path::new(&b)), Path::new(&a) == Path::new(&b));
        }
    }

    /// The name a needle computes from the bytes is `Path::file_name`: the
    /// cross-check of the model's components against std's.
    fn name_is_std(path: &str) -> Result<(), String> {
        let needle = Needle::new(Path::new(path));
        let std = Path::new(path).file_name().map(OsStr::as_encoded_bytes);
        if needle.name == std {
            Ok(())
        } else {
            Err(format!("{path:?}: {:?} against {std:?}", needle.name))
        }
    }

    #[test]
    fn a_needle_names_what_std_names() {
        for path in [
            "a/b.yaml",
            "a//b.yaml",
            "a/./b.yaml",
            "./a/b.yaml",
            "a/b.yaml/",
            "a/b.yaml/.",
            "/a/b.yaml",
            "a/..",
            "..",
            ".",
            "/",
            "",
            "a/b.",
            "a\\b",
            "./",
            "a/.b",
        ] {
            name_is_std(path).unwrap();
        }
    }

    proptest::proptest! {
        /// The same for paths built from the pieces that make spellings
        /// differ.
        #[test]
        fn a_needle_names_what_std_names_everywhere(
            a in proptest::collection::vec(
                proptest::sample::select(vec!["a", "b.yaml", "..", ".", "", "/", "\\"]),
                0..6,
            ),
        ) {
            name_is_std(&a.join("/")).map_err(proptest::test_runner::TestCaseError::fail)?;
        }
    }

    /// Windows spellings: `\` and `/` separators, a drive (`C:`), a verbatim
    /// prefix (`\\?\C:`, where only `\` separates and `.` is a component), a
    /// network share. CI runs these on Windows (the nightly).
    #[cfg(windows)]
    fn windows_pieces() -> impl proptest::strategy::Strategy<Value = String> {
        use proptest::strategy::Strategy;
        let prefix = proptest::sample::select(vec![
            "",
            "C:",
            "c:",
            "C:\\",
            "C:/",
            "\\\\?\\C:\\",
            "\\\\?\\c:\\",
            "\\\\server\\share\\",
            "\\\\?\\UNC\\server\\share\\",
            "\\",
            "/",
        ]);
        let rest = proptest::collection::vec(
            proptest::sample::select(vec!["a", "b.yaml", "..", ".", "", "\\", "/", "C:"]),
            0..6,
        );
        (prefix, rest, proptest::sample::select(vec!["/", "\\"]))
            .prop_map(|(prefix, rest, sep)| format!("{prefix}{}", rest.join(sep)))
    }

    #[cfg(windows)]
    proptest::proptest! {
        /// `Needle::is` is `==` for Windows spellings.
        #[test]
        fn a_needle_agrees_with_path_equality_on_windows(
            a in windows_pieces(),
            b in windows_pieces(),
        ) {
            let needle = Needle::new(Path::new(&a));
            proptest::prop_assert_eq!(needle.is(Path::new(&b)), Path::new(&a) == Path::new(&b));
            proptest::prop_assert_eq!(needle.is(Path::new(&a)), true);
        }

        /// The name it computes is `Path::file_name`, for Windows spellings.
        #[test]
        fn a_needle_names_what_std_names_on_windows(a in windows_pieces()) {
            name_is_std(&a).map_err(proptest::test_runner::TestCaseError::fail)?;
        }
    }

    #[test]
    fn any_is_looks_in_every_needle() {
        let paths = [Path::new("a/b.yaml").to_path_buf(), "c/d.yaml".into()];
        let found = needles(&paths);
        assert!(any_is(&found, Path::new("c//d.yaml")));
        assert!(!any_is(&found, Path::new("c/e.yaml")));
        assert!(!any_is(&[], Path::new("c/e.yaml")));
    }
}
