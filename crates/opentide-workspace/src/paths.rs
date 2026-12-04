//! Comparing one path with many.
//!
//! `Path`'s equality compares component by component, from the end: it
//! parses the last component of both paths before it can say they differ. A
//! keystroke in a workspace of thousands of objects compares the open file
//! with each of them, and every object's path shares a long prefix with it
//! (#2122). [`Needle`] answers the same question, first by the text of the
//! path and then by how the paths end, and compares component by component
//! only the paths that could be equal.

use std::ffi::OsStr;
use std::path::Path;

use vstd::prelude::*;

verus! {

// The spec: what `Path`'s equality compares, on Unix, as the text of a path.
// A path is its components; two paths are equal when their components are
// (`Path::components`: repeated `/` collapse, a `.` between components is
// dropped, a leading `.` and the root are components of their own, a `..` is
// one). A component is its bytes, the root is `/`, the leading `.` is `.`.
// Trusted: docs/internal/proofs.md.

/// The index of the first `/` in `p`, or its length.
pub open spec fn first_slash(p: Seq<u8>) -> int
    decreases p.len(),
{
    if p.len() == 0 {
        0
    } else if p[0] == 47u8 {
        0
    } else {
        1 + first_slash(p.skip(1))
    }
}

/// The text `.`.
pub open spec fn dot() -> Seq<u8> {
    seq![46u8]
}

/// The components of `p` after any root or leading `.`: each segment
/// between `/`s that is neither empty nor `.`.
pub open spec fn tail(p: Seq<u8>) -> Seq<Seq<u8>>
    decreases p.len(),
{
    let i = first_slash(p);
    let seg = p.take(i);
    let rest = if 0 <= i && i < p.len() {
        tail(p.skip(i + 1))
    } else {
        Seq::empty()
    };
    if seg.len() == 0 || seg == dot() {
        rest
    } else {
        seq![seg] + rest
    }
}

/// The components of the path whose text is `p`.
pub open spec fn components(p: Seq<u8>) -> Seq<Seq<u8>> {
    if p.len() > 0 && p[0] == 47u8 {
        seq![seq![47u8]] + tail(p)
    } else if p.len() > 0 && p[0] == 46u8 && (p.len() == 1 || p[1] == 47u8) {
        seq![dot()] + tail(p)
    } else {
        tail(p)
    }
}

/// A component that names a file or folder: not the root, `.` or `..`.
pub open spec fn normal(c: Seq<u8>) -> bool {
    c.len() > 0 && c != seq![47u8] && c != dot() && c != seq![46u8, 46u8]
}

/// The path's last component, when it is a name (`Path::file_name`).
pub open spec fn file_name(p: Seq<u8>) -> Option<Seq<u8>> {
    let cs = components(p);
    if cs.len() > 0 && normal(cs.last()) {
        Some(cs.last())
    } else {
        None
    }
}

/// The part of `p` after its last `/`.
pub open spec fn last_segment(p: Seq<u8>) -> Seq<u8>
    decreases p.len(),
{
    let i = first_slash(p);
    if 0 <= i && i < p.len() {
        last_segment(p.skip(i + 1))
    } else {
        p
    }
}

/// `s` ends with `suffix`.
pub open spec fn ends_with(s: Seq<u8>, suffix: Seq<u8>) -> bool {
    s.len() >= suffix.len() && s.skip(s.len() - suffix.len()) == suffix
}

/// The text of a path ends with a character that is not a separator and not
/// a `.`, or is empty: its last component, if any, is the text after its
/// last `/`.
pub open spec fn plain_end(s: Seq<u8>) -> bool {
    s.len() == 0 || (s.last() != 47u8 && s.last() != 92u8 && s.last() != 46u8)
}

/// `first_slash` is within the text, and what is before it has no `/`.
proof fn lemma_first_slash_bounds(p: Seq<u8>)
    ensures
        0 <= first_slash(p) <= p.len(),
        forall|k: int| 0 <= k < first_slash(p) ==> p[k] != 47u8,
        first_slash(p) < p.len() ==> p[first_slash(p)] == 47u8,
    decreases p.len(),
{
    if p.len() > 0 && p[0] != 47u8 {
        lemma_first_slash_bounds(p.skip(1));
        assert forall|k: int| 0 <= k < first_slash(p) implies p[k] != 47u8 by {
            if k > 0 {
                assert(p.skip(1)[k - 1] == p[k]);
            }
        }
        if first_slash(p) < p.len() {
            assert(p.skip(1)[first_slash(p) - 1] == p[first_slash(p)]);
        }
    }
}

/// A text that ends with neither `/` nor `.` has a last component: the text
/// after its last `/`, which is a suffix of the text.
proof fn lemma_last_segment(p: Seq<u8>)
    requires
        p.len() > 0,
        p.last() != 47u8,
        p.last() != 46u8,
    ensures
        tail(p).len() > 0,
        tail(p).last() == last_segment(p),
        last_segment(p).len() > 0,
        ends_with(p, last_segment(p)),
    decreases p.len(),
{
    lemma_first_slash_bounds(p);
    let i = first_slash(p);
    if i >= p.len() {
        assert(i == p.len());
        assert(p.take(i) =~= p);
        assert(p != dot()) by {
            if p == dot() {
                assert(p.last() == 46u8);
            }
        }
        assert(p.skip(0) =~= p);
    } else {
        let q = p.skip(i + 1);
        assert(q.len() > 0) by {
            if q.len() == 0 {
                assert(i == p.len() - 1);
                assert(p[i] == 47u8);
                assert(p.last() == p[p.len() - 1]);
            }
        }
        assert(q.last() == p.last());
        lemma_last_segment(q);
        assert(q.skip(q.len() - last_segment(q).len()) =~= p.skip(p.len() - last_segment(q).len()));
    }
}

/// If a path's name `name` is not what its text of `other` ends with, and
/// `other`'s text ends plainly, the paths are not equal.
proof fn lemma_name_must_end_the_text(path: Seq<u8>, name: Seq<u8>, other: Seq<u8>)
    requires
        file_name(path) == Some(name),
        plain_end(other),
        !ends_with(other, name),
    ensures
        components(path) != components(other),
{
    let cs = components(path);
    assert(cs.last() == name);
    assert(cs.len() > 0);
    if other.len() == 0 {
        assert(first_slash(other) == 0);
        assert(tail(other) =~= Seq::<Seq<u8>>::empty());
        assert(components(other) =~= Seq::<Seq<u8>>::empty());
    } else {
        lemma_last_segment(other);
        let co = components(other);
        assert(co.last() == tail(other).last());
        if components(path) == co {
            assert(name == last_segment(other));
        }
    }
}

/// Whether `a` and `b` are the same bytes, compared from the end: paths that
/// differ share their start (the workspace's folder) and differ at the end.
fn bytes_eq(a: &[u8], b: &[u8]) -> (r: bool)
    ensures
        r == (a@ == b@),
{
    if a.len() != b.len() {
        return false;
    }
    let mut i: usize = a.len();
    while i > 0
        invariant
            i <= a.len(),
            a.len() == b.len(),
            forall|j: int| i <= j < a.len() ==> a@[j] == b@[j],
        decreases i,
    {
        if a[i - 1] != b[i - 1] {
            return false;
        }
        i -= 1;
    }
    proof {
        assert(a@ =~= b@);
    }
    true
}

/// Whether `s` ends with `suffix`.
fn ends_with_bytes(s: &[u8], suffix: &[u8]) -> (r: bool)
    ensures
        r == ends_with(s@, suffix@),
{
    if s.len() < suffix.len() {
        return false;
    }
    let off = s.len() - suffix.len();
    // From the end, as `bytes_eq`.
    let mut i: usize = suffix.len();
    while i > 0
        invariant
            i <= suffix.len(),
            off + suffix.len() == s.len(),
            forall|j: int| i <= j < suffix.len() ==> s@[off as int + j] == suffix@[j],
        decreases i,
    {
        if s[off + i - 1] != suffix[i - 1] {
            proof {
                assert(s@.skip(off as int)[i - 1] != suffix@[i - 1]);
            }
            return false;
        }
        i -= 1;
    }
    proof {
        assert(s@.skip(off as int) =~= suffix@);
    }
    true
}

/// What the text of two paths says of their equality, when it says
/// anything: `Some(true)` when the text is the same, `Some(false)` when the
/// other path's text ends plainly and not with this one's last component,
/// `None` when they are to be compared component by component.
///
/// `name` is the path's last component, `Path::file_name`: the precondition
/// is the std behaviour the proof trusts (docs/internal/proofs.md).
pub(crate) fn fast_answer(path: &[u8], name: Option<&[u8]>, other: &[u8]) -> (r: Option<bool>)
    requires
        name is Some ==> file_name(path@) == Some(name->Some_0@),
    ensures
        r == Some(true) ==> components(path@) == components(other@),
        r == Some(false) ==> components(path@) != components(other@),
{
    if bytes_eq(path, other) {
        return Some(true);
    }
    if let Some(name) = name {
        // Equal paths have the same last component, and the text of a
        // path ends with it unless it ends in a separator or a `.`
        // (`a/b`, `a/b/` and `a/b/.` are one path): those are compared
        // in full.
        let plain_end = other.is_empty() || !(other[other.len() - 1] == 47u8 || other[other.len()
            - 1] == 92u8 || other[other.len() - 1] == 46u8);
        if plain_end && !ends_with_bytes(other, name) {
            proof {
                lemma_name_must_end_the_text(path@, name@, other@);
            }
            return Some(false);
        }
    }
    None
}

} // verus!

/// A path that other paths are compared with: `Needle::is(other)` is
/// `path == other`, always.
#[derive(Debug, Clone, Copy)]
pub(crate) struct Needle<'a> {
    path: &'a Path,
    /// The path's last component, which an equal path ends with.
    name: Option<&'a OsStr>,
}

impl<'a> Needle<'a> {
    pub(crate) fn new(path: &'a Path) -> Self {
        Self {
            path,
            name: path.file_name(),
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
            self.name.map(OsStr::as_encoded_bytes),
            other.as_os_str().as_encoded_bytes(),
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
    use super::*;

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

    #[test]
    fn any_is_looks_in_every_needle() {
        let paths = [Path::new("a/b.yaml").to_path_buf(), "c/d.yaml".into()];
        let found = needles(&paths);
        assert!(any_is(&found, Path::new("c//d.yaml")));
        assert!(!any_is(&found, Path::new("c/e.yaml")));
        assert!(!any_is(&[], Path::new("c/e.yaml")));
    }
}
