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
        if self.path.as_os_str() == other.as_os_str() {
            return true;
        }
        if let Some(name) = self.name {
            // Equal paths have the same last component, and the text of a
            // path ends with it unless it ends in a separator or a `.`
            // (`a/b`, `a/b/` and `a/b/.` are one path): those are compared
            // in full.
            let text = other.as_os_str().as_encoded_bytes();
            let plain_end = !matches!(text.last(), Some(b'/' | b'\\' | b'.'));
            if plain_end && !text.ends_with(name.as_encoded_bytes()) {
                return false;
            }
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

    #[test]
    fn any_is_looks_in_every_needle() {
        let paths = [Path::new("a/b.yaml").to_path_buf(), "c/d.yaml".into()];
        let found = needles(&paths);
        assert!(any_is(&found, Path::new("c//d.yaml")));
        assert!(!any_is(&found, Path::new("c/e.yaml")));
        assert!(!any_is(&[], Path::new("c/e.yaml")));
    }
}
