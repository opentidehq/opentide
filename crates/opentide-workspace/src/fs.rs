//! The filesystem a workspace is read through.
//!
//! Loading never calls `std::fs` directly: it goes through [`FileSystem`],
//! so the language server can serve its open buffers, a test can build a
//! workspace in memory ([`MemoryFs`]), and every read is counted in one
//! place. [`OsFs`] is the disk.
//!
//! The commands that change files (`validate --fix`, `lint --fix`) write
//! through [`WriteFs`]: a file is replaced only while it still holds what was
//! read, through a temporary file renamed over it.

mod scratch;

pub use scratch::Scratch;

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::ffi::{OsStr, OsString};
use std::io;
use std::path::{Component, Path, PathBuf};
use std::sync::{Mutex, PoisonError, RwLock};

use vstd::prelude::*;

/// What a path names, after following symbolic links.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum EntryKind {
    /// A regular file.
    File,
    /// A directory.
    Dir,
    /// Anything else: a socket, a device, a broken link.
    Other,
}

/// One entry of a directory listing.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DirEntry {
    /// The entry's name, lossily decoded when it is not UTF-8: for matching
    /// suffixes and for display only.
    pub name: String,
    /// The entry's name as the filesystem gives it: the one to join onto
    /// its folder, so a name that is not UTF-8 still names the file.
    pub file_name: OsString,
    /// What it names, links followed.
    pub kind: EntryKind,
    /// Whether the entry itself is a symbolic link. A walk does not descend
    /// into a linked directory, so a link cannot make it loop.
    pub symlink: bool,
}

/// The read side of a filesystem.
pub trait FileSystem: Send + Sync {
    /// The bytes of the file at `path`.
    ///
    /// # Errors
    ///
    /// The file cannot be read.
    fn read(&self, path: &Path) -> io::Result<Vec<u8>>;

    /// What `path` names, links followed.
    ///
    /// # Errors
    ///
    /// `NotFound` when nothing is there; any other error when it cannot be
    /// examined.
    fn kind(&self, path: &Path) -> io::Result<EntryKind>;

    /// The entries of the directory at `path`, in no particular order.
    ///
    /// # Errors
    ///
    /// The directory cannot be listed.
    fn read_dir(&self, path: &Path) -> io::Result<Vec<DirEntry>>;

    /// `path` made absolute and its symbolic links resolved as far as the
    /// path exists: a path that does not exist (yet) still resolves,
    /// lexically past its last existing parent.
    fn resolve(&self, path: &Path) -> PathBuf;

    /// What `path` holds now, as cheaply as the filesystem can tell: two
    /// equal stamps mean the file did not change (`--watch`'s snapshot).
    ///
    /// # Errors
    ///
    /// The file cannot be examined.
    fn stamp(&self, path: &Path) -> io::Result<Stamp> {
        let bytes = self.read(path)?;
        Ok(Stamp::of_bytes(&bytes))
    }

    /// Whether every instance reads the same files, so a workspace opened
    /// through one may be kept warm for the next ([`crate::session`]): the
    /// disk. An in-memory tree is its own.
    fn shared(&self) -> bool {
        false
    }

    /// Whether the entry at `path` is itself a symbolic link, whatever it
    /// leads to.
    fn is_link(&self, path: &Path) -> bool {
        let (Some(parent), Some(name)) = (path.parent(), path.file_name()) else {
            return false;
        };
        self.read_dir(parent).is_ok_and(|entries| {
            entries
                .iter()
                .any(|entry| entry.symlink && entry.file_name == name)
        })
    }

    /// What `path` names, links followed, or `None` when nothing is there:
    /// neither a file or folder by that name, nor a symbolic link on the way
    /// to it.
    ///
    /// # Errors
    ///
    /// Something is there and cannot be examined: a link that leads to
    /// nothing (an error of kind `Other`), or any error but `NotFound`.
    fn kind_if_present(&self, path: &Path) -> io::Result<Option<EntryKind>> {
        match self.kind(path) {
            Ok(kind) => return Ok(Some(kind)),
            Err(error) if error.kind() == io::ErrorKind::NotFound => {}
            // A host with no filesystem (the browser module) holds no file.
            Err(error) if error.kind() == io::ErrorKind::Unsupported => return Ok(None),
            Err(error) => return Err(error),
        }
        for part in path.ancestors() {
            if part.as_os_str().is_empty() {
                break;
            }
            // A link that leads somewhere is no fault: only what is missing in it is.
            if self.kind(part).is_ok() {
                break;
            }
            if self.is_link(part) {
                return Err(io::Error::other(format!(
                    "{} is a symbolic link to a file or folder that is not there",
                    part.display()
                )));
            }
        }
        Ok(None)
    }

    /// The bytes of the file at `path`, or `None` when nothing is there
    /// ([`kind_if_present`](Self::kind_if_present)). What reads a file that
    /// may be absent uses this: one that is there and cannot be read is never
    /// taken for absent.
    ///
    /// # Errors
    ///
    /// Something is there and cannot be read as a file.
    fn read_if_present(&self, path: &Path) -> io::Result<Option<Vec<u8>>> {
        match self.kind_if_present(path)? {
            None => Ok(None),
            Some(EntryKind::File) => self.read(path).map(Some),
            Some(EntryKind::Dir) => Err(io::Error::new(
                io::ErrorKind::IsADirectory,
                format!("{} is a folder, not a file", path.display()),
            )),
            Some(EntryKind::Other) => Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                format!("{} is not a regular file", path.display()),
            )),
        }
    }

    /// The entries of the folder at `path`, or `None` when nothing is there
    /// ([`kind_if_present`](Self::kind_if_present)). What lists a folder that
    /// may be absent uses this: one that is there and cannot be listed is never
    /// taken for absent, and one that appears meanwhile (a deploy to several
    /// tenants creates the state folders as it goes, #6018) is listed again
    /// rather than taken for one that cannot be.
    ///
    /// # Errors
    ///
    /// Something is there and cannot be listed.
    // unproved(pending #5279): `None` only where nothing is there; a folder that cannot be listed is an error
    fn read_dir_if_present(&self, path: &Path) -> io::Result<Option<Vec<DirEntry>>> {
        let error = match self.read_dir(path) {
            Ok(entries) => return Ok(Some(entries)),
            Err(error) => error,
        };
        match self.kind_if_present(path)? {
            None => Ok(None),
            Some(_) if error.kind() == io::ErrorKind::NotFound => self.read_dir(path).map(Some),
            Some(_) => Err(error),
        }
    }

    /// Whether `path` is a directory.
    fn is_dir(&self, path: &Path) -> bool {
        matches!(self.kind(path), Ok(EntryKind::Dir))
    }

    /// Whether `path` is a regular file.
    fn is_file(&self, path: &Path) -> bool {
        matches!(self.kind(path), Ok(EntryKind::File))
    }
}

/// What a file held when it was looked at: on disk its modification time
/// and size, in memory a digest of its bytes and their length.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct Stamp {
    /// Nanoseconds since the epoch (disk) or a digest of the bytes (memory).
    pub version: u128,
    /// The size in bytes.
    pub len: u64,
}

impl Stamp {
    /// The stamp of `bytes`, by content.
    pub fn of_bytes(bytes: &[u8]) -> Self {
        use std::hash::{Hash, Hasher};
        let mut hasher = std::collections::hash_map::DefaultHasher::new();
        bytes.hash(&mut hasher);
        Self {
            version: u128::from(hasher.finish()),
            len: bytes.len() as u64,
        }
    }
}

/// Why a file was not written.
#[derive(Debug, thiserror::Error)]
pub enum WriteError {
    /// It no longer holds the text the change was made from.
    #[error("it changed since it was read; run opentide validate --fix again")]
    Changed,
    /// The filesystem refused (a folder that cannot be written, a full disk).
    #[error("{0}")]
    Io(#[from] io::Error),
}

/// The write side of a filesystem: what `validate --fix` and `lint --fix`
/// change.
pub trait WriteFs: FileSystem {
    /// Replaces the bytes of the file `path` names (its symbolic links
    /// followed, so a link keeps pointing at the file it names) with `after`,
    /// only while it still holds `before`. The new bytes go to a temporary
    /// file in the same folder, given the original's permissions, which is
    /// then renamed over it: a write that fails partway leaves the original
    /// whole. A filesystem on disk flushes the file and then its folder, so
    /// the replace survives a crash (a user's file is not lost to one).
    ///
    /// # Errors
    ///
    /// [`WriteError::Changed`] when the file no longer holds `before`;
    /// [`WriteError::Io`] when it cannot be read or written.
    fn replace(&self, path: &Path, before: &[u8], after: &[u8]) -> Result<(), WriteError>;

    /// Renames the file `from` to `to`. A rename that only changes the case
    /// of the name goes through a temporary name, which a case-insensitive
    /// filesystem needs.
    ///
    /// # Errors
    ///
    /// The rename failed.
    fn rename_file(&self, from: &Path, to: &Path) -> io::Result<()>;

    /// Whether `a` and `b` name the same file (on a case-insensitive
    /// filesystem, `Rule.yaml` and `rule.yaml` do).
    fn same_file(&self, a: &Path, b: &Path) -> bool;

    /// Writes `bytes` to the file `path`, whole or not at all, flushed to disk
    /// with its folder so it survives a crash ([`write_durable`]); a missing
    /// folder is created. What a deployment state shard is written with.
    ///
    /// # Errors
    ///
    /// The folder or the file cannot be written.
    fn write_durable(&self, path: &Path, bytes: &[u8]) -> io::Result<()>;

    /// Removes the file `path`, flushing its folder ([`remove_durable`]); a
    /// path that is not there is already removed.
    ///
    /// # Errors
    ///
    /// The file cannot be removed.
    fn remove_durable(&self, path: &Path) -> io::Result<()>;
}

/// The suffix of the temporary name a case-only rename passes through.
pub const CASE_RENAME_SUFFIX: &str = ".opentide-case-rename";

/// Whether `dest` exists only because it is `src` under another case: on
/// macOS and Windows `Phishing.yaml` and `phishing.yaml` are one file.
pub fn case_only_rename(fs: &dyn WriteFs, src: &Path, dest: &Path) -> bool {
    let (Some(from), Some(to)) = (src.file_name(), dest.file_name()) else {
        return false;
    };
    let (from, to) = (from.to_string_lossy(), to.to_string_lossy());
    if from == to || from.to_lowercase() != to.to_lowercase() {
        return false;
    }
    let staged = src.with_file_name(format!("{from}{CASE_RENAME_SUFFIX}"));
    fs.kind(dest).is_ok() && fs.same_file(src, dest) && fs.kind(&staged).is_err()
}

/// The disk.
#[derive(Debug, Clone, Copy, Default)]
pub struct OsFs;

/// The file at `path`, refused when it holds a text at or past the bound
/// (`opentide_core::text_bound`, #2713): its length is read from the file
/// before a byte is, so a 4 GiB file is never loaded, and a file that grows
/// past the bound while it is read is refused too, never cut short.
///
/// Every read of a file that becomes text for a lexer, a parser or a
/// position kernel (the workspace's, the command line's) goes through this.
///
/// # Errors
///
/// The file cannot be read, or its text is too large (`InvalidData`, whose
/// source is [`opentide_core::text_bound::TextTooLarge`]).
pub fn read_bounded(path: impl AsRef<Path>) -> io::Result<Vec<u8>> {
    read_bounded_within(path, opentide_core::text_bound::TEXT_LIMIT)
}

/// [`read_bounded`] with a lower bound `limit` (a file of `limit` bytes or
/// more is refused): what a test passes to try the edge with a small file,
/// where a 4 GiB one would reserve disk on some filesystems (#2713).
fn read_bounded_within(path: impl AsRef<Path>, limit: u64) -> io::Result<Vec<u8>> {
    use std::io::Read;
    let file = std::fs::File::open(path.as_ref())?;
    let length = file.metadata()?.len();
    check_within(length, limit)?;
    let mut bytes = Vec::with_capacity(usize::try_from(length).unwrap_or(0));
    // One byte past the bound is read, so a file that grew is seen.
    file.take(limit.saturating_add(1)).read_to_end(&mut bytes)?;
    check_within(bytes.len() as u64, limit)?;
    Ok(bytes)
}

/// [`check_file_len`], and `len` under `limit`.
fn check_within(len: u64, limit: u64) -> io::Result<()> {
    check_file_len(len)?;
    if len >= limit {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            opentide_core::text_bound::TextTooLarge { len },
        ));
    }
    Ok(())
}

/// `Ok` for a file of `len` bytes within the text bound, `InvalidData`
/// naming the size and the limit otherwise: the decision of
/// [`read_bounded`], on a length, so it is tried at the bound without a
/// 4 GiB file.
///
/// # Errors
///
/// `len` is at or past the bound.
pub fn check_file_len(len: u64) -> io::Result<()> {
    opentide_core::text_bound::check_len(len)
        .map_err(|error| io::Error::new(io::ErrorKind::InvalidData, error))
}

/// An entry of a folder on disk, as [`list`] and [`walk`] give it. What it is
/// is said of the entry itself: a link is a link, whatever it leads to.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Listed {
    path: PathBuf,
    name: OsString,
    kind: ListedKind,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ListedKind {
    Dir,
    File,
    Symlink,
    Other,
}

impl Listed {
    /// The folder's path, as it was given, and the entry's name.
    #[must_use]
    pub fn path(&self) -> &Path {
        &self.path
    }

    /// [`path`](Self::path), owned.
    #[must_use]
    pub fn into_path(self) -> PathBuf {
        self.path
    }

    /// The entry's name.
    #[must_use]
    pub fn file_name(&self) -> &OsStr {
        &self.name
    }

    /// A folder, not a link to one.
    #[must_use]
    pub fn is_dir(&self) -> bool {
        self.kind == ListedKind::Dir
    }

    /// A file, not a link to one.
    #[must_use]
    pub fn is_file(&self) -> bool {
        self.kind == ListedKind::File
    }

    /// A symbolic link.
    #[must_use]
    pub fn is_symlink(&self) -> bool {
        self.kind == ListedKind::Symlink
    }
}

/// The entries of the folder at `path` on disk, sorted by name. What lists a
/// folder without a [`FileSystem`] uses this, never `std::fs::read_dir` nor
/// `walkdir`: they panic under VS Code's WASI host (#4885, #4909).
///
/// # Errors
///
/// The folder, or one of its entries, cannot be read.
pub fn list(path: &Path) -> io::Result<Vec<Listed>> {
    let mut entries: Vec<Listed> = listed(path)?
        .into_iter()
        .map(|(name, file_type)| {
            let path = path.join(&name);
            let kind = if file_type.is_symlink() {
                ListedKind::Symlink
            } else if file_type.is_dir() {
                ListedKind::Dir
            } else if file_type.is_file() {
                ListedKind::File
            } else {
                // A type the host's listing did not say: look, as
                // [`OsFs::read_dir`] does.
                match std::fs::symlink_metadata(&path).map(|metadata| metadata.file_type()) {
                    Ok(looked) if looked.is_symlink() => ListedKind::Symlink,
                    Ok(looked) if looked.is_dir() => ListedKind::Dir,
                    Ok(looked) if looked.is_file() => ListedKind::File,
                    _ => ListedKind::Other,
                }
            };
            Listed { path, name, kind }
        })
        .collect();
    entries.sort_by(|a, b| a.name.cmp(&b.name));
    Ok(entries)
}

/// Every entry below the folder at `path` on disk, at any depth: each folder
/// before what it holds, sorted by name. A link is not followed, and a folder
/// that cannot be read holds nothing.
#[must_use]
pub fn walk(path: &Path) -> Vec<Listed> {
    let children = |path: &Path| list(path).unwrap_or_default().into_iter().rev();
    let mut found = Vec::new();
    // The next entry is the last one.
    let mut left: Vec<Listed> = children(path).collect();
    while let Some(entry) = left.pop() {
        if entry.is_dir() {
            left.extend(children(&entry.path));
        }
        found.push(entry);
    }
    found
}

/// The entries of the folder at `path`, and what the listing says each is.
#[cfg(not(target_os = "wasi"))]
#[expect(
    clippy::disallowed_methods,
    reason = "the one place that lists a folder; WASI has its own, below"
)]
fn listed(path: &Path) -> io::Result<Vec<(OsString, std::fs::FileType)>> {
    let mut entries = Vec::new();
    for entry in std::fs::read_dir(path)? {
        let entry = entry?;
        match entry.file_type() {
            Ok(file_type) => entries.push((entry.file_name(), file_type)),
            // Deleted since the listing named it, on a filesystem whose
            // listing says no type. As this function's own error it would say
            // that the whole folder is not there.
            Err(error) if error.kind() == io::ErrorKind::NotFound => {}
            Err(error) => return Err(error),
        }
    }
    Ok(entries)
}

/// The entries of the folder at `path`, and what the listing says each is.
/// Not through `std`, which panics when the host fails to close a folder: VS
/// Code's WASI host (`ms-vscode.wasm-wasi-core`) answers `EBADF` from the
/// second time a window's modules close the workspace's root, and the panic
/// ends the server (#4885). The listing is whole by then.
#[cfg(target_os = "wasi")]
fn listed(path: &Path) -> io::Result<Vec<(OsString, rustix::fs::FileType)>> {
    use rustix::fs::{Dir, Mode, OFlags};
    use std::os::wasi::ffi::OsStrExt as _;

    let folder = rustix::fs::open(path, OFlags::RDONLY | OFlags::DIRECTORY, Mode::empty())?;
    let mut entries = Vec::new();
    for entry in Dir::new(folder)? {
        let entry = entry?;
        let name = entry.file_name().to_bytes();
        if name != b"." && name != b".." {
            entries.push((
                std::ffi::OsStr::from_bytes(name).to_owned(),
                entry.file_type(),
            ));
        }
    }
    Ok(entries)
}

impl FileSystem for OsFs {
    fn read(&self, path: &Path) -> io::Result<Vec<u8>> {
        read_bounded(path)
    }

    fn shared(&self) -> bool {
        true
    }

    fn is_link(&self, path: &Path) -> bool {
        std::fs::symlink_metadata(path).is_ok_and(|metadata| metadata.is_symlink())
    }

    fn stamp(&self, path: &Path) -> io::Result<Stamp> {
        let metadata = std::fs::metadata(path)?;
        let version = metadata
            .modified()
            .ok()
            .and_then(|time| time.duration_since(std::time::UNIX_EPOCH).ok())
            .map_or(0, |since| since.as_nanos());
        Ok(Stamp {
            version,
            len: metadata.len(),
        })
    }

    fn kind(&self, path: &Path) -> io::Result<EntryKind> {
        let metadata = std::fs::metadata(path)?;
        Ok(if metadata.is_dir() {
            EntryKind::Dir
        } else if metadata.is_file() {
            EntryKind::File
        } else {
            EntryKind::Other
        })
    }

    fn read_dir(&self, path: &Path) -> io::Result<Vec<DirEntry>> {
        let mut entries = Vec::new();
        for (file_name, file_type) in listed(path)? {
            let symlink = file_type.is_symlink();
            let kind = if symlink {
                // What the link leads to. A broken link, or one the process
                // may not follow, is neither.
                self.kind(&path.join(&file_name))
                    .unwrap_or(EntryKind::Other)
            } else if file_type.is_dir() {
                // The entry's own type, which is what `metadata` would say of
                // anything but a link: no call per entry (a thousand under
                // WASI, where each crosses to the host).
                EntryKind::Dir
            } else if file_type.is_file() {
                EntryKind::File
            } else {
                // Neither, or a type the host did not say: WASI passes on
                // what the host's listing reports, and a filesystem that
                // reports no type (XFS without `ftype`, some network mounts)
                // gives "unknown" where native std would have looked. Look.
                self.kind(&path.join(&file_name))
                    .unwrap_or(EntryKind::Other)
            };
            entries.push(DirEntry {
                name: file_name.to_string_lossy().into_owned(),
                file_name,
                kind,
                symlink,
            });
        }
        Ok(entries)
    }

    fn resolve(&self, path: &Path) -> PathBuf {
        let absolute = std::path::absolute(path).unwrap_or_else(|_| path.to_path_buf());
        // A path that exists, and names no `.` or `..`, resolves in one call:
        // each of its prefixes exists, and resolving them one by one (below)
        // ends where resolving the whole path does. That is one call where
        // the walk makes one per component, each walking its own prefix
        // again: under WASI, where every call crosses to the host, resolving
        // the findings of a thousand files took seconds (#1767).
        if absolute.components().all(|component| {
            matches!(
                component,
                Component::Prefix(_) | Component::RootDir | Component::Normal(_)
            )
        }) && let Ok(resolved) = dunce::canonicalize(&absolute)
        {
            return resolved;
        }
        resolve_by_component(&absolute)
    }
}

/// An absolute `path` resolved one component at a time: each prefix's links
/// followed as far as it exists, `..` taken from what the prefix resolved to,
/// and the components past the last that exists kept as written.
fn resolve_by_component(absolute: &Path) -> PathBuf {
    let mut resolved = PathBuf::new();
    for component in absolute.components() {
        match component {
            Component::Prefix(_) | Component::RootDir => resolved.push(component),
            Component::CurDir => {}
            Component::ParentDir => {
                resolved.pop();
            }
            Component::Normal(name) => {
                let candidate = resolved.join(name);
                resolved = dunce::canonicalize(&candidate).unwrap_or(candidate);
            }
        }
    }
    resolved
}

impl WriteFs for OsFs {
    fn replace(&self, path: &Path, before: &[u8], after: &[u8]) -> Result<(), WriteError> {
        let target = dunce::canonicalize(path)?;
        if std::fs::read(&target)? != before {
            return Err(WriteError::Changed);
        }
        write_atomically(&target, after)?;
        // The new bytes were flushed with the temporary file; the folder is
        // flushed too, so the rename survives a crash, as `write_durable`'s.
        if let Some(parent) = target.parent() {
            sync_dir(parent);
        }
        Ok(())
    }

    fn write_durable(&self, path: &Path, bytes: &[u8]) -> io::Result<()> {
        write_durable(path, bytes)
    }

    fn remove_durable(&self, path: &Path) -> io::Result<()> {
        remove_durable(path)
    }

    fn rename_file(&self, from: &Path, to: &Path) -> io::Result<()> {
        if !case_only_rename(self, from, to) {
            return std::fs::rename(from, to);
        }
        let name = from
            .file_name()
            .map(|name| name.to_string_lossy().into_owned())
            .unwrap_or_default();
        let staged = from.with_file_name(format!("{name}{CASE_RENAME_SUFFIX}"));
        std::fs::rename(from, &staged)?;
        std::fs::rename(&staged, to)
    }

    fn same_file(&self, a: &Path, b: &Path) -> bool {
        #[cfg(unix)]
        {
            use std::os::unix::fs::MetadataExt as _;
            match (std::fs::metadata(a), std::fs::metadata(b)) {
                (Ok(a), Ok(b)) => a.dev() == b.dev() && a.ino() == b.ino(),
                _ => false,
            }
        }
        #[cfg(not(unix))]
        {
            match (std::fs::canonicalize(a), std::fs::canonicalize(b)) {
                (Ok(a), Ok(b)) => a == b,
                _ => false,
            }
        }
    }
}

/// The characters of a file's name its temporary file's name starts with.
/// With four bytes a character at most, the name stays under the 255 bytes a
/// file name has.
const TEMPORARY_NAME_CHARS: usize = 50;

/// Writes `bytes` to the file `path` names, whole or not at all: they go to
/// a temporary file of a unique name in the same folder, flushed to disk,
/// which is then renamed over `path`. A write that fails partway leaves the
/// file as it was and removes the temporary file, and two processes writing
/// the same file never share a temporary file.
///
/// A symbolic link is followed, so it keeps pointing at the file it names.
/// An existing file keeps its permissions; a new one gets the permissions
/// [`std::fs::write`] would give it. A path that names something other than
/// a regular file (`/dev/stdout`, a named pipe) is written in place, as it
/// cannot be replaced. The folder must exist.
///
/// # Errors
///
/// The folder or the file cannot be written.
#[expect(
    clippy::disallowed_methods,
    reason = "a device or a pipe (`/dev/stdout`) is written, not replaced"
)]
pub fn write_atomically(path: &Path, bytes: &[u8]) -> io::Result<()> {
    use std::io::Write as _;
    let target = match settled(|| dunce::canonicalize(path)) {
        Ok(target) => target,
        Err(error) if error.kind() == io::ErrorKind::NotFound => path.to_path_buf(),
        Err(error) => return Err(error),
    };
    let existing = match settled(|| std::fs::metadata(&target)) {
        Ok(metadata) => Some(metadata),
        Err(error) if error.kind() == io::ErrorKind::NotFound => None,
        Err(error) => return Err(error),
    };
    if existing
        .as_ref()
        .is_some_and(|metadata| !metadata.is_file())
    {
        return std::fs::write(&target, bytes);
    }
    let folder = target
        .parent()
        .filter(|folder| !folder.as_os_str().is_empty())
        .unwrap_or_else(|| Path::new("."));
    let name = target
        .file_name()
        .map(|name| name.to_string_lossy())
        .unwrap_or_default();
    // Cut, so that the temporary name, longer than the file's, is one the
    // file system takes whenever it takes the file's (#4686).
    let shown: String = name.chars().take(TEMPORARY_NAME_CHARS).collect();
    let prefix = format!(".{shown}.");
    let mut builder = tempfile::Builder::new();
    builder.prefix(&prefix).suffix(".tmp");
    // A new file as `std::fs::write` creates it: 0666 less the umask, where
    // a temporary file is created owner-only.
    #[cfg(unix)]
    if existing.is_none() {
        builder.permissions(std::os::unix::fs::PermissionsExt::from_mode(0o666));
    }
    // A folder the user cannot write refuses the temporary file itself.
    let mut temporary = builder.tempfile_in(folder)?;
    temporary.write_all(bytes)?;
    temporary.as_file().sync_all()?;
    // The original's permissions; WASI has none to keep (its
    // `set_permissions` is unsupported).
    #[cfg(not(target_os = "wasi"))]
    if let Some(metadata) = existing {
        std::fs::set_permissions(temporary.path(), metadata.permissions())?;
    }
    // Dropped on an error, the temporary file is deleted.
    persist_over(temporary, &target)
}

/// Replaces `path` with `bytes` atomically and flushes them to disk before
/// returning: [`write_atomically`], then the folder is flushed, so the
/// replace survives a crash. A missing folder is created. On failure the
/// temporary file is removed and `path` is left as it was.
///
/// # Errors
///
/// The folder or the file cannot be written.
pub fn write_durable(path: &Path, bytes: impl AsRef<[u8]>) -> io::Result<()> {
    let parent = path.parent().unwrap_or_else(|| Path::new("."));
    std::fs::create_dir_all(parent)?;
    write_atomically(path, bytes.as_ref())?;
    sync_dir(parent);
    Ok(())
}

/// Removes the file `path` and flushes its folder, so the removal survives a
/// crash. A path that is not there is already removed.
///
/// # Errors
///
/// The file cannot be removed.
pub fn remove_durable(path: &Path) -> io::Result<()> {
    if path.exists() {
        std::fs::remove_file(path)?;
        if let Some(parent) = path.parent() {
            sync_dir(parent);
        }
    }
    Ok(())
}

/// Persists a rename or an unlink; not every platform can open a folder.
fn sync_dir(dir: &Path) {
    #[cfg(unix)]
    if let Ok(handle) = std::fs::File::open(dir) {
        let _ = handle.sync_all();
    }
    #[cfg(not(unix))]
    let _ = dir;
}

/// Renames `temporary` over `target`.
///
/// On Windows the replace (`MoveFileExW` with `MOVEFILE_REPLACE_EXISTING`)
/// is not atomic against another writer of the same file: while one rename
/// is replacing the target, or a reader holds it open, a second one answers
/// `ERROR_ACCESS_DENIED`, `ERROR_SHARING_VIOLATION` or `ERROR_LOCK_VIOLATION`
/// and succeeds a moment later (the temporary file is whole and still ours).
/// Those, and only those, are tried again for a bounded time; every other
/// error, and a read-only target (which stays denied), is returned at once.
/// Elsewhere `rename` replaces atomically and there is nothing to retry.
fn persist_over(temporary: tempfile::NamedTempFile, target: &Path) -> io::Result<()> {
    #[cfg(not(windows))]
    {
        temporary
            .persist(target)
            .map(drop)
            .map_err(|failed| failed.error)
    }
    #[cfg(windows)]
    {
        let deadline = std::time::Instant::now() + std::time::Duration::from_secs(5);
        let mut temporary = temporary;
        loop {
            match temporary.persist(target) {
                Ok(_) => return Ok(()),
                Err(failed)
                    if replace_may_succeed_later(&failed.error, target)
                        && std::time::Instant::now() < deadline =>
                {
                    temporary = failed.file;
                    std::thread::sleep(std::time::Duration::from_millis(5));
                }
                Err(failed) => return Err(failed.error),
            }
        }
    }
}

/// Whether `error` from replacing `target` is one Windows clears by itself.
#[cfg(windows)]
fn replace_may_succeed_later(error: &io::Error, target: &Path) -> bool {
    clears_by_itself(error)
        && !std::fs::metadata(target).is_ok_and(|metadata| metadata.permissions().readonly())
}

/// Whether `error` is one Windows answers while another writer's replace of
/// the same file is under way (see [`persist_over`]).
#[cfg(windows)]
fn clears_by_itself(error: &io::Error) -> bool {
    const ERROR_ACCESS_DENIED: i32 = 5;
    const ERROR_SHARING_VIOLATION: i32 = 32;
    const ERROR_LOCK_VIOLATION: i32 = 33;
    matches!(
        error.raw_os_error(),
        Some(ERROR_ACCESS_DENIED | ERROR_SHARING_VIOLATION | ERROR_LOCK_VIOLATION)
    )
}

/// `look` at the target of a write. On Windows, while another writer's
/// replace of that file is under way, the file being replaced cannot be
/// opened for a moment (it answers as [`clears_by_itself`] says): the look
/// is tried again for a bounded time, as the replace itself is. Elsewhere it
/// runs once.
fn settled<T>(mut look: impl FnMut() -> io::Result<T>) -> io::Result<T> {
    #[cfg(windows)]
    {
        let deadline = std::time::Instant::now() + std::time::Duration::from_secs(5);
        loop {
            match look() {
                Err(error) if clears_by_itself(&error) && std::time::Instant::now() < deadline => {
                    std::thread::sleep(std::time::Duration::from_millis(5));
                }
                done => return done,
            }
        }
    }
    #[cfg(not(windows))]
    look()
}

/// What a path component is, as `normalise` folds it (`Component`, without
/// the text of a name).
#[verus_verify]
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Kind {
    /// A Windows prefix (`C:`): the start of the path, never folded away.
    Prefix,
    /// The root `/`: never folded away.
    Root,
    /// `.`: always dropped.
    Cur,
    /// `..`: drops the name before it, or nothing when none is.
    Parent,
    /// A file or folder name.
    Normal,
}

/// The components `normalise` keeps, as indexes into its components.
///
/// A `.` is dropped and a `..` drops the last name kept, and nothing else.
#[verus_spec(r =>
    ensures
        r.len() == kept(kinds@, kinds.len() as int).len(),
        forall|j: int|
            0 <= j < r.len() ==> #[trigger] r@[j] as int == kept(kinds@, kinds.len() as int)[j],
        // No `.` and no `..`, each index once and in order.
        forall|j: int|
            0 <= j < r.len() ==> #[trigger] r@[j] < kinds.len() && kinds@[r@[j] as int] != Kind::Cur
                && kinds@[r@[j] as int] != Kind::Parent,
        forall|j: int, k: int| 0 <= j < k < r.len() ==> #[trigger] r@[j] < #[trigger] r@[k],
)]
pub(crate) fn kept_components(kinds: &[Kind]) -> Vec<usize> {
    let mut out: Vec<usize> = Vec::new();
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= kinds.len(),
            out.len() == kept(kinds@, i as int).len(),
            forall|j: int|
                0 <= j < out.len() ==> #[trigger] out@[j] as int == kept(kinds@, i as int)[j],
            forall|j: int| 0 <= j < out.len() ==> #[trigger] out@[j] < i,
        decreases kinds.len() - i,
    ))]
    while i < kinds.len() {
        proof_decl! { let ghost before = kept(kinds@, i as int); }
        proof_decl! { let ghost old_out = out@; }
        let kind = kinds[i];
        proof! {
            assert(kept(kinds@, i as int + 1) == match kinds@[i as int] {
                Kind::Cur => before,
                Kind::Parent => if before.len() > 0 && kinds@[before.last()] == Kind::Normal {
                    before.drop_last()
                } else {
                    before
                },
                _ => before.push(i as int),
            });
        }
        match kind {
            Kind::Cur => {}
            Kind::Parent => {
                if out.is_empty() {
                    proof! {
                        assert(before.len() == 0);
                    };
                } else {
                    let top = out[out.len() - 1];
                    proof! {
                        assert(top as int == before[before.len() - 1]);
                        assert(before.last() == before[before.len() - 1]);
                    }
                    let top_is_name = matches!(kinds[top], Kind::Normal);
                    if top_is_name {
                        out.pop();
                        proof! {
                            assert(out@ =~= old_out.drop_last());
                            assert(before.drop_last().len() == out.len());
                        };
                    } else {
                        proof! {
                            assert(!(before.len() > 0 && kinds@[before.last()] == Kind::Normal));
                        };
                    }
                }
            }
            _ => {
                out.push(i);
                proof! {
                    assert(out@ =~= old_out.push(i));
                };
            }
        }
        proof! {
            let after = kept(kinds@, i as int + 1);
            assert(after.len() == out.len());
            assert forall|j: int| 0 <= j < out.len() implies #[trigger] out@[j] as int
                == after[j] by {
                match kinds@[i as int] {
                    Kind::Cur => {},
                    Kind::Parent => {
                        if before.len() > 0 && kinds@[before.last()] == Kind::Normal {
                            assert(after =~= before.drop_last());
                            assert(out@[j] == old_out[j]);
                        }
                    },
                    _ => {
                        if j < old_out.len() {
                            assert(out@[j] == old_out[j]);
                        }
                    },
                }
            }
        }
        i += 1;
    }
    proof! {
        lemma_kept_shape(kinds@, kinds.len() as int);
    }
    out
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

/// The components kept of the first `n` of `kinds`, as indexes: a `.` is
/// dropped, a `..` drops the last kept name (and nothing else: not a root or
/// prefix, not when nothing is kept), anything else is kept.
pub(crate) open spec fn kept(kinds: Seq<Kind>, n: int) -> Seq<int>
    decreases n,
{
    if n <= 0 {
        Seq::empty()
    } else {
        let before = kept(kinds, n - 1);
        match kinds[n - 1] {
            Kind::Cur => before,
            Kind::Parent => if before.len() > 0 && kinds[before.last()] == Kind::Normal {
                before.drop_last()
            } else {
                before
            },
            _ => before.push(n - 1),
        }
    }
}

/// Every index kept is of a prefix, a root or a name, and is below `n`, in
/// order: the result has no `.` or `..`.
proof fn lemma_kept_shape(kinds: Seq<Kind>, n: int)
    requires
        0 <= n <= kinds.len(),
    ensures
        forall|j: int|
            0 <= j < kept(kinds, n).len() ==> 0 <= #[trigger] kept(kinds, n)[j] < n && kinds[kept(
                kinds,
                n,
            )[j]] != Kind::Cur && kinds[kept(kinds, n)[j]] != Kind::Parent,
        forall|j: int, k: int|
            0 <= j < k < kept(kinds, n).len() ==> #[trigger] kept(kinds, n)[j] < #[trigger] kept(
                kinds,
                n,
            )[k],
    decreases n,
{
    if n > 0 {
        lemma_kept_shape(kinds, n - 1);
    }
}

/// Folding a list that has no `.` and no `..` keeps all of it: every index.
proof fn lemma_kept_all(kinds: Seq<Kind>, n: int)
    requires
        0 <= n <= kinds.len(),
        forall|i: int| 0 <= i < kinds.len() ==> kinds[i] != Kind::Cur && kinds[i] != Kind::Parent,
    ensures
        kept(kinds, n) == Seq::new(n as nat, |i: int| i),
    decreases n,
{
    if n > 0 {
        lemma_kept_all(kinds, n - 1);
        assert(kept(kinds, n) =~= Seq::new(n as nat, |i: int| i));
    }
}

/// What `normalise` leaves has no `.` and no `..`, and normalising it again
/// keeps all of it: the fold is idempotent.
pub(crate) proof fn lemma_normalise_idempotent(kinds: Seq<Kind>)
    ensures
        ({
            let out = kept(kinds, kinds.len() as int).map_values(|i: int| kinds[i]);
            &&& forall|j: int| 0 <= j < out.len() ==> out[j] != Kind::Cur && out[j] != Kind::Parent
            &&& kept(out, out.len() as int) == Seq::new(out.len(), |i: int| i)
        }),
{
    lemma_kept_shape(kinds, kinds.len() as int);
    let out = kept(kinds, kinds.len() as int).map_values(|i: int| kinds[i]);
    assert forall|j: int| 0 <= j < out.len() implies out[j] != Kind::Cur && out[j]
        != Kind::Parent by {
        assert(out[j] == kinds[kept(kinds, kinds.len() as int)[j]]);
    }
    lemma_kept_all(out, out.len() as int);
}

} // verus!

fn kind_of(component: Component<'_>) -> Kind {
    match component {
        Component::Prefix(_) => Kind::Prefix,
        Component::RootDir => Kind::Root,
        Component::CurDir => Kind::Cur,
        Component::ParentDir => Kind::Parent,
        Component::Normal(_) => Kind::Normal,
    }
}

/// `path` with `.` and `..` folded away, lexically.
///
/// Proved (#2621, `kept_components`): the result has no `.` or `..`
/// component, and normalising it again keeps every component.
pub fn normalise(path: &Path) -> PathBuf {
    let components: Vec<Component<'_>> = path.components().collect();
    let kinds: Vec<Kind> = components.iter().copied().map(kind_of).collect();
    let mut out = PathBuf::new();
    for index in kept_components(&kinds) {
        if let Some(component) = components.get(index) {
            out.push(component);
        }
    }
    out
}

#[derive(Debug, Default)]
struct Tree {
    files: BTreeMap<PathBuf, Vec<u8>>,
    dirs: BTreeSet<PathBuf>,
}

/// A filesystem in memory, for tests and for hosts that hold their files
/// (the language server's open buffers). Paths are taken lexically: no
/// links. It counts every read, by path ([`MemoryFs::reads`]).
#[derive(Debug, Default)]
pub struct MemoryFs {
    tree: RwLock<Tree>,
    reads: Mutex<HashMap<PathBuf, usize>>,
}

impl MemoryFs {
    /// An empty filesystem.
    pub fn new() -> Self {
        Self::default()
    }

    fn tree(&self) -> std::sync::RwLockReadGuard<'_, Tree> {
        self.tree.read().unwrap_or_else(PoisonError::into_inner)
    }

    fn tree_mut(&self) -> std::sync::RwLockWriteGuard<'_, Tree> {
        self.tree.write().unwrap_or_else(PoisonError::into_inner)
    }

    /// Writes `bytes` to `path`, creating its parent directories.
    pub fn write(&self, path: impl AsRef<Path>, bytes: impl Into<Vec<u8>>) {
        let path = normalise(path.as_ref());
        let mut tree = self.tree_mut();
        let mut parent = path.parent();
        while let Some(dir) = parent {
            if dir.as_os_str().is_empty() {
                break;
            }
            tree.dirs.insert(dir.to_path_buf());
            parent = dir.parent();
        }
        tree.files.insert(path, bytes.into());
    }

    /// Creates the directory `path` and its parents.
    pub fn create_dir(&self, path: impl AsRef<Path>) {
        let path = normalise(path.as_ref());
        let mut tree = self.tree_mut();
        let mut current = Some(path.as_path());
        while let Some(dir) = current {
            if dir.as_os_str().is_empty() {
                break;
            }
            tree.dirs.insert(dir.to_path_buf());
            current = dir.parent();
        }
    }

    /// Removes the file or directory tree at `path`; whether anything was
    /// there.
    pub fn remove(&self, path: impl AsRef<Path>) -> bool {
        let path = normalise(path.as_ref());
        let mut tree = self.tree_mut();
        let before = tree.files.len() + tree.dirs.len();
        tree.files.retain(|file, _| !file.starts_with(&path));
        tree.dirs.retain(|dir| !dir.starts_with(&path));
        before != tree.files.len() + tree.dirs.len()
    }

    /// Moves the file or directory tree at `from` to `to`, replacing what is
    /// there; whether anything moved.
    pub fn rename(&self, from: impl AsRef<Path>, to: impl AsRef<Path>) -> bool {
        let from = normalise(from.as_ref());
        let to = normalise(to.as_ref());
        if from == to || to.starts_with(&from) {
            return false;
        }
        let moved: Vec<(PathBuf, Vec<u8>)> = {
            let tree = self.tree();
            tree.files
                .iter()
                .filter(|(path, _)| path.starts_with(&from))
                .map(|(path, bytes)| (path.clone(), bytes.clone()))
                .collect()
        };
        let dirs: Vec<PathBuf> = self
            .tree()
            .dirs
            .iter()
            .filter(|dir| dir.starts_with(&from))
            .cloned()
            .collect();
        if moved.is_empty() && dirs.is_empty() {
            return false;
        }
        self.remove(&to);
        self.remove(&from);
        for dir in dirs {
            if let Ok(rest) = dir.strip_prefix(&from) {
                self.create_dir(to.join(rest));
            }
        }
        for (path, bytes) in moved {
            if let Ok(rest) = path.strip_prefix(&from) {
                let target = if rest.as_os_str().is_empty() {
                    to.clone()
                } else {
                    to.join(rest)
                };
                self.write(target, bytes);
            }
        }
        true
    }

    /// How many times each path was read.
    pub fn reads(&self) -> HashMap<PathBuf, usize> {
        self.reads
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .clone()
    }

    /// Forgets the read counts.
    pub fn reset_reads(&self) {
        self.reads
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .clear();
    }
}

fn not_found(path: &Path) -> io::Error {
    io::Error::new(
        io::ErrorKind::NotFound,
        format!("{} does not exist", path.display()),
    )
}

impl WriteFs for MemoryFs {
    fn replace(&self, path: &Path, before: &[u8], after: &[u8]) -> Result<(), WriteError> {
        let path = normalise(path);
        let mut tree = self.tree_mut();
        match tree.files.get_mut(&path) {
            Some(bytes) if bytes.as_slice() == before => {
                *bytes = after.to_vec();
                Ok(())
            }
            Some(_) => Err(WriteError::Changed),
            None => Err(WriteError::Io(not_found(&path))),
        }
    }

    fn write_durable(&self, path: &Path, bytes: &[u8]) -> io::Result<()> {
        self.write(path, bytes);
        Ok(())
    }

    fn remove_durable(&self, path: &Path) -> io::Result<()> {
        self.remove(path);
        Ok(())
    }

    fn rename_file(&self, from: &Path, to: &Path) -> io::Result<()> {
        if self.is_file(from) && self.rename(from, to) {
            Ok(())
        } else {
            Err(not_found(from))
        }
    }

    fn same_file(&self, a: &Path, b: &Path) -> bool {
        normalise(a) == normalise(b) && self.kind(a).is_ok()
    }
}

impl FileSystem for MemoryFs {
    fn stamp(&self, path: &Path) -> io::Result<Stamp> {
        let path = normalise(path);
        let tree = self.tree();
        tree.files
            .get(&path)
            .map(|bytes| Stamp::of_bytes(bytes))
            .ok_or_else(|| not_found(&path))
    }

    fn read(&self, path: &Path) -> io::Result<Vec<u8>> {
        let path = normalise(path);
        *self
            .reads
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .entry(path.clone())
            .or_default() += 1;
        let tree = self.tree();
        match tree.files.get(&path) {
            Some(bytes) => Ok(bytes.clone()),
            None if tree.dirs.contains(&path) => Err(io::Error::new(
                io::ErrorKind::IsADirectory,
                format!("{} is a directory", path.display()),
            )),
            None => Err(not_found(&path)),
        }
    }

    fn kind(&self, path: &Path) -> io::Result<EntryKind> {
        let path = normalise(path);
        let tree = self.tree();
        if tree.files.contains_key(&path) {
            Ok(EntryKind::File)
        } else if tree.dirs.contains(&path) || path.parent().is_none() {
            Ok(EntryKind::Dir)
        } else {
            Err(not_found(&path))
        }
    }

    fn read_dir(&self, path: &Path) -> io::Result<Vec<DirEntry>> {
        let path = normalise(path);
        let tree = self.tree();
        if !tree.dirs.contains(&path) && path.parent().is_some() {
            return Err(not_found(&path));
        }
        let child = |entry: &Path| {
            (entry.parent() == Some(path.as_path()))
                .then(|| entry.file_name())
                .flatten()
                .map(std::ffi::OsStr::to_os_string)
        };
        let mut entries: Vec<DirEntry> = tree
            .files
            .keys()
            .filter_map(|file| child(file))
            .map(|file_name| DirEntry {
                name: file_name.to_string_lossy().into_owned(),
                file_name,
                kind: EntryKind::File,
                symlink: false,
            })
            .collect();
        entries.extend(
            tree.dirs
                .iter()
                .filter_map(|dir| child(dir))
                .map(|file_name| DirEntry {
                    name: file_name.to_string_lossy().into_owned(),
                    file_name,
                    kind: EntryKind::Dir,
                    symlink: false,
                }),
        );
        Ok(entries)
    }

    fn resolve(&self, path: &Path) -> PathBuf {
        normalise(path)
    }
}

#[cfg(test)]
mod tests {
    use proptest::prelude::*;

    use super::*;

    #[test]
    fn a_file_length_at_the_text_bound_is_refused_below_it_is_not() {
        assert!(check_file_len(u64::from(u32::MAX) - 1).is_ok());
        let error = check_file_len(u64::from(u32::MAX)).unwrap_err();
        assert_eq!(error.kind(), io::ErrorKind::InvalidData);
        assert!(error.to_string().contains("too large"), "{error}");
        assert!(check_file_len(u64::MAX).is_err());
    }

    /// A sparse file of `len` bytes: the length is in its metadata, nothing
    /// is allocated, and the refusal comes before a byte is read. Unix only, as
    /// its one test.
    #[cfg(unix)]
    fn sparse(dir: &Path, len: u64) -> PathBuf {
        let path = dir.join("big.kql");
        std::fs::File::create(&path)
            .and_then(|file| file.set_len(len))
            .expect("a sparse file");
        path
    }

    #[test]
    fn a_file_at_the_limit_is_refused_and_below_it_is_read_on_every_platform() {
        let dir = tempfile::tempdir().expect("a directory");
        let path = dir.path().join("a.kql");
        std::fs::write(&path, b"12345678").expect("written");
        let error = read_bounded_within(&path, 8).unwrap_err();
        assert_eq!(error.kind(), io::ErrorKind::InvalidData);
        assert!(error.to_string().contains("too large"), "{error}");
        assert_eq!(read_bounded_within(&path, 9).expect("read"), b"12345678");
    }

    /// Unix only: a sparse file costs no disk there, where NTFS may reserve
    /// the 4 GiB (the test above holds the same decision on every platform).
    #[cfg(unix)]
    #[test]
    fn a_file_of_four_gib_is_refused_before_it_is_read() {
        let dir = tempfile::tempdir().expect("a directory");
        let path = sparse(dir.path(), u64::from(u32::MAX));
        for error in [
            read_bounded(&path).unwrap_err(),
            OsFs.read(&path).unwrap_err(),
        ] {
            assert_eq!(error.kind(), io::ErrorKind::InvalidData);
            assert!(error.to_string().contains("4294967295"), "{error}");
        }
    }

    #[test]
    fn a_small_file_is_read_whole() {
        let dir = tempfile::tempdir().expect("a directory");
        let path = dir.path().join("a.kql");
        std::fs::write(&path, "T | take 1\n").expect("written");
        assert_eq!(read_bounded(&path).expect("read"), b"T | take 1\n");
        assert_eq!(
            read_bounded(dir.path().join("missing")).unwrap_err().kind(),
            io::ErrorKind::NotFound
        );
    }

    /// `normalise` as it was written before its core became the proved
    /// [`kept_components`]: pushes and pops on the path.
    fn normalise_by_popping(path: &Path) -> PathBuf {
        let mut out = PathBuf::new();
        for component in path.components() {
            match component {
                Component::CurDir => {}
                Component::ParentDir => {
                    out.pop();
                }
                other => out.push(other),
            }
        }
        out
    }

    #[test]
    fn normalise_folds_dots_and_never_leaves_one() {
        for (path, expected) in [
            ("a/./b", "a/b"),
            ("a/../b", "b"),
            ("../a", "a"),
            ("a/b/../..", ""),
            ("a/../..", ""),
            ("/..", "/"),
            ("/a/../..", "/"),
            ("./a/", "a"),
            (".", ""),
            ("", ""),
            ("/a//b/./c/..", "/a/b"),
        ] {
            assert_eq!(
                normalise(Path::new(path)),
                PathBuf::from(expected),
                "{path}"
            );
        }
    }

    proptest! {
        /// The same answer as the pops, no `.` or `..` left, and normalising
        /// again changes nothing.
        #[test]
        fn normalise_is_what_it_was_and_idempotent(
            segments in prop::collection::vec(
                prop::sample::select(vec!["a", "b", "..", ".", "", "c.yaml", "/"]),
                0..9,
            ),
        ) {
            let path = PathBuf::from(segments.join("/"));
            let once = normalise(&path);
            prop_assert_eq!(&once, &normalise_by_popping(&path));
            prop_assert!(once
                .components()
                .all(|c| !matches!(c, Component::CurDir | Component::ParentDir)));
            prop_assert_eq!(normalise(&once), once);
        }
    }

    #[cfg(windows)]
    proptest! {
        /// The same on Windows, with prefixes: a `..` never pops a prefix
        /// or a root (the model's `kept`). No `/` inside a verbatim path,
        /// where it is part of a name that `PathBuf::push` would take for a
        /// root (docs/internal/proofs.md).
        #[test]
        fn normalise_is_what_it_was_and_idempotent_on_windows(
            prefix in prop::sample::select(vec![
                "", "C:", "C:\\", "\\\\?\\C:\\", "\\\\server\\share\\", "\\",
            ]),
            segments in prop::collection::vec(
                prop::sample::select(vec!["a", "b", "..", ".", "", "c.yaml", "\\"]),
                0..9,
            ),
        ) {
            let path = PathBuf::from(format!("{prefix}{}", segments.join("\\")));
            let once = normalise(&path);
            prop_assert_eq!(&once, &normalise_by_popping(&path));
            prop_assert!(once
                .components()
                .all(|c| !matches!(c, Component::CurDir | Component::ParentDir)));
            prop_assert_eq!(normalise(&once), once);
        }
    }

    #[test]
    fn memory_fs_writes_lists_renames_and_removes() {
        let fs = MemoryFs::new();
        fs.write("/ws/objects/rules/a.yaml", "a: 1\n");
        fs.create_dir("/ws/objects/threats");
        assert!(fs.is_dir(Path::new("/ws/objects")));
        assert!(fs.is_file(Path::new("/ws/objects/rules/a.yaml")));
        let mut names: Vec<String> = fs
            .read_dir(Path::new("/ws/objects"))
            .unwrap()
            .into_iter()
            .map(|e| e.name)
            .collect();
        names.sort();
        assert_eq!(names, ["rules", "threats"]);
        assert!(fs.rename("/ws/objects/rules", "/ws/objects/detections"));
        assert!(fs.is_file(Path::new("/ws/objects/detections/a.yaml")));
        assert!(!fs.is_dir(Path::new("/ws/objects/rules")));
        assert!(!fs.rename("/ws/nothing", "/ws/else"));
        assert!(!fs.rename("/ws/objects", "/ws/objects/inner"));
        assert!(fs.rename("/ws/objects/detections/a.yaml", "/ws/b.yaml"));
        assert_eq!(fs.read(Path::new("/ws/b.yaml")).unwrap(), b"a: 1\n");
        assert_eq!(fs.reads()[Path::new("/ws/b.yaml")], 1);
        fs.reset_reads();
        assert!(fs.reads().is_empty());
        assert!(fs.remove("/ws/objects"));
        assert!(!fs.remove("/ws/objects"));
        assert_eq!(
            fs.read(Path::new("/ws/objects")).unwrap_err().kind(),
            io::ErrorKind::NotFound
        );
        fs.create_dir("/ws/d");
        assert_eq!(
            fs.read(Path::new("/ws/d")).unwrap_err().kind(),
            io::ErrorKind::IsADirectory
        );
        assert!(fs.read_dir(Path::new("/ws/none")).is_err());
        assert_eq!(
            fs.resolve(Path::new("/ws/a/../b/./c")),
            PathBuf::from("/ws/b/c")
        );
    }

    #[test]
    fn memory_fs_replaces_only_what_it_still_holds() {
        let fs = MemoryFs::new();
        fs.write("/w/a.yaml", "a: 1\n");
        let stamp = fs.stamp(Path::new("/w/a.yaml")).unwrap();
        assert!(matches!(
            fs.replace(Path::new("/w/a.yaml"), b"a: 2\n", b"a: 3\n"),
            Err(WriteError::Changed)
        ));
        fs.replace(Path::new("/w/a.yaml"), b"a: 1\n", b"a: 3\n")
            .unwrap();
        assert_eq!(fs.read(Path::new("/w/a.yaml")).unwrap(), b"a: 3\n");
        assert_ne!(fs.stamp(Path::new("/w/a.yaml")).unwrap(), stamp);
        assert!(matches!(
            fs.replace(Path::new("/w/none.yaml"), b"", b""),
            Err(WriteError::Io(_))
        ));
        fs.rename_file(Path::new("/w/a.yaml"), Path::new("/w/b.yaml"))
            .unwrap();
        assert!(fs.is_file(Path::new("/w/b.yaml")));
        assert!(
            fs.rename_file(Path::new("/w/a.yaml"), Path::new("/w/c.yaml"))
                .is_err()
        );
        assert!(fs.same_file(Path::new("/w/b.yaml"), Path::new("/w/./b.yaml")));
        assert!(!fs.same_file(Path::new("/w/b.yaml"), Path::new("/w/B.yaml")));
        assert!(!case_only_rename(
            &fs,
            Path::new("/w/b.yaml"),
            Path::new("/w/B.yaml")
        ));
    }

    /// A case-insensitive filesystem, as macOS's and Windows' are: every name
    /// is looked up lowercased.
    struct Folding(MemoryFs);

    fn folded(path: &Path) -> PathBuf {
        PathBuf::from(path.to_string_lossy().to_lowercase())
    }

    impl FileSystem for Folding {
        fn read(&self, path: &Path) -> io::Result<Vec<u8>> {
            self.0.read(&folded(path))
        }
        fn kind(&self, path: &Path) -> io::Result<EntryKind> {
            self.0.kind(&folded(path))
        }
        fn read_dir(&self, path: &Path) -> io::Result<Vec<DirEntry>> {
            self.0.read_dir(&folded(path))
        }
        fn resolve(&self, path: &Path) -> PathBuf {
            self.0.resolve(&folded(path))
        }
    }

    impl WriteFs for Folding {
        fn replace(&self, path: &Path, before: &[u8], after: &[u8]) -> Result<(), WriteError> {
            self.0.replace(&folded(path), before, after)
        }
        fn write_durable(&self, path: &Path, bytes: &[u8]) -> io::Result<()> {
            self.0.write_durable(&folded(path), bytes)
        }
        fn remove_durable(&self, path: &Path) -> io::Result<()> {
            self.0.remove_durable(&folded(path))
        }
        fn rename_file(&self, from: &Path, to: &Path) -> io::Result<()> {
            self.0.rename_file(&folded(from), &folded(to))
        }
        fn same_file(&self, a: &Path, b: &Path) -> bool {
            self.0.same_file(&folded(a), &folded(b))
        }
    }

    #[test]
    fn a_rename_is_case_only_when_both_names_are_one_file() {
        let folding = Folding(MemoryFs::new());
        folding.0.write("/w/rule.yaml", "x");
        let sensitive = MemoryFs::new();
        sensitive.write("/w/Rule.yaml", "x");
        sensitive.write("/w/rule.yaml", "y");
        let case_only = |fs: &dyn WriteFs, from: &str, to: &str| {
            case_only_rename(fs, Path::new(from), Path::new(to))
        };
        // #1614: names that differ only in case, of one file, with no staged
        // name in the way.
        assert!(case_only(&folding, "/w/Rule.yaml", "/w/rule.yaml"));
        assert!(case_only(&folding, "/w/rule.yaml", "/w/RULE.yaml"));
        // The same name, other names, or a destination that is not there.
        assert!(!case_only(&folding, "/w/rule.yaml", "/w/rule.yaml"));
        assert!(!case_only(&folding, "/w/rule.yaml", "/w/other.yaml"));
        assert!(!case_only(&folding, "/w/Gone.yaml", "/w/gone.yaml"));
        // Two files whose names differ only in case are not one file.
        assert!(!case_only(&sensitive, "/w/Rule.yaml", "/w/rule.yaml"));
        // A staged name left by an earlier rename is in the way.
        folding
            .0
            .write(format!("/w/rule.yaml{CASE_RENAME_SUFFIX}"), "z");
        assert!(!case_only(&folding, "/w/Rule.yaml", "/w/rule.yaml"));
    }

    #[test]
    fn os_fs_same_file_is_one_inode() {
        let dir = tempfile::tempdir().unwrap();
        let (a, b) = (dir.path().join("a"), dir.path().join("b"));
        std::fs::write(&a, "x").unwrap();
        std::fs::write(&b, "x").unwrap();
        // #1614: a file is itself, by another spelling (and on unix by a hard
        // link: one inode), and not another file of the same bytes, nor a
        // missing one. Windows compares canonical paths, and a hard link
        // canonicalizes to its own name there.
        assert!(OsFs.same_file(&a, &a));
        assert!(OsFs.same_file(&a, &dir.path().join(".").join("a")));
        #[cfg(unix)]
        {
            let link = dir.path().join("link");
            std::fs::hard_link(&a, &link).unwrap();
            assert!(OsFs.same_file(&a, &link));
        }
        assert!(!OsFs.same_file(&a, &b));
        assert!(!OsFs.same_file(&a, &dir.path().join("missing")));
        assert!(!OsFs.same_file(&dir.path().join("missing"), &a));
    }

    #[test]
    fn os_fs_a_rename_that_fails_leaves_the_file_where_it_was() {
        let dir = tempfile::tempdir().unwrap();
        let from = dir.path().join("rule.yaml");
        std::fs::write(&from, "x").unwrap();
        // #1614: not a case-only rename, so one rename, which fails whole.
        assert!(
            OsFs.rename_file(&from, &dir.path().join("missing").join("rule.yaml"))
                .is_err()
        );
        let names: Vec<String> = std::fs::read_dir(dir.path())
            .unwrap()
            .map(|entry| entry.unwrap().file_name().to_string_lossy().into_owned())
            .collect();
        assert_eq!(names, ["rule.yaml"]);
    }

    /// #1614: the temporary file is made in the target's folder, so the
    /// rename that replaces the target never crosses filesystems: a target
    /// on `/dev/shm` (tmpfs), away from the working directory's disk, is
    /// written. (Where there is no `/dev/shm` there is nothing to show.)
    #[cfg(target_os = "linux")]
    #[test]
    fn an_atomic_write_stays_in_the_targets_folder() {
        let shm = Path::new("/dev/shm");
        if !shm.is_dir() {
            return;
        }
        let dir = tempfile::tempdir_in(shm).unwrap();
        let path = dir.path().join("r.yaml");
        write_atomically(&path, b"new").unwrap();
        write_atomically(&path, b"newer").unwrap();
        assert_eq!(std::fs::read(&path).unwrap(), b"newer");
        assert_eq!(std::fs::read_dir(dir.path()).unwrap().count(), 1);
    }

    /// #1614: a target whose resolved path is longer than the system allows
    /// (here reached through a short chain of links) cannot be resolved, so
    /// it is refused, whether the file exists or not, rather than written
    /// somewhere its folder cannot be named.
    #[cfg(target_os = "linux")]
    #[test]
    fn an_atomic_write_refuses_a_path_too_long_to_resolve() {
        let dir = tempfile::tempdir().unwrap();
        let long = "d".repeat(250);
        // `s<k>` links to `s<k-1>/<long>`: its resolved path holds k long names.
        std::fs::create_dir(dir.path().join(&long)).unwrap();
        std::os::unix::fs::symlink(&long, dir.path().join("s1")).unwrap();
        for k in 2..=20 {
            std::fs::create_dir(dir.path().join(format!("s{}", k - 1)).join(&long)).unwrap();
            std::os::unix::fs::symlink(
                format!("s{}/{long}", k - 1),
                dir.path().join(format!("s{k}")),
            )
            .unwrap();
        }
        let folder = dir.path().join("s20");
        assert!(folder.is_dir(), "the chain resolves for the kernel");
        let existing = folder.join("r.yaml");
        std::fs::write(&existing, "old").unwrap();
        for path in [&existing, &folder.join("new.yaml")] {
            let error = write_atomically(path, b"x").unwrap_err();
            assert_eq!(error.kind(), io::ErrorKind::InvalidFilename, "{path:?}");
        }
        assert_eq!(std::fs::read(&existing).unwrap(), b"old");
        assert!(!folder.join("new.yaml").exists());
    }

    /// #1614: a new file's "not found" is an answer, not something to wait
    /// out: the write is at once.
    #[cfg(windows)]
    #[test]
    fn a_new_file_is_written_at_once() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("new.yaml");
        let started = std::time::Instant::now();
        write_atomically(&path, b"x").unwrap();
        assert!(started.elapsed() < std::time::Duration::from_secs(4));
        assert_eq!(std::fs::read(&path).unwrap(), b"x");
    }

    #[test]
    fn an_atomic_write_replaces_the_file_with_a_new_one() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("r.yaml");
        std::fs::write(&path, "old").unwrap();
        let held = std::fs::File::open(&path).unwrap();
        // #1614: a regular file is replaced, not written in place: what a
        // reader holds open is the old file, whole.
        #[cfg(not(windows))]
        {
            write_atomically(&path, b"new").unwrap();
            assert_eq!(std::fs::read(&path).unwrap(), b"new");
        }
        // Windows refuses to replace a file another handle holds open, even
        // one shared for deletion: the write waits out its retries and
        // fails, and the file is the old one, whole.
        #[cfg(windows)]
        {
            let error = write_atomically(&path, b"new").unwrap_err();
            assert_eq!(error.kind(), std::io::ErrorKind::PermissionDenied);
            assert_eq!(std::fs::read(&path).unwrap(), b"old");
        }
        let mut old = String::new();
        std::io::Read::read_to_string(&mut &held, &mut old).unwrap();
        assert_eq!(old, "old");
        // Once the reader lets go, the file is replaced on every platform.
        drop(held);
        write_atomically(&path, b"newer").unwrap();
        assert_eq!(std::fs::read(&path).unwrap(), b"newer");
    }

    /// #1614: a read-only target stays denied: the write fails, and at once,
    /// not after the retries a replace under way gets.
    #[cfg(windows)]
    #[test]
    fn a_read_only_target_is_refused_at_once() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("r.yaml");
        std::fs::write(&path, "x").unwrap();
        let mut permissions = std::fs::metadata(&path).unwrap().permissions();
        permissions.set_readonly(true);
        std::fs::set_permissions(&path, permissions.clone()).unwrap();
        let started = std::time::Instant::now();
        assert!(write_atomically(&path, b"y").is_err());
        assert!(started.elapsed() < std::time::Duration::from_secs(4));
        assert_eq!(std::fs::read(&path).unwrap(), b"x");
        #[expect(
            clippy::permissions_set_readonly_false,
            reason = "the temporary folder is removed after"
        )]
        permissions.set_readonly(false);
        std::fs::set_permissions(&path, permissions).unwrap();
    }

    /// #1614: only the three errors another writer's replace answers are
    /// waited out, and never against a read-only target, which stays denied.
    #[cfg(windows)]
    #[test]
    fn only_a_replace_under_way_is_waited_out() {
        for (code, clears) in [(5, true), (32, true), (33, true), (2, false), (183, false)] {
            assert_eq!(
                clears_by_itself(&io::Error::from_raw_os_error(code)),
                clears,
                "{code}"
            );
        }
        assert!(!clears_by_itself(&io::Error::other("no code")));
        let dir = tempfile::tempdir().unwrap();
        let target = dir.path().join("r.yaml");
        std::fs::write(&target, "x").unwrap();
        let denied = io::Error::from_raw_os_error(5);
        assert!(replace_may_succeed_later(&denied, &target));
        assert!(replace_may_succeed_later(
            &denied,
            &dir.path().join("missing")
        ));
        assert!(!replace_may_succeed_later(
            &io::Error::from_raw_os_error(2),
            &target
        ));
        let mut permissions = std::fs::metadata(&target).unwrap().permissions();
        permissions.set_readonly(true);
        std::fs::set_permissions(&target, permissions.clone()).unwrap();
        assert!(!replace_may_succeed_later(&denied, &target));
        #[expect(
            clippy::permissions_set_readonly_false,
            reason = "the temporary folder is removed after"
        )]
        permissions.set_readonly(false);
        std::fs::set_permissions(&target, permissions).unwrap();
    }

    #[test]
    fn os_fs_replaces_through_a_temporary_file_keeping_the_mode_and_links() {
        let dir = tempfile::tempdir().unwrap();
        let file = dir.path().join("rule.yaml");
        std::fs::write(&file, "severity: high\n").unwrap();
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt as _;
            std::fs::set_permissions(&file, std::fs::Permissions::from_mode(0o640)).unwrap();
        }
        #[cfg(unix)]
        let link = {
            let link = dir.path().join("link.yaml");
            std::os::unix::fs::symlink(&file, &link).unwrap();
            link
        };
        #[cfg(not(unix))]
        let link = file.clone();
        let fs = OsFs;
        let stamp = fs.stamp(&file).unwrap();
        assert_eq!(stamp.len, 15);
        // Saved since it was read: left alone.
        assert!(matches!(
            fs.replace(&link, b"severity: low\n", b"severity: High\n"),
            Err(WriteError::Changed)
        ));
        fs.replace(&link, b"severity: high\n", b"severity: High\n")
            .unwrap();
        assert_eq!(std::fs::read(&file).unwrap(), b"severity: High\n");
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt as _;
            assert!(std::fs::symlink_metadata(&link).unwrap().is_symlink());
            let mode = std::fs::metadata(&file).unwrap().permissions().mode();
            assert_eq!(mode & 0o777, 0o640);
        }
        let names: Vec<String> = std::fs::read_dir(dir.path())
            .unwrap()
            .map(|entry| entry.unwrap().file_name().to_string_lossy().into_owned())
            .filter(|name| name.starts_with(".rule.yaml."))
            .collect();
        assert!(names.is_empty(), "{names:?}");
        let moved = dir.path().join("moved.yaml");
        fs.rename_file(&file, &moved).unwrap();
        assert!(moved.is_file() && !file.exists());
        assert!(fs.same_file(&moved, &moved));
        assert!(!fs.same_file(&moved, &dir.path().join("none.yaml")));
        assert!(matches!(
            fs.replace(&dir.path().join("none.yaml"), b"", b""),
            Err(WriteError::Io(_))
        ));
    }

    #[test]
    fn an_atomic_write_replaces_the_file_and_leaves_no_temporary_file() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("ledger.jsonl");
        write_atomically(&path, b"one").unwrap();
        write_atomically(&path, b"two").unwrap();
        assert_eq!(std::fs::read(&path).unwrap(), b"two");
        assert_eq!(std::fs::read_dir(dir.path()).unwrap().count(), 1);
        // A missing folder is an error, and nothing is written.
        assert!(write_atomically(&dir.path().join("none/x"), b"x").is_err());
        assert_eq!(std::fs::read_dir(dir.path()).unwrap().count(), 1);
    }

    /// A file name as long as a file system takes is written, though its
    /// temporary file's name adds to it (#4686).
    #[cfg(unix)]
    #[test]
    fn an_atomic_write_takes_the_longest_file_name() {
        let dir = tempfile::tempdir().unwrap();
        for name in ["a".repeat(255), "é".repeat(127), "\u{1f600}".repeat(63)] {
            let path = dir.path().join(name);
            write_atomically(&path, b"one").unwrap();
            write_atomically(&path, b"two").unwrap();
            assert_eq!(std::fs::read(&path).unwrap(), b"two");
        }
        assert_eq!(std::fs::read_dir(dir.path()).unwrap().count(), 3);
    }

    #[test]
    fn an_atomic_write_takes_a_temporary_name_no_other_writer_has() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("ledger.jsonl");
        // The fixed names earlier writers used are taken (by folders, which a
        // file cannot be written over): the write does not need them.
        for taken in ["ledger.jsonl.tmp", ".ledger.jsonl.tmp"] {
            std::fs::create_dir(dir.path().join(taken)).unwrap();
        }
        write_atomically(&path, b"x").unwrap();
        assert_eq!(std::fs::read(&path).unwrap(), b"x");
        // Writers at once: each write lands whole, and none fails on
        // another's temporary file.
        std::thread::scope(|scope| {
            for writer in 0..8u8 {
                let path = &path;
                scope.spawn(move || {
                    for _ in 0..20 {
                        write_atomically(path, &[writer; 64]).unwrap();
                    }
                });
            }
        });
        let last = std::fs::read(&path).unwrap();
        assert_eq!(last.len(), 64);
        assert!(last.iter().all(|byte| *byte == last[0]));
        assert_eq!(std::fs::read_dir(dir.path()).unwrap().count(), 3);
    }

    /// A reader holding the file open without sharing delete (a virus
    /// scanner, an editor) blocks the replace on Windows for a moment: the
    /// write waits for it rather than failing.
    #[cfg(windows)]
    #[test]
    fn an_atomic_write_waits_for_a_reader_to_let_go_of_the_file() {
        use std::os::windows::fs::OpenOptionsExt as _;
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("ledger.jsonl");
        std::fs::write(&path, b"old").unwrap();
        // FILE_SHARE_READ | FILE_SHARE_WRITE, not FILE_SHARE_DELETE.
        let held = std::fs::OpenOptions::new()
            .read(true)
            .share_mode(0b11)
            .open(&path)
            .unwrap();
        let reader = std::thread::spawn(move || {
            std::thread::sleep(std::time::Duration::from_millis(200));
            drop(held);
        });
        write_atomically(&path, b"new").unwrap();
        reader.join().unwrap();
        assert_eq!(std::fs::read(&path).unwrap(), b"new");
        assert_eq!(std::fs::read_dir(dir.path()).unwrap().count(), 1);
    }

    /// The temporary file is created owner-only: a rule committed as 0644
    /// must not come back owner-only (#987), and a new file is created as
    /// `std::fs::write` creates one.
    #[cfg(unix)]
    #[test]
    fn an_atomic_write_keeps_the_permission_bits() {
        use std::os::unix::fs::PermissionsExt;
        let mode = |path: &Path| std::fs::metadata(path).unwrap().permissions().mode() & 0o7777;
        for kept in [0o644, 0o640, 0o755] {
            let dir = tempfile::tempdir().unwrap();
            let path = dir.path().join("r.yaml");
            std::fs::write(&path, "x").unwrap();
            std::fs::set_permissions(&path, std::fs::Permissions::from_mode(kept)).unwrap();
            write_atomically(&path, b"y").unwrap();
            assert_eq!(mode(&path), kept, "{kept:o}");
            assert_eq!(std::fs::read(&path).unwrap(), b"y");
        }
        let dir = tempfile::tempdir().unwrap();
        std::fs::write(dir.path().join("plain"), "x").unwrap();
        write_atomically(&dir.path().join("atomic"), b"x").unwrap();
        assert_eq!(
            mode(&dir.path().join("atomic")),
            mode(&dir.path().join("plain"))
        );
    }

    #[cfg(unix)]
    #[test]
    fn an_atomic_write_through_a_link_replaces_the_file_it_names() {
        let dir = tempfile::tempdir().unwrap();
        let target = dir.path().join("target.md");
        let link = dir.path().join("link.md");
        std::fs::write(&target, "old").unwrap();
        std::os::unix::fs::symlink(&target, &link).unwrap();
        write_atomically(&link, b"new").unwrap();
        assert!(
            std::fs::symlink_metadata(&link)
                .unwrap()
                .file_type()
                .is_symlink()
        );
        assert_eq!(std::fs::read(&target).unwrap(), b"new");
    }

    #[test]
    fn os_fs_resolves_paths_that_do_not_exist_yet() {
        let dir = std::env::temp_dir().join(format!("opentide-ws-fs-{}", std::process::id()));
        std::fs::create_dir_all(dir.join("a")).unwrap();
        std::fs::write(dir.join("a/f.yaml"), "x: 1\n").unwrap();
        let fs = OsFs;
        let resolved = fs.resolve(&dir.join("a/../a/missing/x.yaml"));
        assert!(resolved.is_absolute());
        assert!(resolved.ends_with("a/missing/x.yaml"));
        assert_eq!(fs.kind(&dir.join("a")).unwrap(), EntryKind::Dir);
        assert_eq!(fs.kind(&dir.join("a/f.yaml")).unwrap(), EntryKind::File);
        assert_eq!(fs.read(&dir.join("a/f.yaml")).unwrap(), b"x: 1\n");
        let entries = fs.read_dir(&dir.join("a")).unwrap();
        assert_eq!(entries.len(), 1);
        assert_eq!(entries[0].name, "f.yaml");
        assert!(!entries[0].symlink);
        assert!(fs.kind(&dir.join("nothing")).is_err());
        std::fs::remove_dir_all(&dir).unwrap();
    }

    /// A path resolved in one call (it exists, with no `.` or `..`) is what
    /// the walk one component at a time resolves it to, through linked
    /// folders and files, and a path the fast way does not take (one that
    /// does not exist, one with `..`) is still walked.
    #[cfg(unix)]
    #[test]
    fn os_fs_resolves_an_existing_path_as_the_walk_does() {
        use std::os::unix::fs::symlink;
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        std::fs::create_dir_all(root.join("real/rules")).unwrap();
        std::fs::write(root.join("real/rules/r.yaml"), "x: 1\n").unwrap();
        // A linked folder, a linked file, and a link to a link.
        symlink(root.join("real"), root.join("linked")).unwrap();
        symlink(
            root.join("real/rules/r.yaml"),
            root.join("real/rules/l.yaml"),
        )
        .unwrap();
        symlink(root.join("linked"), root.join("twice")).unwrap();
        // A relative link that climbs out of the folder it is in.
        symlink("../real/rules", root.join("real/up")).unwrap();
        let fs = OsFs;
        for path in [
            "real/rules/r.yaml",
            "linked/rules/r.yaml",
            "linked/rules/l.yaml",
            "twice/rules/l.yaml",
            "real/up/r.yaml",
            "linked/up/../rules/r.yaml",
            "linked/rules/missing.yaml",
            "twice/missing/x.yaml",
            "real",
            "linked",
        ] {
            let path = root.join(path);
            let walked = resolve_by_component(&std::path::absolute(&path).unwrap());
            assert_eq!(fs.resolve(&path), walked, "{}", path.display());
        }
        let target = dunce::canonicalize(root.join("real/rules/r.yaml")).unwrap();
        assert_eq!(fs.resolve(&root.join("twice/rules/l.yaml")), target);
        assert_eq!(fs.resolve(&root.join("real/up/r.yaml")), target);
    }

    /// [`walk`] names each folder before what it holds, siblings by name, and
    /// a link as a link: one back up the tree is not entered. A folder that
    /// is not there holds nothing, and [`list`] says why.
    #[cfg(unix)]
    #[test]
    fn a_walk_is_in_order_and_follows_no_link() {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        std::fs::create_dir_all(root.join("b/inner")).unwrap();
        std::fs::write(root.join("b/inner/z.yaml"), "").unwrap();
        std::fs::write(root.join("b/a.yaml"), "").unwrap();
        std::fs::write(root.join("a.yaml"), "").unwrap();
        std::os::unix::fs::symlink(root, root.join("b/up")).unwrap();
        let kind = |entry: &Listed| match (entry.is_dir(), entry.is_file(), entry.is_symlink()) {
            (true, false, false) => "folder",
            (false, true, false) => "file",
            (false, false, true) => "link",
            _ => "other",
        };
        let entries = walk(root);
        let walked: Vec<(&Path, &str)> = entries
            .iter()
            .map(|entry| (entry.path().strip_prefix(root).unwrap(), kind(entry)))
            .collect();
        assert_eq!(
            walked,
            [
                (Path::new("a.yaml"), "file"),
                (Path::new("b"), "folder"),
                (Path::new("b/a.yaml"), "file"),
                (Path::new("b/inner"), "folder"),
                (Path::new("b/inner/z.yaml"), "file"),
                (Path::new("b/up"), "link"),
            ]
        );
        let names: Vec<&OsStr> = entries.iter().map(Listed::file_name).collect();
        assert_eq!(names, ["a.yaml", "b", "a.yaml", "inner", "z.yaml", "up"]);
        assert!(walk(&root.join("none")).is_empty());
        let error = list(&root.join("none")).unwrap_err();
        assert_eq!(error.kind(), io::ErrorKind::NotFound);
    }

    /// A folder's entries say what each is without a call per entry, as
    /// `kind` would: a folder, a file, and a link by what it leads to (a
    /// broken one, neither).
    #[cfg(unix)]
    #[test]
    fn os_fs_lists_each_entry_as_kind_names_it() {
        use std::os::unix::fs::symlink;
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        std::fs::create_dir(root.join("folder")).unwrap();
        std::fs::write(root.join("file.yaml"), "x: 1\n").unwrap();
        symlink(root.join("folder"), root.join("to-folder")).unwrap();
        symlink(root.join("file.yaml"), root.join("to-file.yaml")).unwrap();
        symlink(root.join("nothing"), root.join("broken.yaml")).unwrap();
        let fs = OsFs;
        let mut entries = fs.read_dir(root).unwrap();
        entries.sort_by(|a, b| a.name.cmp(&b.name));
        let listed: Vec<(&str, EntryKind, bool)> = entries
            .iter()
            .map(|entry| (entry.name.as_str(), entry.kind, entry.symlink))
            .collect();
        assert_eq!(
            listed,
            [
                ("broken.yaml", EntryKind::Other, true),
                ("file.yaml", EntryKind::File, false),
                ("folder", EntryKind::Dir, false),
                ("to-file.yaml", EntryKind::File, true),
                ("to-folder", EntryKind::Dir, true),
            ]
        );
        for entry in &entries {
            let kind = fs.kind(&root.join(&entry.name)).unwrap_or(EntryKind::Other);
            assert_eq!(entry.kind, kind, "{}", entry.name);
        }
    }
}
