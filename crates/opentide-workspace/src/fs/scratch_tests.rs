use std::io;
use std::path::Path;
use std::sync::Arc;

use super::Scratch;
use crate::MemoryFs;
use crate::fs::{EntryKind, FileSystem, Stamp, WriteError, WriteFs};

/// A base holding `/ws/states/a.json` and `/ws/states/b.json`, and a
/// scratch over it.
fn over() -> (Arc<MemoryFs>, Scratch) {
    let base = Arc::new(MemoryFs::new());
    base.write("/ws/states/a.json", "a");
    base.write("/ws/states/b.json", "b");
    let scratch = Scratch::new(base.clone());
    (base, scratch)
}

fn names(fs: &dyn FileSystem, folder: &str) -> Vec<(String, EntryKind)> {
    let mut names: Vec<(String, EntryKind)> = fs
        .read_dir(Path::new(folder))
        .unwrap()
        .into_iter()
        .map(|entry| (entry.name, entry.kind))
        .collect();
    names.sort_by(|a, b| a.0.cmp(&b.0));
    names
}

#[test]
fn a_write_and_a_removal_are_read_back_and_the_base_is_left_alone() {
    let (base, scratch) = over();
    scratch
        .write_durable(Path::new("/ws/states/a.json"), b"A")
        .unwrap();
    scratch
        .remove_durable(Path::new("/ws/states/b.json"))
        .unwrap();
    assert_eq!(scratch.read(Path::new("/ws/states/a.json")).unwrap(), b"A");
    let gone = scratch.read(Path::new("/ws/states/b.json")).unwrap_err();
    assert_eq!(gone.kind(), io::ErrorKind::NotFound);
    assert_eq!(
        scratch
            .kind(Path::new("/ws/states/b.json"))
            .unwrap_err()
            .kind(),
        io::ErrorKind::NotFound
    );
    assert_eq!(
        scratch.stamp(Path::new("/ws/states/a.json")).unwrap(),
        Stamp::of_bytes(b"A")
    );
    assert_eq!(
        names(&scratch, "/ws/states"),
        [("a.json".to_owned(), EntryKind::File)]
    );
    // The base still has both files as they were.
    assert_eq!(base.read(Path::new("/ws/states/a.json")).unwrap(), b"a");
    assert_eq!(base.read(Path::new("/ws/states/b.json")).unwrap(), b"b");
}

#[test]
fn a_file_written_in_a_new_folder_makes_the_folder() {
    let (_, scratch) = over();
    scratch
        .write_durable(Path::new("/ws/new/deep/c.json"), b"c")
        .unwrap();
    assert_eq!(scratch.kind(Path::new("/ws/new")).unwrap(), EntryKind::Dir);
    assert_eq!(
        scratch.kind(Path::new("/ws/new/deep/c.json")).unwrap(),
        EntryKind::File
    );
    assert_eq!(
        names(&scratch, "/ws"),
        [
            ("new".to_owned(), EntryKind::Dir),
            ("states".to_owned(), EntryKind::Dir)
        ]
    );
    assert_eq!(
        names(&scratch, "/ws/new/deep"),
        [("c.json".to_owned(), EntryKind::File)]
    );
    // A folder nothing is in is still missing.
    assert_eq!(
        scratch.read_dir(Path::new("/ws/none")).unwrap_err().kind(),
        io::ErrorKind::NotFound
    );
    assert_eq!(
        scratch.kind(Path::new("/ws/none")).unwrap_err().kind(),
        io::ErrorKind::NotFound
    );
}

#[test]
fn a_file_written_again_after_its_removal_is_back() {
    let (_, scratch) = over();
    let path = Path::new("/ws/states/b.json");
    scratch.remove_durable(path).unwrap();
    scratch.write_durable(path, b"B").unwrap();
    assert_eq!(scratch.read(path).unwrap(), b"B");
    assert_eq!(
        names(&scratch, "/ws/states"),
        [
            ("a.json".to_owned(), EntryKind::File),
            ("b.json".to_owned(), EntryKind::File)
        ]
    );
}

#[test]
fn a_replace_holds_only_while_the_file_has_its_before() {
    let (base, scratch) = over();
    let path = Path::new("/ws/states/a.json");
    assert!(matches!(
        scratch.replace(path, b"other", b"x"),
        Err(WriteError::Changed)
    ));
    scratch.replace(path, b"a", b"x").unwrap();
    assert_eq!(scratch.read(path).unwrap(), b"x");
    assert!(matches!(
        scratch.replace(Path::new("/ws/states/none.json"), b"", b"x"),
        Err(WriteError::Io(_))
    ));
    assert_eq!(base.read(path).unwrap(), b"a");
}

#[test]
fn a_rename_moves_the_bytes_and_a_case_only_one_keeps_them() {
    let (base, scratch) = over();
    scratch
        .rename_file(
            Path::new("/ws/states/a.json"),
            Path::new("/ws/states/c.json"),
        )
        .unwrap();
    assert_eq!(scratch.read(Path::new("/ws/states/c.json")).unwrap(), b"a");
    assert!(scratch.read(Path::new("/ws/states/a.json")).is_err());
    assert!(scratch.same_file(
        Path::new("/ws/states/c.json"),
        Path::new("/ws/states/c.json")
    ));
    assert!(!scratch.same_file(
        Path::new("/ws/states/a.json"),
        Path::new("/ws/states/a.json")
    ));
    // A rename onto itself keeps the file.
    scratch
        .rename_file(
            Path::new("/ws/states/b.json"),
            Path::new("/ws/states/b.json"),
        )
        .unwrap();
    assert_eq!(scratch.read(Path::new("/ws/states/b.json")).unwrap(), b"b");
    assert!(
        scratch
            .rename_file(Path::new("/ws/states/none.json"), Path::new("/ws/x.json"))
            .is_err()
    );
    assert_eq!(base.read(Path::new("/ws/states/a.json")).unwrap(), b"a");
}

/// A removed entry that is a symbolic link is keyed by its target, as every
/// change is: the listing drops it all the same.
#[cfg(unix)]
#[test]
fn a_removed_link_is_gone_from_its_folders_listing() {
    let dir = tempfile::tempdir().unwrap();
    let records = dir.path().join("records");
    std::fs::create_dir_all(&records).unwrap();
    std::fs::create_dir_all(dir.path().join("elsewhere")).unwrap();
    std::fs::write(dir.path().join("elsewhere/target.json"), "t").unwrap();
    std::fs::write(records.join("kept.json"), "k").unwrap();
    std::os::unix::fs::symlink(
        dir.path().join("elsewhere/target.json"),
        records.join("link.json"),
    )
    .unwrap();
    let scratch = Scratch::new(Arc::new(crate::OsFs));
    scratch.remove_durable(&records.join("link.json")).unwrap();
    let listed = names(&scratch, records.to_str().unwrap());
    assert_eq!(listed, [("kept.json".to_owned(), EntryKind::File)]);
    // The disk keeps both.
    assert!(records.join("link.json").exists());
    assert!(dir.path().join("elsewhere/target.json").exists());
}
