//! The editor's signal library against `validate`'s (#4072, RFC 0011): the same files, once
//! loaded by `opentide-workspace` (`Index::signals`, which `validate` resolves bindings
//! against) and once indexed by the editor (`SignalLibrary`, scoped to the folders the
//! workspace's configuration names), must give every signal UUID to the same owner, in the
//! same order. The two conformance workspaces of the specification (vendored in
//! `tests/fixtures/specifications/signal-reuse`, valid and invalid) are the common case; a
//! workspace of malformed files that `validate` reports and still indexes is the edge: an
//! objective that writes its UUID only at the top level, a number for a UUID, both written,
//! and a UUID in another case.

#![expect(clippy::expect_used, reason = "a test: a panic is a failed test")]

use opentide_analysis::tide::{IndexedObject, SignalLibrary, SignalScope, index_object};
use opentide_workspace::{FileSystem, MemoryFs, RootOptions, Workspace};
use std::path::{Path, PathBuf};
use std::sync::Arc;

/// A file of a workspace: the family's folder it is in, its name and its text.
struct File {
    folder: &'static str,
    name: String,
    text: String,
}

fn fixture(which: &str) -> Vec<File> {
    let base = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/fixtures/specifications/signal-reuse")
        .join(which);
    let mut files = Vec::new();
    for folder in ["threats", "objectives", "rules"] {
        let dir = base.join(folder);
        for entry in std::fs::read_dir(&dir).expect("a fixture folder") {
            let path = entry.expect("an entry").path();
            files.push(File {
                folder,
                name: path
                    .file_name()
                    .expect("a name")
                    .to_string_lossy()
                    .into_owned(),
                text: std::fs::read_to_string(&path).expect("a fixture"),
            });
        }
    }
    assert!(!files.is_empty(), "{which}");
    files
}

/// What `validate` loads and the editor indexes, of one set of files.
struct Pair {
    /// `(UUID, owner)` of each signal of `opentide-workspace`'s library, in its order.
    validate: Vec<(String, String)>,
    /// The same of the editor's.
    editor: Vec<(String, String)>,
    /// Each UUID asked of both, with what each answers: the owner, or none.
    lookups: Vec<(String, Option<String>, Option<String>)>,
    /// Each UUID asked of both as the object a reference names, with what each answers: the
    /// object's identifier and file, or none.
    objects: Vec<Lookup>,
}

/// What `Index::object`, `find` and `SignalLibrary::object` answer to a reference, asked of
/// both: `(family, identifier, file name)` of the object, or none.
type Found = Option<(String, String, String)>;

/// One reference asked of both, and how: `what` names the question.
struct Lookup {
    what: String,
    uuid: String,
    theirs: Found,
    ours: Found,
}

/// `uuid` with every other ASCII letter in capitals: a case neither the file nor its
/// upper-case form writes.
fn mixed(uuid: &str) -> String {
    uuid.chars()
        .enumerate()
        .map(|(at, c)| {
            if at % 2 == 1 {
                c.to_ascii_uppercase()
            } else {
                c
            }
        })
        .collect()
}

/// The file name of a path, as `/`-separated text.
fn file_name(path: &Path) -> String {
    path.file_name()
        .expect("a file name")
        .to_string_lossy()
        .into_owned()
}

fn compare(files: &[File]) -> Pair {
    let fs = Arc::new(MemoryFs::new());
    fs.create_dir("/ws/.opentide/configurations");
    for file in files {
        fs.write(
            format!("/ws/objects/{}/{}", file.folder, file.name),
            file.text.clone(),
        );
    }
    let workspace = Workspace::open(
        Arc::clone(&fs) as Arc<dyn FileSystem>,
        opentide_workspace::Options {
            roots: RootOptions {
                repo: Some(PathBuf::from("/ws")),
                cwd: PathBuf::from("/ws"),
                ..RootOptions::default()
            },
        },
    )
    .expect("the workspace opens");
    let index = workspace.index();
    let validate: Vec<(String, String)> = index
        .signals
        .values()
        .map(|signal| (signal.uuid.clone(), signal.owner.clone()))
        .collect();

    // The editor indexes each file as the language server does, and files the
    // object folders of the configuration as its scope.
    let scope = SignalScope::new(
        workspace
            .configuration()
            .object_folders
            .iter()
            .filter_map(|folder| Some((folder.family.clone(), folder.path.clone()?))),
    );
    assert!(!scope.is_empty());
    let objects: Vec<IndexedObject> = files
        .iter()
        .filter_map(|file| {
            let folder = workspace
                .configuration()
                .folder(family_of(file.folder))
                .expect("the family's folder")
                .to_path_buf();
            index_object(&folder.join(&file.name).display().to_string(), &file.text)
        })
        .collect();
    let library = SignalLibrary::scoped(&objects, Some(&scope));
    let editor: Vec<(String, String)> = library
        .signals()
        .iter()
        .map(|def| (def.uuid.to_string(), def.owner.uuid.clone()))
        .collect();

    // Whatever the case and the padding it is asked in, and what neither has.
    let mut asked: Vec<String> = validate.iter().map(|(uuid, _)| uuid.clone()).collect();
    asked.extend(objects.iter().map(|object| object.uuid.clone()));
    // Every UUID `validate` keys an object by, and the editor's identifiers and claims.
    asked.extend(
        index
            .objects
            .values()
            .flat_map(|family| family.values().map(|object| object.uuid.clone())),
    );
    asked.extend(
        objects
            .iter()
            .filter_map(|object| object.identifier.clone()),
    );
    let upper: Vec<String> = asked.iter().map(|uuid| uuid.to_uppercase()).collect();
    let padded: Vec<String> = asked.iter().map(|uuid| format!(" {uuid} ")).collect();
    let mixed: Vec<String> = asked.iter().map(|uuid| mixed(uuid)).collect();
    asked.extend(mixed);
    asked.extend(upper);
    asked.extend(padded);
    // A letter beyond ASCII folds with nothing, in either case.
    let accents: Vec<String> = asked
        .iter()
        .filter(|uuid| !uuid.is_ascii())
        .flat_map(|uuid| [uuid.to_uppercase(), uuid.to_lowercase()])
        .collect();
    asked.extend(accents);
    asked.extend(["5".to_owned(), "nothing".to_owned(), String::new()]);
    asked.sort();
    asked.dedup();
    let lookups = asked
        .iter()
        .map(|uuid| {
            let theirs = index.signal(uuid).map(|signal| signal.owner.clone());
            let ours = library.signal(uuid).map(|def| def.owner.uuid.clone());
            (uuid.clone(), theirs, ours)
        })
        .collect();

    let found = object_lookups(index, &library, &asked);
    Pair {
        validate,
        editor,
        lookups,
        objects: found,
    }
}

/// A reference to each of `asked` as an object: the library's signal first (`detection_model`),
/// else the object of a family (`objective.threats`), or of the first family that has one.
fn object_lookups(
    index: &opentide_workspace::Index,
    library: &SignalLibrary<'_>,
    asked: &[String],
) -> Vec<Lookup> {
    let theirs = |object: Option<&opentide_workspace::Object>| -> Found {
        object.map(|object| {
            (
                object.family.clone(),
                object.uuid.clone(),
                file_name(&object.path),
            )
        })
    };
    let ours = |object: Option<&IndexedObject>, family: &str| -> Found {
        object.map(|object| {
            (
                family.to_owned(),
                object.identifier.clone().expect("an object found has one"),
                file_name(Path::new(&object.path)),
            )
        })
    };
    let mut found = Vec::new();
    for uuid in asked {
        let signal_first = index.signal(uuid).is_some();
        let their = if signal_first { None } else { index.find(uuid) };
        let our = library.object(uuid);
        // The family the object is filed under is the folder's, which `find` names.
        let family = their.map_or("", |object| object.family.as_str());
        found.push(Lookup {
            what: "any family".to_owned(),
            uuid: uuid.clone(),
            theirs: theirs(their),
            ours: ours(our, family),
        });
        for family in ["threat", "objective", "rule"] {
            found.push(Lookup {
                what: format!("the {family}s"),
                uuid: uuid.clone(),
                theirs: theirs(index.object(family, uuid)),
                ours: ours(library.object_in(family, uuid), family),
            });
        }
    }
    found
}

fn family_of(folder: &str) -> &'static str {
    match folder {
        "threats" => "threat",
        "objectives" => "objective",
        "rules" => "rule",
        other => panic!("a folder outside the families: {other}"),
    }
}

fn assert_parity(pair: &Pair, what: &str) {
    assert_eq!(pair.editor, pair.validate, "{what}: the library");
    for (uuid, theirs, ours) in &pair.lookups {
        assert_eq!(ours, theirs, "{what}: the owner of {uuid:?}");
    }
    assert!(!pair.objects.is_empty(), "{what}: no object was asked");
    for lookup in &pair.objects {
        assert_eq!(
            lookup.ours, lookup.theirs,
            "{what}: the object {:?} names in {}",
            lookup.uuid, lookup.what
        );
    }
}

#[test]
fn the_specifications_workspaces_give_each_signal_to_the_same_owner() {
    for which in ["valid", "invalid"] {
        let pair = compare(&fixture(which));
        assert!(
            pair.validate.len() > 3,
            "{which}: no signal was compared: {:?}",
            pair.validate
        );
        assert_parity(&pair, which);
    }
}

const THREAT: &str = "00000000-0000-4000-8001-000000000001";
const A: &str = "00000000-0000-4000-8004-00000000000a";
const B: &str = "00000000-0000-4000-8004-00000000000b";
const C: &str = "00000000-0000-4000-8004-00000000000c";
const D: &str = "00000000-0000-4000-8004-00000000000d";
const TWIN: &str = "00000000-0000-4000-8001-0000000000ab";
const TOP_T: &str = "00000000-0000-4000-8001-0000000000c1";
const META_T: &str = "00000000-0000-4000-8001-0000000000c2";

fn file(folder: &'static str, name: &str, text: String) -> File {
    File {
        folder,
        name: name.to_owned(),
        text,
    }
}

/// An objective whose head is `uuids` (the lines that write its identifiers) and whose
/// signals are `signals`, one `(name, uuid)` each, `uuid` as the YAML text it is written in.
fn objective(name: &str, uuids: &str, signals: &[(&str, &str)]) -> String {
    let mut text = format!("name: {name}\n{uuids}");
    text.push_str("objective:\n  signals:\n");
    for (name, uuid) in signals {
        text.push_str(&format!("    - name: {name}\n      uuid: {uuid}\n"));
    }
    text
}

/// A `metadata` block that writes `uuid` (when it is some), as `objective::1.1`.
fn metadata(uuid: Option<&str>) -> String {
    let uuid = uuid.map_or_else(String::new, |uuid| format!("  uuid: {uuid}\n"));
    format!("metadata:\n{uuid}  schema: objective::1.1\n")
}

/// Files `validate` indexes and reports: each case the editor once got wrong, and what
/// stays right around it.
fn malformed() -> Vec<File> {
    let mut files = malformed_signals();
    files.extend(malformed_objects());
    files
}

/// Objects `validate` indexes in more than one way: UUIDs in two cases, a letter beyond ASCII,
/// and a file that writes both a top-level `uuid` and a `metadata.uuid`.
fn malformed_objects() -> Vec<File> {
    vec![
        // Two threats whose UUIDs differ in case alone: a reference finds the one written as
        // it is, else the first in index order.
        file(
            "threats",
            "t-a-upper.yaml",
            format!(
                "name: Upper\nmetadata:\n  uuid: {}\n  schema: threat::1.0\n",
                TWIN.to_uppercase()
            ),
        ),
        file(
            "threats",
            "t-b-lower.yaml",
            format!("name: Lower\nmetadata:\n  uuid: {TWIN}\n  schema: threat::1.0\n"),
        ),
        // A UUID with a letter beyond ASCII: `\u{c9}` and `\u{e9}` are two letters, and `ABC-1` is
        // `abc-1`.
        file(
            "objectives",
            "g-accents.yaml",
            objective(
                "Accents",
                &metadata(Some("00000000-0000-4000-8002-0000000000a6")),
                &[
                    ("big", "x-\u{c9}"),
                    ("small", "x-\u{e9}"),
                    ("caps", "ABC-1"),
                    ("lower", "abc-1"),
                ],
            ),
        ),
        file(
            "threats",
            "t-c-accent.yaml",
            "name: Accent\nmetadata:\n  uuid: y-\u{c9}\n  schema: threat::1.0\n".to_owned(),
        ),
        // A threat that writes both: a reference finds its top-level `uuid`, never its
        // `metadata.uuid`.
        file(
            "threats",
            "t-d-both.yaml",
            format!(
                "name: Both\nuuid: {TOP_T}\nmetadata:\n  uuid: {META_T}\n  schema: threat::1.0\n"
            ),
        ),
    ]
}

/// The signals' owners in the malformed cases.
fn malformed_signals() -> Vec<File> {
    let own = "00000000-0000-4000-8002-0000000000a1";
    let top = |uuid: &str| format!("uuid: {uuid}\n{}", metadata(None));
    let both = format!("uuid: {own}\n{}", metadata(Some(B)));
    vec![
        file(
            "threats",
            "t.yaml",
            format!("name: T\nmetadata:\n  uuid: {THREAT}\n  schema: threat::1.0\n"),
        ),
        // Only a top-level `uuid`: owns A, B and the number 5.
        file(
            "objectives",
            "a-top.yaml",
            objective("Top", &top(own), &[("a", A), ("b", B), ("five", "5")]),
        ),
        // A later twin of each, in another case, and a string `5`.
        file(
            "objectives",
            "b-meta.yaml",
            objective(
                "Meta",
                &metadata(Some("00000000-0000-4000-8002-0000000000a2")),
                &[
                    ("a", &A.to_uppercase()),
                    ("b", B),
                    ("five", "'5'"),
                    ("c", C),
                ],
            ),
        ),
        // Both written, differing: the signals belong to `metadata.uuid`.
        file(
            "objectives",
            "c-both.yaml",
            objective("Both", &both, &[("d", D), ("c", &C.to_uppercase())]),
        ),
        // Its own top-level UUID is no claim: a definition may have it, and so
        // may a threat that comes before it.
        file(
            "objectives",
            "d-self.yaml",
            objective(
                "Self",
                &top("00000000-0000-4000-8002-0000000000a3"),
                &[
                    ("own", "00000000-0000-4000-8002-0000000000a3"),
                    ("the threat's", THREAT),
                ],
            ),
        ),
        // A number for the object's own UUID claims it, as a string does.
        file(
            "objectives",
            "e-number.yaml",
            objective(
                "Number",
                &metadata(Some("7")),
                &[("seven", "7"), ("float", "1.5")],
            ),
        ),
        // A rule with only a top-level UUID claims nothing, and a definition may have it.
        file(
            "rules",
            "r.yaml",
            "name: R\nuuid: 00000000-0000-4000-8003-0000000000a4\nmetadata:\n  schema: rule::1.0\n"
                .to_owned(),
        ),
        file(
            "objectives",
            "f-rule-uuid.yaml",
            objective(
                "Rule's",
                &metadata(Some("00000000-0000-4000-8002-0000000000a5")),
                &[("r", "00000000-0000-4000-8003-0000000000a4")],
            ),
        ),
    ]
}

#[test]
fn a_padded_reference_names_nothing_on_both_sides() {
    // RFC 0011 (#4071): a reference matches by its exact text, ASCII case folded, and is never
    // trimmed, in `validate` and in the editor alike. A UUID that names a signal or an object,
    // asked with blanks around it, names neither.
    let pair = compare(&malformed());
    let named = [A, B, C, D, THREAT, TWIN, TOP_T];
    for uuid in named {
        let padded = format!(" {uuid} ");
        let owner = pair
            .lookups
            .iter()
            .find(|(asked, _, _)| asked == &padded)
            .unwrap_or_else(|| panic!("{padded:?} was asked"));
        assert_eq!((&owner.1, &owner.2), (&None, &None), "{padded:?}");
    }
    // The unpadded ones are in play: each of them names something on both sides.
    for uuid in [A, B, C, D] {
        let owner = pair
            .lookups
            .iter()
            .find(|(asked, _, _)| asked == uuid)
            .expect("asked");
        assert!(owner.1.is_some() && owner.2.is_some(), "{uuid}: {owner:?}");
    }
    for lookup in pair
        .objects
        .iter()
        .filter(|lookup| lookup.uuid != lookup.uuid.trim())
    {
        assert_eq!(
            (&lookup.theirs, &lookup.ours),
            (&None, &None),
            "{:?} in {}",
            lookup.uuid,
            lookup.what
        );
    }
    for uuid in [THREAT, TWIN, TOP_T] {
        assert!(
            pair.objects.iter().any(|lookup| lookup.uuid == uuid
                && lookup.theirs.is_some()
                && lookup.ours.is_some()),
            "{uuid}"
        );
    }
    assert_parity(&pair, "padded");
}

#[test]
fn malformed_objects_that_validate_indexes_give_each_signal_to_the_same_owner() {
    let pair = compare(&malformed());
    // The cases are in play: a top-level-only objective owns A and the number, `5` is not the
    // string's, and the objective's own UUID is a signal.
    let owner_of = |uuid: &str| {
        pair.validate
            .iter()
            .find(|(signal, _)| signal == uuid)
            .map(|(_, owner)| owner.as_str())
    };
    assert_eq!(owner_of(A), Some("00000000-0000-4000-8002-0000000000a1"));
    assert_eq!(owner_of("5"), Some("00000000-0000-4000-8002-0000000000a1"));
    assert_eq!(owner_of(D), Some(B));
    assert_eq!(owner_of("1.5"), Some("7"));
    assert_eq!(owner_of("7"), None, "the object's number claims it first");
    assert_eq!(owner_of(THREAT), None, "the threat claims it first");
    assert_parity(&pair, "malformed");
}

#[test]
fn a_reference_names_the_object_validate_indexes_in_every_case() {
    let pair = compare(&malformed());
    let found = |what: &str, uuid: &str| {
        pair.objects
            .iter()
            .find(|lookup| lookup.what == what && lookup.uuid == uuid)
            .unwrap_or_else(|| panic!("{uuid:?} was not asked in {what}"))
            .theirs
            .as_ref()
            .map(|(_, _, file)| file.as_str())
    };
    // The one written exactly as it is, else the first in index order.
    assert_eq!(found("the threats", TWIN), Some("t-b-lower.yaml"));
    assert_eq!(
        found("the threats", &TWIN.to_uppercase()),
        Some("t-a-upper.yaml")
    );
    // Any other case names the first in index order.
    assert_eq!(found("the threats", &mixed(TWIN)), Some("t-a-upper.yaml"));
    // A letter beyond ASCII is its own, and a signal is no object.
    assert_eq!(found("the threats", "y-\u{c9}"), Some("t-c-accent.yaml"));
    assert_eq!(found("the threats", "Y-\u{c9}"), Some("t-c-accent.yaml"));
    assert_eq!(found("the threats", "y-\u{e9}"), None);
    assert_eq!(found("any family", A), None);
    // A threat that writes both is found by its top-level `uuid` alone.
    assert_eq!(found("the threats", TOP_T), Some("t-d-both.yaml"));
    assert_eq!(
        found("the threats", &TOP_T.to_uppercase()),
        Some("t-d-both.yaml")
    );
    assert_eq!(found("the threats", META_T), None);
    assert_eq!(found("any family", META_T), None);
    // The signals: `X-\u{c9}` is `x-\u{c9}`'s, never `x-\u{e9}`'s, and the later `abc-1` is no signal.
    let signals: Vec<&str> = pair
        .validate
        .iter()
        .map(|(uuid, _)| uuid.as_str())
        .collect();
    assert!(
        signals.contains(&"x-\u{c9}") && signals.contains(&"x-\u{e9}"),
        "{signals:?}"
    );
    assert!(
        signals.contains(&"ABC-1") && !signals.contains(&"abc-1"),
        "{signals:?}"
    );
    assert_parity(&pair, "malformed");
}
