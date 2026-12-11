//! Sharing and the CVE lookup (#2780): MISP's answers, the sharing ledger, the
//! documents `opentide share` reads, and the vulnerability service's records.
//! Every one reads bytes a server or a person's file gave.
//!
//! Oracles: loading what was written gives it back (ledger, YAML document);
//! a failure names no part of the answer or the key (`no_secret`); a record
//! is normalised as its docs promise.

use arbitrary::Unstructured;
use opentide_connectors::misp;
use opentide_connectors::share::document;
use opentide_connectors::share::ledger::{self, Ledger};
use opentide_connectors::vulnerability;
use opentide_core::json::{Json, Object};

use super::values::{json, list, object, string};
use crate::input::{rest, valid_prefix};
use crate::{Target, oracles};

/// The `share` target.
pub const TARGET: Target = Target {
    name: "share",
    format: 1,
    run: share,
};

/// The keys of MISP answers, ledger lines, Tide documents and the
/// vulnerability service's records.
const KEYS: &[&str] = &[
    "Event",
    "Attribute",
    "Object",
    "Tag",
    "Galaxy",
    "GalaxyCluster",
    "Organisation",
    "Orgc",
    "User",
    "uuid",
    "id",
    "info",
    "name",
    "value",
    "type",
    "category",
    "to_ids",
    "distribution",
    "threat_level_id",
    "analysis",
    "published",
    "errors",
    "response",
    "message",
    "url",
    "object_uuid",
    "integration",
    "target",
    "state",
    "event_id",
    "hash",
    "last_pushed",
    "metadata",
    "schema",
    "threat",
    "objective",
    "rule",
    "tlp",
    "description",
    "cveMetadata",
    "cveId",
    "datePublished",
    "containers",
    "cna",
    "adp",
    "title",
    "descriptions",
    "lang",
    "metrics",
    "cvssV3_1",
    "cvssV4_0",
    "baseScore",
    "baseSeverity",
    "problemTypes",
    "cweId",
    "affected",
    "vendor",
    "product",
    "references",
    "x_cisa",
    "vulnerability-lookup:meta",
    "vulnerability-lookup:linked",
    "summary",
    "details",
    "aliases",
    "severity",
    "package",
    "data",
    "epss",
    "percentile",
    "date",
    "score",
    "database_specific",
    "related",
    "modified",
];

/// The keys that are a ledger record's identity.
const IDENTITY: [&str; 3] = ["object_uuid", "integration", "target"];

fn share(u: &mut Unstructured<'_>) -> arbitrary::Result<()> {
    match u.int_in_range(0..=5)? {
        0 => misp_answer(u),
        1 => ledger_file(u),
        2 => ledger_records(u),
        3 => tide_document(u),
        4 => vulnerability_record(u),
        _ => epss(u),
    }
}

fn payload(u: &mut Unstructured<'_>) -> arbitrary::Result<Json> {
    // The answer of a server is an object (two in three), or any value.
    if u.ratio(2, 3)? {
        Ok(Json::Object(object(u, 4, KEYS)?))
    } else {
        json(u, 3, KEYS)
    }
}

/// MISP's answer: a status and a body. A failure is a fixed reason that holds
/// no part of the body.
fn misp_answer(u: &mut Unstructured<'_>) -> arbitrary::Result<()> {
    let status = *u.choose(&[
        200_u16, 201, 204, 301, 400, 401, 403, 404, 405, 413, 500, 503,
    ])?;
    let status = if u.ratio(1, 8)? {
        u.arbitrary()?
    } else {
        status
    };
    let secret = "MISP-KEY-0123456789abcdef";
    let mut body = if u.arbitrary::<bool>()? {
        payload(u)?.to_compact().into_bytes()
    } else {
        rest(u).to_vec()
    };
    if u.arbitrary::<bool>()? {
        // The body of an error often echoes the request: the key is in it.
        body.extend_from_slice(format!(" {secret} ").as_bytes());
    }
    match misp::decode(status, &body) {
        Ok(answer) => {
            let _ = misp::remote_event(&answer);
        }
        Err(error) => {
            oracles::no_secret(&[secret], &format!("{error} {error:?}"));
            assert!(
                !error.reason.is_empty(),
                "misp::decode: an error with no reason for status {status}"
            );
        }
    }
    Ok(())
}

/// Where a run's ledger goes: a folder of its own in memory (`/dev/shm`) on
/// Linux, else in the temporary folder. Saving a ledger flushes it to disk
/// (`write_atomically` syncs the file), and a third of the runs save once or
/// twice: the nightly's four engine processes of this target sync several
/// hundred times a second, and on a runner's disk one of those flushes waited
/// past the engine's 2 s timeout on a 2-byte input (#3352). A flush in memory
/// returns at once; the round trips the target checks are the same.
fn scratch() -> std::io::Result<tempfile::TempDir> {
    let dir = match in_memory() {
        Some(dir) => dir,
        None => tempfile::tempdir()?,
    };
    #[cfg(test)]
    tests::SCRATCH.with(|used| used.borrow_mut().push(dir.path().to_path_buf()));
    Ok(dir)
}

/// A folder in the memory-backed folder Linux mounts for every process, when
/// it can be made there.
#[cfg(target_os = "linux")]
fn in_memory() -> Option<tempfile::TempDir> {
    tempfile::tempdir_in(MEMORY).ok()
}

/// No memory-backed folder is known here.
#[cfg(not(target_os = "linux"))]
fn in_memory() -> Option<tempfile::TempDir> {
    None
}

/// The memory-backed folder Linux mounts for every process.
#[cfg(target_os = "linux")]
const MEMORY: &str = "/dev/shm";

/// A `sharing.jsonl` of any bytes loads, saves and loads as the same ledger,
/// and saving it again writes the same bytes.
fn ledger_file(u: &mut Unstructured<'_>) -> arbitrary::Result<()> {
    let bytes = rest(u);
    let Ok(dir) = scratch() else {
        return Ok(());
    };
    let path = ledger::path(dir.path());
    let parent = path.parent().unwrap_or(dir.path());
    if std::fs::create_dir_all(parent).is_err() || std::fs::write(&path, bytes).is_err() {
        return Ok(());
    }
    let mut once = Ledger::load(&path);
    let records: Vec<Object> = once.records().into_iter().cloned().collect();
    // A ledger that was just loaded from a writable folder saves.
    once.save()
        .unwrap_or_else(|error| panic!("a loaded ledger does not save: {error}"));
    let written = read_back(&path);
    let mut twice = Ledger::load(&path);
    let again: Vec<Object> = twice.records().into_iter().cloned().collect();
    assert_eq!(
        records, again,
        "the ledger changed by being saved and loaded"
    );
    for record in &records {
        let text = |key: &str| record.get(key).and_then(Json::as_str).unwrap_or_default();
        assert_eq!(
            twice
                .get(text("object_uuid"), text("integration"), text("target"))
                .as_ref(),
            Some(record),
            "a record is not found by its own key"
        );
    }
    twice
        .save()
        .unwrap_or_else(|error| panic!("a reloaded ledger does not save: {error}"));
    assert_eq!(
        read_back(&path),
        written,
        "saving a loaded ledger wrote other bytes"
    );
    Ok(())
}

/// The bytes of the file the ledger just wrote; it is there.
fn read_back(path: &std::path::Path) -> Vec<u8> {
    std::fs::read(path).unwrap_or_else(|error| panic!("the saved ledger cannot be read: {error}"))
}

/// Records put, saved and loaded: the last record of a key is what comes back.
fn ledger_records(u: &mut Unstructured<'_>) -> arbitrary::Result<()> {
    let Ok(dir) = scratch() else {
        return Ok(());
    };
    let path = ledger::path(dir.path());
    let mut ledger = Ledger::load(&path);
    let records = list(u, 6, |u| {
        let mut record = object(u, 2, KEYS)?;
        for key in IDENTITY {
            if u.ratio(7, 8)? {
                // A short alphabet, so keys meet again.
                let pick = *u.choose(&["a", "b", "misp", "t", "é"])?;
                record.insert(key.to_owned(), Json::Str(pick.to_owned()));
            }
        }
        Ok(record)
    })?;
    let mut last: Vec<(Vec<String>, Object)> = Vec::new();
    for record in records {
        let identity: Option<Vec<String>> = IDENTITY
            .iter()
            .map(|key| match record.get(*key) {
                Some(Json::Str(text)) if !text.is_empty() => Some(text.clone()),
                _ => None,
            })
            .collect();
        ledger.put(record.clone());
        if let Some(identity) = identity {
            last.retain(|(seen, _)| *seen != identity);
            last.push((identity, record));
        }
    }
    ledger
        .save()
        .unwrap_or_else(|error| panic!("a ledger of put records does not save: {error}"));
    let loaded = Ledger::load(&path);
    for (identity, record) in &last {
        assert_eq!(
            loaded
                .get(&identity[0], &identity[1], &identity[2])
                .as_ref(),
            Some(record),
            "a record put and saved did not load back"
        );
    }
    assert_eq!(
        loaded.records().len(),
        last.len(),
        "records appeared or vanished"
    );
    Ok(())
}

/// A Tide document of any bytes loads without a panic; its body written as
/// YAML loads as the same body.
fn tide_document(u: &mut Unstructured<'_>) -> arbitrary::Result<()> {
    let bytes = rest(u);
    let loaded = document::load(bytes, None);
    let _ = (
        loaded.uuid(),
        loaded.family(),
        loaded.name(),
        loaded.content_hash(),
    );
    if loaded.parse_error.is_some() {
        return Ok(());
    }
    let Ok(text) = opentide_connectors::extract::rule_yaml(&loaded.body) else {
        return Ok(());
    };
    let back = document::load(text.as_bytes(), None);
    assert_eq!(
        back.parse_error, None,
        "a document written as YAML does not load: {text:?}"
    );
    assert_eq!(
        back.body, loaded.body,
        "a document did not come back as it was: {text:?}"
    );
    Ok(())
}

/// A record of the vulnerability service: found or not, and then normalised.
fn vulnerability_record(u: &mut Unstructured<'_>) -> arbitrary::Result<()> {
    let value = if u.ratio(3, 4)? {
        payload(u)?
    } else {
        Json::parse(valid_prefix(rest(u))).unwrap_or(Json::Null)
    };
    let identifier = string(u)?;
    let page = string(u)?;
    let Some(record) = vulnerability::parse_payload(&value, &identifier, &page) else {
        return Ok(());
    };
    if let Some(published) = &record.published {
        assert!(
            published.chars().count() <= 10,
            "published is a date, not {published:?}"
        );
    }
    if let Some(cve) = record.cve_id() {
        assert!(cve == cve.to_uppercase(), "a CVE id in lower case: {cve:?}");
    }
    Ok(())
}

fn epss(u: &mut Unstructured<'_>) -> arbitrary::Result<()> {
    let value = payload(u)?;
    if let Some(score) = vulnerability::parse_epss(&value) {
        assert!(
            score.probability.is_finite() && score.percentile.is_finite(),
            "a score that is not a number: {score:?}"
        );
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// What is left of *bytes* after *run* drew from it.
    fn left(bytes: &[u8], run: fn(&mut Unstructured<'_>) -> arbitrary::Result<()>) -> usize {
        let mut u = Unstructured::new(bytes);
        run(&mut u).expect("run");
        u.len()
    }

    const DRAWN: [fn(&mut Unstructured<'_>) -> arbitrary::Result<()>; 6] = [
        misp_answer,
        ledger_file,
        ledger_records,
        tide_document,
        vulnerability_record,
        epss,
    ];

    /// 48 bytes of a fixed pattern: enough for each run to draw from.
    fn input() -> Vec<u8> {
        (0..48u8)
            .map(|n| n.wrapping_mul(37).wrapping_add(11))
            .collect()
    }

    #[test]
    fn each_run_draws_from_the_input() {
        let input = input();
        for (kind, run) in DRAWN.iter().enumerate() {
            assert!(left(&input, *run) < input.len(), "run {kind} drew nothing");
        }
    }

    #[test]
    fn the_first_byte_picks_the_run() {
        let input = input();
        let epss_left = left(&input, epss);
        for (kind, run) in DRAWN.iter().enumerate() {
            let mut bytes = vec![u8::try_from(kind).expect("u8")];
            bytes.extend_from_slice(&input);
            let mut u = Unstructured::new(&bytes);
            share(&mut u).expect("share");
            assert_eq!(u.len(), left(&input, *run), "byte {kind}");
            if kind < 5 {
                assert_ne!(left(&input, *run), epss_left, "run {kind} is not epss");
            }
        }
    }

    #[test]
    fn the_answer_of_a_server_is_an_object_two_times_in_three() {
        let object = payload(&mut Unstructured::new(&[0, 0, 0, 0])).expect("payload");
        assert!(matches!(object, Json::Object(_)), "{object:?}");
        // Not an object: a string (kind 4).
        let other = payload(&mut Unstructured::new(&[2, 4, 0, 0, 0, 0])).expect("payload");
        assert!(matches!(other, Json::Str(_)), "{other:?}");
    }

    thread_local! {
        /// The folders `scratch` made on this thread, in order.
        pub(super) static SCRATCH: std::cell::RefCell<Vec<std::path::PathBuf>> =
            const { std::cell::RefCell::new(Vec::new()) };
    }

    #[test]
    fn both_ledger_arms_save_in_memory_where_linux_has_it() {
        // #3352: on a runner's disk a ledger's flush waited past the 2 s timeout.
        // `29` draws `ledger_records` (50 % 6 is 2) and saves one record;
        // `1` and a line draw `ledger_file` (49 % 6 is 1), which saves twice.
        SCRATCH.with(|used| used.borrow_mut().clear());
        share(&mut Unstructured::new(b"29")).expect("ledger_records");
        share(&mut Unstructured::new(b"1{\"a\":1}\n")).expect("ledger_file");
        let used = SCRATCH.with(|used| used.borrow().clone());
        assert_eq!(used.len(), 2, "{used:?}");
        #[cfg(target_os = "linux")]
        if tempfile::tempdir_in(MEMORY).is_ok() {
            for dir in &used {
                assert!(dir.starts_with(MEMORY), "{}", dir.display());
            }
        }
    }

    #[test]
    fn the_saved_ledger_is_read_back_as_written() {
        let dir = tempfile::tempdir().expect("dir");
        let path = dir.path().join("sharing.jsonl");
        std::fs::write(&path, b"{\"a\":1}\n").expect("write");
        assert_eq!(read_back(&path), b"{\"a\":1}\n");
    }

    #[test]
    fn a_record_whose_identity_is_empty_is_not_expected_back() {
        let at = KEYS
            .iter()
            .position(|key| *key == "object_uuid")
            .expect("key");
        // One record: a member `object_uuid` holding the empty string (the
        // first of the strings); the other two identity keys are set, that
        // one is left; no second record.
        let bytes = [
            1,
            1,
            0,
            u8::try_from(at).expect("u8"),
            4,
            0,
            0,
            0,
            7,
            0,
            0,
            0,
            0,
            0,
        ];
        ledger_records(&mut Unstructured::new(&bytes)).expect("run");
    }

    /// A record with the three identity keys set, each to `"a"` (the first of
    /// the five picks), and no other member.
    const RECORD: [u8; 7] = [0, 0, 0, 0, 0, 0, 0];

    #[test]
    fn a_record_with_an_identity_is_expected_back_once() {
        let mut bytes = vec![1];
        bytes.extend_from_slice(&RECORD);
        bytes.push(0);
        ledger_records(&mut Unstructured::new(&bytes)).expect("run");
    }

    #[test]
    fn a_record_put_again_replaces_the_one_before() {
        let mut bytes = vec![1];
        bytes.extend_from_slice(&RECORD);
        bytes.push(1);
        bytes.extend_from_slice(&RECORD);
        bytes.push(0);
        ledger_records(&mut Unstructured::new(&bytes)).expect("run");
    }
}
