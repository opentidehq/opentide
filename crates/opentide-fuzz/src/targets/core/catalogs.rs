//! `catalogs`: how a workspace's catalogs are read and installed.
//!
//! One facet a run, picked by the first byte:
//!
//! | Byte % 6 | Facet |
//! |---|---|
//! | 0 | `glob_matches` against a reference, on patterns made to be slow |
//! | 1 | `DeclaredDatasets::from_visibility` on text, and on a model written as TOML |
//! | 2 | `declare_dataset`: its edit applied to a file is a file that declares the name |
//! | 3 | `elastic_tenants` on text, and on a model written as TOML |
//! | 4 | `install_tide_fields` on a drawn `fields.json` |
//! | 5 | `install_catalog`, then one language analysis under the catalog |

use std::sync::{Mutex, MutexGuard};

use arbitrary::{Result, Unstructured};
use opentide_analysis::{
    AnalyzeRequest, Catalog, LanguageId, MemoryWorkspace, analyze, catalog_is_workspace,
    check_visibility, declare_dataset, enter_catalog, install_catalog,
};
use opentide_core::datasets::{DatasetKind, Declaration, DeclaredDatasets, glob_matches};
use opentide_core::json::Json;
use opentide_core::{Range, position_to_offset};

use crate::targets::lang::exercise;
use opentide_analysis::tide::elastic_tenants;

use crate::input::text;
use crate::oracles;

pub fn catalogs(u: &mut Unstructured<'_>) -> Result<()> {
    match u.arbitrary::<u8>()? % 6 {
        0 => globs(u),
        1 => visibility(u),
        2 => declaring(u),
        3 => tenants(u),
        4 => fields(u),
        _ => installed(u),
    }
}

// --- glob_matches -----------------------------------------------------------

/// The match of a glob by characters: `*` is any run, every other character
/// itself. A row at a time, so it is `pattern × text` steps.
fn reference_glob(pattern: &str, text: &str) -> bool {
    let pattern: Vec<char> = pattern.chars().collect();
    let text: Vec<char> = text.chars().collect();
    // `row[j]`: the pattern so far matches the first `j` characters.
    let mut row = vec![false; text.len() + 1];
    row[0] = true;
    for &p in &pattern {
        let mut next = vec![false; text.len() + 1];
        if p == '*' {
            let mut any = false;
            for j in 0..=text.len() {
                any |= row[j];
                next[j] = any;
            }
        } else {
            for j in 1..=text.len() {
                next[j] = row[j - 1] && text[j - 1] == p;
            }
        }
        row = next;
    }
    row[text.len()]
}

/// A glob from the bytes: a few letters, a multi-byte character, stars, and a
/// run that makes a matcher that backtracks slow (`a*a*a*...b` on `aaaa...`).
fn glob_piece(u: &mut Unstructured<'_>, with_star: bool) -> Result<String> {
    let mut out = String::new();
    for _ in 0..u.int_in_range(0..=12)? {
        let kind = u.int_in_range(0..=if with_star { 5 } else { 3 })?;
        out.push_str(match kind {
            0 => "a",
            1 => "b",
            2 => "é",
            3 => "😀",
            _ => "*",
        });
    }
    Ok(out)
}

fn globs(u: &mut Unstructured<'_>) -> Result<()> {
    let (pattern, subject) = match u.int_in_range(0..=2)? {
        0 => {
            let stars = u.arbitrary()?;
            (glob_piece(u, true)?, glob_piece(u, stars)?)
        }
        1 => {
            // Slow for a backtracking matcher, linear for this one.
            let stars: usize = u.int_in_range(1..=48)?;
            let length: usize = u.int_in_range(0..=2400)?;
            let tail = ["b", "", "*b", "a*c"][usize::from(u.int_in_range(0..=3u8)?)];
            (format!("{}{tail}", "a*".repeat(stars)), "a".repeat(length))
        }
        _ => {
            let pattern = u.arbitrary::<String>()?;
            let subject = u.arbitrary::<String>()?;
            (pattern, subject)
        }
    };
    let found = glob_matches(&pattern, &subject);
    assert_eq!(
        found,
        reference_glob(&pattern, &subject),
        "{pattern:?} on {subject:?}"
    );
    // A pattern matches itself (a `*` of the text is a run of one), and `*`
    // matches anything.
    assert!(glob_matches(&pattern, &pattern), "{pattern:?}");
    assert!(glob_matches("*", &subject));
    assert!(glob_matches(&format!("*{subject}*"), &subject) || subject.contains('*'));
    Ok(())
}

// --- visibility.toml -------------------------------------------------------

/// The systems a log source names.
const SYSTEMS: &[&str] = &[
    "sentinel",
    "microsoft_defender",
    "splunk",
    "elastic",
    "graylog",
    "datadog",
    "nonsense",
];

/// A string for a TOML value: odd characters, blanks that trimming removes,
/// the empty string.
fn string(u: &mut Unstructured<'_>) -> Result<String> {
    Ok(match u.int_in_range(0..=7)? {
        0 => String::new(),
        1 => "  ".to_owned(),
        2 => format!(" {} ", u.arbitrary::<String>()?),
        3 => "logs-*".to_owned(),
        4 => "Sec*_CL".to_owned(),
        5 => "tab\tnew\nline\"quote'\\".to_owned(),
        _ => u.arbitrary()?,
    })
}

/// One log source as written.
#[derive(Debug, Clone)]
struct Source {
    system: String,
    name: Option<String>,
    description: Option<String>,
    /// `(column, type, description)`.
    columns: Vec<(String, Option<String>, Option<String>)>,
}

fn source(u: &mut Unstructured<'_>) -> Result<Source> {
    let system = if u.int_in_range(0..=5)? == 0 {
        string(u)?
    } else {
        SYSTEMS[usize::from(u.arbitrary::<u8>()?) % SYSTEMS.len()].to_owned()
    };
    let mut columns: Vec<(String, Option<String>, Option<String>)> = Vec::new();
    for _ in 0..u.int_in_range(0..=3)? {
        let key = string(u)?;
        if columns.iter().any(|(seen, ..)| *seen == key) {
            continue;
        }
        columns.push((
            key,
            u.arbitrary::<bool>()?.then(|| string(u)).transpose()?,
            u.arbitrary::<bool>()?.then(|| string(u)).transpose()?,
        ));
    }
    Ok(Source {
        system,
        name: u.arbitrary::<bool>()?.then(|| string(u)).transpose()?,
        description: u.arbitrary::<bool>()?.then(|| string(u)).transpose()?,
        columns,
    })
}

/// A `visibility.toml` that declares `sources`.
fn visibility_file(sources: &[Source]) -> String {
    let mut array = Vec::new();
    for source in sources {
        let mut table = toml::Table::new();
        table.insert("system".into(), source.system.clone().into());
        if let Some(name) = &source.name {
            table.insert("name".into(), name.clone().into());
        }
        if let Some(description) = &source.description {
            table.insert("description".into(), description.clone().into());
        }
        if !source.columns.is_empty() {
            let mut columns = toml::Table::new();
            for (key, type_name, description) in &source.columns {
                let mut column = toml::Table::new();
                if let Some(type_name) = type_name {
                    column.insert("type".into(), type_name.clone().into());
                }
                if let Some(description) = description {
                    column.insert("description".into(), description.clone().into());
                }
                columns.insert(key.clone(), column.into());
            }
            table.insert("columns".into(), columns.into());
        }
        array.push(toml::Value::Table(table));
    }
    let mut file = toml::Table::new();
    file.insert("logsources".into(), array.into());
    toml::to_string(&file).expect("a table of strings is TOML")
}

fn trimmed(text: &str) -> Option<String> {
    let text = text.trim();
    (!text.is_empty()).then(|| text.to_owned())
}

/// A source as read: name, description, columns by key.
type Expected = (String, Option<String>, Vec<Column>);

/// A column as written: key, type, description.
type Column = (String, Option<String>, Option<String>);

/// What a read of the model must hold: its sources of a system that declares
/// datasets and a name left after trimming, their columns by key.
fn expected(sources: &[Source], system: &str) -> Vec<Expected> {
    sources
        .iter()
        .filter(|s| s.system == system && DatasetKind::of_system(&s.system).is_some())
        .filter_map(|s| {
            let name = trimmed(s.name.as_deref()?)?;
            let mut columns: Vec<_> = s
                .columns
                .iter()
                .filter(|(key, ..)| !key.trim().is_empty())
                .map(|(key, type_name, description)| {
                    (
                        key.clone(),
                        type_name.as_deref().and_then(trimmed),
                        description.as_deref().and_then(trimmed),
                    )
                })
                .collect();
            columns.sort();
            Some((name, s.description.as_deref().and_then(trimmed), columns))
        })
        .collect()
}

/// What the readers say of the datasets a file declares.
fn declared_holds(declared: &DeclaredDatasets, names: &[&str]) {
    for platform in names {
        let listed: Vec<&str> = declared
            .names(platform)
            .iter()
            .map(String::as_str)
            .collect();
        let sources: Vec<&str> = declared
            .sources(platform)
            .map(|s| s.name.as_str())
            .collect();
        assert_eq!(listed, sources, "{platform}");
        assert_eq!(
            declared.declares(platform),
            !listed.is_empty(),
            "{platform}"
        );
        assert!(
            declared
                .sources_with_columns(platform)
                .all(|s| !s.columns.is_empty()),
            "{platform}"
        );
        for name in &listed {
            assert_eq!(
                declared.status(platform, name),
                Declaration::Declared,
                "{name:?} is declared for {platform}"
            );
            // Blanks around a name a query reads are not part of it.
            assert_eq!(
                declared.status(platform, &format!(" {name}\t")),
                Declaration::Declared
            );
        }
        let status = declared.status(platform, "\u{0}never declared\u{0}");
        match (DatasetKind::of_system(platform), listed.is_empty()) {
            (None, _) | (_, true) => assert_eq!(status, Declaration::Unchecked, "{platform}"),
            (Some(_), false) => assert!(
                status == Declaration::Undeclared || listed.iter().any(|n| n.contains('*')),
                "{platform}: {status:?}"
            ),
        }
    }
    for name in names {
        assert_eq!(
            DeclaredDatasets::default().status(name, "x"),
            Declaration::Unchecked
        );
    }
}

fn visibility(u: &mut Unstructured<'_>) -> Result<()> {
    if u.arbitrary::<bool>()? {
        let text = text(u);
        let read = DeclaredDatasets::from_visibility(text);
        // A byte-order mark is skipped.
        let marked = DeclaredDatasets::from_visibility(&format!("\u{feff}{text}"));
        match (&read, &marked) {
            (Ok(a), Ok(b)) => assert_eq!(a, b, "{text:?}"),
            (Err(_), Err(_)) => {}
            other => panic!("{text:?}: with and without a mark: {other:?}"),
        }
        assert_eq!(read.is_ok(), check_visibility(text).is_ok(), "{text:?}");
        if let Ok(declared) = &read {
            declared_holds(declared, SYSTEMS);
        }
        return Ok(());
    }
    let mut sources = Vec::new();
    for _ in 0..u.int_in_range(0..=4)? {
        sources.push(source(u)?);
    }
    let file = visibility_file(&sources);
    let declared = DeclaredDatasets::from_visibility(&file).unwrap_or_else(|error| {
        panic!("a file the TOML writer wrote does not read: {error}\n{file}")
    });
    for system in SYSTEMS {
        let got: Vec<_> = declared
            .sources(system)
            .map(|s| {
                let mut columns: Vec<_> = s
                    .columns
                    .iter()
                    .map(|c| (c.name.clone(), c.type_name.clone(), c.description.clone()))
                    .collect();
                columns.sort();
                (s.name.clone(), s.description.clone(), columns)
            })
            .collect();
        assert_eq!(got, expected(&sources, system), "{system}\n{file}");
    }
    declared_holds(&declared, SYSTEMS);
    Ok(())
}

// --- declare_dataset -------------------------------------------------------

/// `text` with `range` replaced by `new_text`; the range is the editor's, in
/// the text without its byte-order mark.
fn applied(text: &str, range: Range, new_text: &str) -> String {
    let start = position_to_offset(text, range.start);
    let end = position_to_offset(text, range.end);
    format!("{}{new_text}{}", &text[..start], &text[end..])
}

/// #2795, strictly: the edit to a file with a static empty `logsources` array
/// is a file that does not parse. The saved input in `known.toml` is the marker
/// below; no random input has it (the general run skips such a file).
fn known_2795() {
    let old = "logsources = []\n";
    let edit = declare_dataset(Some(old), "sentinel", "SecurityEvent");
    let after = applied(old, edit.range, &edit.new_text);
    DeclaredDatasets::from_visibility(&after)
        .unwrap_or_else(|error| panic!("the edit makes the file not TOML: {error}\n{after:?}"));
}

fn declaring(u: &mut Unstructured<'_>) -> Result<()> {
    if u.peek_bytes(9) == Some(b"known2795") {
        known_2795();
        return Ok(());
    }
    let platform = match u.int_in_range(0..=5)? {
        0 => string(u)?,
        _ => SYSTEMS[usize::from(u.arbitrary::<u8>()?) % SYSTEMS.len()].to_owned(),
    };
    let name = string(u)?;
    let mut sources = Vec::new();
    let old: Option<String> = match u.int_in_range(0..=3)? {
        0 => None,
        1 => {
            for _ in 0..u.int_in_range(0..=3)? {
                sources.push(source(u)?);
            }
            Some(visibility_file(&sources))
        }
        2 => Some(match u.int_in_range(0..=3)? {
            0 => "# only a comment".to_owned(),
            1 => "[[logsources]]\nname = \"A\"\nsystem = \"sentinel\"".to_owned(),
            2 => "\u{feff}[[logsources]]\r\nname = \"A\"\r\nsystem = \"splunk\"\r\n".to_owned(),
            _ => "\n\n".to_owned(),
        }),
        _ => Some(text(u).to_owned()),
    };
    let edit = declare_dataset(old.as_deref(), &platform, &name);
    assert!(!edit.title.is_empty());

    // The editor's range is in the text without its mark.
    let base = old.as_deref().map_or("", opentide_core::strip_bom);
    oracles::ranges_valid(base, &[edit.range]);
    assert!(
        (edit.range.start.line, edit.range.start.character)
            <= (edit.range.end.line, edit.range.end.character)
    );
    let after = applied(base, edit.range, &edit.new_text);
    assert!(after.starts_with(base) || edit.range.start != edit.range.end);

    // A file that was TOML, and read as declaring its sources, still is, and
    // declares the name too.
    // A static `logsources` array is #2795: the edit makes the file invalid
    // there, and the saved input in `known.toml` holds it. The random run
    // does not draw it.
    let before = toml::from_str::<toml::Table>(base).is_ok_and(|table| {
        !table
            .get("logsources")
            .is_some_and(|v| v.as_array().is_some_and(Vec::is_empty))
    });
    if !before {
        return Ok(());
    }
    let now_declared = DeclaredDatasets::from_visibility(&after).unwrap_or_else(|error| {
        panic!("the edit makes the file not TOML: {error}\n{base:?}\n{after:?}")
    });
    let was = DeclaredDatasets::from_visibility(base).expect("it was TOML");
    let declares = DatasetKind::of_system(&platform).is_some() && trimmed(&name).is_some();
    for system in SYSTEMS.iter().chain([&platform.as_str()]) {
        let (now, then): (Vec<_>, Vec<_>) = (
            now_declared.sources(system).cloned().collect(),
            was.sources(system).cloned().collect(),
        );
        if *system == platform && declares {
            assert_eq!(now.len(), then.len() + 1, "{system}: {after:?}");
            assert_eq!(
                now[..then.len()],
                then[..],
                "{system}: the old sources stay"
            );
            let last = now.last().expect("one was added");
            assert_eq!(
                trimmed(&name).as_deref(),
                Some(last.name.as_str()),
                "{after:?}"
            );
            assert_eq!(
                now_declared.status(system, last.name.as_str()),
                Declaration::Declared
            );
        } else {
            assert_eq!(now, then, "{system}: {after:?}");
        }
    }
    Ok(())
}

// --- elastic.toml ----------------------------------------------------------

fn tenants(u: &mut Unstructured<'_>) -> Result<()> {
    if u.arbitrary::<bool>()? {
        let text = text(u);
        let read = elastic_tenants(text);
        match toml::from_str::<toml::Table>(text) {
            Err(_) => assert!(read.is_empty(), "not TOML, and tenants: {text:?}"),
            Ok(table) => {
                let named = table
                    .get("tenants")
                    .and_then(toml::Value::as_array)
                    .map_or(0, |all| {
                        all.iter()
                            .filter(|t| t.get("name").is_some_and(toml::Value::is_str))
                            .count()
                    });
                assert_eq!(read.len(), named, "{text:?}");
            }
        }
        return Ok(());
    }
    let mut model: Vec<(String, Option<String>)> = Vec::new();
    for _ in 0..u.int_in_range(0..=4)? {
        model.push((
            string(u)?,
            u.arbitrary::<bool>()?.then(|| string(u)).transpose()?,
        ));
    }
    let mut all = Vec::new();
    for (name, version) in &model {
        let mut tenant = toml::Table::new();
        tenant.insert("name".into(), name.clone().into());
        if let Some(version) = version {
            let mut setup = toml::Table::new();
            setup.insert("version".into(), version.clone().into());
            tenant.insert("setup".into(), setup.into());
        }
        all.push(toml::Value::Table(tenant));
    }
    let mut file = toml::Table::new();
    file.insert("tenants".into(), all.into());
    let file = toml::to_string(&file).expect("a table of strings is TOML");
    let read: Vec<_> = elastic_tenants(&file)
        .into_iter()
        .map(|t| (t.name, t.version))
        .collect();
    assert_eq!(read, model, "{file}");
    Ok(())
}

// --- install ---------------------------------------------------------------

/// Installing is the process's: one run at a time holds it, and puts the
/// bundled catalogs back when it is done, whatever happened.
static INSTALL: Mutex<()> = Mutex::new(());

struct Installed<'a>(
    #[allow(dead_code, reason = "held until the catalogs are put back")] MutexGuard<'a, ()>,
);

impl Installed<'_> {
    fn take() -> Installed<'static> {
        Installed(
            INSTALL
                .lock()
                .unwrap_or_else(std::sync::PoisonError::into_inner),
        )
    }
}

impl Drop for Installed<'_> {
    fn drop(&mut self) {
        install_catalog(&Catalog::default()).expect("the bundled catalogs install");
    }
}

/// A `fields.json` from the bytes: the shape of the generated catalog, with
/// rows that are missing a key or hold the wrong type for one.
fn fields_text(u: &mut Unstructured<'_>) -> Result<String> {
    if u.int_in_range(0..=3)? == 0 {
        return Ok(text(u).to_owned());
    }
    const PATHS: &[&str] = &[
        "metadata",
        "metadata.uuid",
        "name",
        "configurations",
        "configurations.sentinel.query",
        "configurations.splunk.query",
        "configurations.elastic.type",
    ];
    let mut rows = Vec::new();
    for _ in 0..u.int_in_range(0..=4)? {
        let mut row: Vec<(&str, Json)> = vec![
            (
                "schema",
                Json::str(
                    ["rule::1.1", "rule::1.0", "threat::1.0", "x"]
                        [usize::from(u.int_in_range(0..=3u8)?)],
                ),
            ),
            (
                "path",
                Json::str(PATHS[usize::from(u.arbitrary::<u8>()?) % PATHS.len()]),
            ),
            ("name", Json::str(string(u)?)),
        ];
        let mut optional =
            |key: &'static str, ok: Json, wrong: Json, u: &mut Unstructured<'_>| -> Result<()> {
                match u.int_in_range(0..=5)? {
                    0 => {}
                    1 => row.push((key, wrong)),
                    _ => row.push((key, ok)),
                }
                Ok(())
            };
        optional("title", Json::str(string(u)?), Json::Int(1), u)?;
        optional("description", Json::str(string(u)?), Json::Null, u)?;
        optional(
            "type",
            Json::str(["string", "object", "array", "enum"][usize::from(u.int_in_range(0..=3u8)?)]),
            Json::from(true),
            u,
        )?;
        optional("required", Json::Bool(u.arbitrary()?), Json::str("yes"), u)?;
        optional("markdown", Json::Bool(u.arbitrary()?), Json::Int(0), u)?;
        optional("hidden", Json::Bool(u.arbitrary()?), Json::Null, u)?;
        optional("capture", Json::str("tide.property"), Json::Int(2), u)?;
        optional(
            "enum",
            Json::from(vec![string(u)?, string(u)?]),
            Json::str("not a list"),
            u,
        )?;
        optional("enum_docs", Json::from(vec![string(u)?]), Json::Int(1), u)?;
        optional("ref", Json::str("threat"), Json::Int(1), u)?;
        optional("const", Json::str(string(u)?), Json::Array(Vec::new()), u)?;
        optional("array", Json::Bool(u.arbitrary()?), Json::str("no"), u)?;
        optional("closed", Json::Bool(u.arbitrary()?), Json::Null, u)?;
        optional(
            "min_items",
            Json::Int(i64::from(u.int_in_range(0..=9u32)?)),
            Json::Int(-1),
            u,
        )?;
        optional(
            "legacy",
            Json::object([(
                string(u)?,
                Json::opt_str(u.arbitrary::<bool>()?.then_some("x")),
            )]),
            Json::Int(1),
            u,
        )?;
        rows.push(Json::object(row));
    }
    let mut top: Vec<(&str, Json)> = vec![("fields", Json::Array(rows))];
    if u.int_in_range(0..=7)? != 0 {
        top.push(("opentide", Json::str("0.0.0")));
    }
    if u.arbitrary::<bool>()? {
        top.push((
            "schemas",
            Json::object([(
                "rule::1.1".to_owned(),
                Json::object([("family", Json::str("rule")), ("closed", Json::Bool(true))]),
            )]),
        ));
    }
    Ok(Json::object(top).to_compact())
}

/// A catalog's `visibility.toml` from the bytes.
fn visibility_text(u: &mut Unstructured<'_>) -> Result<String> {
    if u.int_in_range(0..=3)? == 0 {
        return Ok(text(u).to_owned());
    }
    let mut sources = Vec::new();
    for _ in 0..u.int_in_range(0..=3)? {
        sources.push(source(u)?);
    }
    Ok(visibility_file(&sources))
}

/// What the analysis says of a few fixed texts that a catalog bears on: a
/// Tide object (its fields), KQL (declared tables) and SPL (declared
/// sourcetypes).
fn fixed_answer() -> Vec<(String, Range, String)> {
    const TEXTS: &[(&str, LanguageId, &str)] = &[
        (
            "/w/objects/rules/fixed.yaml",
            LanguageId::TideYaml,
            "name: x\nmetadata:\n  uuid: not-a-uuid\nunknown_key: 1\n",
        ),
        (
            "/w/fixed.kql",
            LanguageId::Kql,
            "SecurityEvent | where EventID == 4624 | take 1",
        ),
        (
            "/w/fixed.spl",
            LanguageId::Spl,
            "index=main sourcetype=wineventlog | head 1",
        ),
    ];
    let mut all = Vec::new();
    for (path, language, text) in TEXTS {
        let host = MemoryWorkspace {
            files: vec![((*path).to_owned(), (*text).to_owned())],
        };
        let response = analyze(
            &host,
            AnalyzeRequest {
                uri: (*path).to_owned(),
                language: *language,
                text: (*text).to_owned(),
            },
        );
        all.extend(
            response
                .diagnostics
                .into_iter()
                .map(|d| (d.code, d.range, d.message)),
        );
    }
    all
}

fn fields(u: &mut Unstructured<'_>) -> Result<()> {
    let fields = fields_text(u)?;
    let _held = Installed::take();
    let before = (catalog_is_workspace(), fixed_answer());
    match opentide_highlight::install_tide_fields(Some(&fields)) {
        Ok(()) => assert!(catalog_is_workspace(), "installed, and not in use"),
        Err(error) => {
            assert!(!error.to_string().is_empty());
            assert_eq!(
                (catalog_is_workspace(), fixed_answer()),
                before,
                "a refusal changed what is in use"
            );
        }
    }
    // No catalog goes back to the bundled one, as the first state was.
    opentide_highlight::install_tide_fields(None).expect("the bundled catalog installs");
    assert_eq!(
        (catalog_is_workspace(), fixed_answer()),
        before,
        "the bundled catalog is not back"
    );
    Ok(())
}

/// The language a text is analysed as, under the catalog.
const LANGUAGES: &[LanguageId] = &[
    LanguageId::TideYaml,
    LanguageId::Kql,
    LanguageId::Spl,
    LanguageId::Esql,
    LanguageId::Eql,
    LanguageId::Kuery,
    LanguageId::Lucene,
];

fn installed(u: &mut Unstructured<'_>) -> Result<()> {
    let catalog = Catalog {
        fields: u.arbitrary::<bool>()?.then(|| fields_text(u)).transpose()?,
        visibility: u
            .arbitrary::<bool>()?
            .then(|| visibility_text(u))
            .transpose()?,
    };
    let language = LANGUAGES[usize::from(u.arbitrary::<u8>()?) % LANGUAGES.len()];
    let analysed = text(u);
    let analysed = &analysed[..analysed.floor_char_boundary(2048)];

    let _held = Installed::take();
    let before = (catalog_is_workspace(), fixed_answer());
    let visibility_reads = catalog
        .visibility
        .as_deref()
        .is_none_or(|v| check_visibility(v).is_ok());
    match install_catalog(&catalog) {
        Err(error) => {
            assert!(!error.to_string().is_empty());
            // Nothing changes.
            assert_eq!(
                (catalog_is_workspace(), fixed_answer()),
                before,
                "a refusal changed what is in use"
            );
            assert!(
                enter_catalog(&catalog).is_err(),
                "installed refused, scoped did not"
            );
        }
        Ok(()) => {
            assert!(visibility_reads, "text that is not TOML installed");
            assert_eq!(catalog_is_workspace(), catalog.fields.is_some());
            let process = fixed_answer();
            // The same catalog in a scope of this thread says the same.
            install_catalog(&Catalog::default()).expect("the bundled catalogs install");
            assert_eq!(
                (catalog_is_workspace(), fixed_answer()),
                before,
                "the bundled catalogs are not back"
            );
            let scope = enter_catalog(&catalog).expect("installed, so it enters");
            assert_eq!(
                fixed_answer(),
                process,
                "installed and scoped say different things"
            );
            // One language analysis under it.
            exercise(language, analysed);
            drop(scope);
        }
    }
    Ok(())
}
