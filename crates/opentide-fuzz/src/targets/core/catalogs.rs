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

use arbitrary::{Result, Unstructured};
use opentide_analysis::{
    AnalyzeRequest, Catalog, DatasetDeclaration, LanguageId, MemoryWorkspace, analyze,
    catalog_is_workspace, check_visibility, declare_dataset, enter_catalog, install_catalog,
};
use opentide_core::datasets::{
    DatasetKind, Declaration, DeclaredDatasets, FIELDS_ONLY_SYSTEMS, glob_matches,
};
use opentide_core::json::{Json, TomlTable};
use opentide_core::{Range, position_to_offset};

use crate::targets::lang::exercise;
use opentide_analysis::tide::elastic_tenants;

use crate::input::text;
use crate::oracles;

pub fn catalogs(u: &mut Unstructured<'_>) -> Result<()> {
    match facet_for(u.arbitrary::<u8>()?) {
        Facet::Globs => globs(u),
        Facet::Visibility => visibility(u),
        Facet::Declaring => declaring(u),
        Facet::Tenants => tenants(u),
        Facet::Fields => fields(u),
        Facet::Installed => installed(u),
    }
}

/// The facets of the table above.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Facet {
    Globs,
    Visibility,
    Declaring,
    Tenants,
    Fields,
    Installed,
}

/// The facet a first byte picks: its remainder by six.
fn facet_for(byte: u8) -> Facet {
    match byte % 6 {
        0 => Facet::Globs,
        1 => Facet::Visibility,
        2 => Facet::Declaring,
        3 => Facet::Tenants,
        4 => Facet::Fields,
        _ => Facet::Installed,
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

/// A pattern and a text to match it against: made of pieces, made to be slow
/// for a backtracking matcher, or the input's own strings.
fn glob_case(u: &mut Unstructured<'_>) -> Result<(String, String)> {
    glob_case_for(u.int_in_range(0..=2)?, u)
}

/// The case a draw picks.
fn glob_case_for(choice: u32, u: &mut Unstructured<'_>) -> Result<(String, String)> {
    Ok(match choice {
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
    })
}

fn globs(u: &mut Unstructured<'_>) -> Result<()> {
    let (pattern, subject) = glob_case(u)?;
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
    string_for(u.int_in_range(0..=7)?, u)
}

/// The string a draw picks.
fn string_for(choice: u32, u: &mut Unstructured<'_>) -> Result<String> {
    Ok(match choice {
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

/// A table of the strings it is given, in the order given.
fn table<const N: usize>(members: [(&str, Json); N]) -> Json {
    Json::object(members)
}

/// A `visibility.toml` that declares `sources`.
fn visibility_file(sources: &[Source]) -> String {
    let mut array = Vec::new();
    for source in sources {
        let mut members: Vec<(String, Json)> = vec![("system".into(), Json::str(&source.system))];
        if let Some(name) = &source.name {
            members.push(("name".into(), Json::str(name)));
        }
        if let Some(description) = &source.description {
            members.push(("description".into(), Json::str(description)));
        }
        // Tables come last: TOML writes a table after the plain values.
        if !source.columns.is_empty() {
            let columns = source.columns.iter().map(|(key, type_name, description)| {
                let mut column = Vec::new();
                if let Some(type_name) = type_name {
                    column.push(("type", Json::str(type_name)));
                }
                if let Some(description) = description {
                    column.push(("description", Json::str(description)));
                }
                (key.clone(), Json::object(column))
            });
            members.push(("columns".into(), Json::object(columns)));
        }
        array.push(Json::object(members));
    }
    toml_text(&table([("logsources", Json::Array(array))]))
}

/// `json`, a table, as TOML text.
fn toml_text(json: &Json) -> String {
    toml::to_string(json).expect("a table of strings is TOML")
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
        .filter(|s| {
            s.system == system
                && (DatasetKind::of_system(&s.system).is_some()
                    || FIELDS_ONLY_SYSTEMS.contains(&s.system.as_str()))
        })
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
fn declared_holds(declared: &DeclaredDatasets, names: &[&str]) -> usize {
    let mut checked = 0;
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
        checked += listed.len();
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
    checked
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
        // A fields-only system has no dataset: `sources` holds none of its log
        // sources, `declared_fields` their columns.
        let model = if DatasetKind::of_system(system).is_some() {
            expected(&sources, system)
        } else {
            Vec::new()
        };
        assert_eq!(got, model, "{system}\n{file}");
        let fields: Vec<(String, Column)> = declared
            .declared_fields(system)
            .map(|(name, c)| {
                (
                    name.to_owned(),
                    (c.name.clone(), c.type_name.clone(), c.description.clone()),
                )
            })
            .collect();
        let mut modelled: Vec<(String, Column)> = Vec::new();
        if FIELDS_ONLY_SYSTEMS.contains(system) {
            for (name, _, columns) in expected(&sources, system) {
                modelled.extend(columns.into_iter().map(|c| (name.clone(), c)));
            }
        }
        // Log sources in file order, each one's columns by key: both sides
        // are already in that order.
        assert_eq!(fields, modelled, "{system}\n{file}");
        for (_, (name, ..)) in &fields {
            assert!(declared.declares_field(system, name), "{system}: {name:?}");
        }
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

/// Whether `declare_dataset` may refuse to edit `base`, as #2846 refuses, and
/// no more:
///
/// 1. the file is not TOML (`Document::parse` fails; `toml` is the same
///    parser, so one read stands for it);
/// 2. `DeclaredDatasets::from_visibility` errs: its one error is the file not
///    being TOML, so it is case 1 (an entry with no name, a name that is not a
///    string, or an entry that is not a table is left out, never an error);
/// 3. `logsources` is there and is neither an array of tables (`[[logsources]]`)
///    nor a static array: a value of another type, an inline table, or a
///    `[logsources]` table;
/// 4. `insert_into_array` errs, which it does for a static array that holds
///    an entry that is not an inline table, and when the array's span cannot
///    be located, which a document read from the text always has (that one is
///    a finding if it fires).
fn refusal_is_justified(base: &str) -> bool {
    let Ok(table) = toml::from_str::<TomlTable>(base) else {
        return true;
    };
    match table.0.member("logsources") {
        None => false,
        Some(Json::Array(items)) => items.iter().any(|item| item.as_object().is_none()),
        Some(_) => true,
    }
}

/// The platform to declare a dataset for: a string, or one of the systems.
fn platform_for(choice: u32, u: &mut Unstructured<'_>) -> Result<String> {
    Ok(match choice {
        0 => string(u)?,
        _ => SYSTEMS[usize::from(u.arbitrary::<u8>()?) % SYSTEMS.len()].to_owned(),
    })
}

/// A small file to edit: a comment, an entry with no table before it, a BOM
/// and CRLF, or blank lines.
fn small_file(choice: u32) -> String {
    match choice {
        0 => "# only a comment".to_owned(),
        1 => "[[logsources]]\nname = \"A\"\nsystem = \"sentinel\"".to_owned(),
        2 => "\u{feff}[[logsources]]\r\nname = \"A\"\r\nsystem = \"splunk\"\r\n".to_owned(),
        _ => "\n\n".to_owned(),
    }
}

/// The file `declare_dataset` edits: none, one that declares drawn `sources`,
/// a small one, or the input's own text.
fn old_file(
    choice: u32,
    u: &mut Unstructured<'_>,
    sources: &mut Vec<Source>,
) -> Result<Option<String>> {
    Ok(match choice {
        0 => None,
        1 => {
            for _ in 0..u.int_in_range(0..=3)? {
                sources.push(source(u)?);
            }
            Some(visibility_file(sources))
        }
        2 => Some(small_file(u.int_in_range(0..=3)?)),
        _ => Some(text(u).to_owned()),
    })
}

fn declaring(u: &mut Unstructured<'_>) -> Result<()> {
    let platform = platform_for(u.int_in_range(0..=5)?, u)?;
    let name = string(u)?;
    let mut sources = Vec::new();
    let old = old_file(u.int_in_range(0..=3)?, u, &mut sources)?;
    // The editor's range is in the text without its mark.
    let base = old.as_deref().map_or("", opentide_core::strip_bom);
    let edit = match declare_dataset(old.as_deref(), &platform, &name) {
        DatasetDeclaration::Edit(edit) => edit,
        DatasetDeclaration::AlreadyDeclared => {
            // The file declares it already: nothing to add, and it says so.
            let declared = DeclaredDatasets::from_visibility(base).unwrap_or_else(|error| {
                panic!("declared already, and not TOML: {error}\n{base:?}")
            });
            assert!(
                declared.names(&platform).iter().any(|n| n == name.trim()),
                "declare_dataset says {name:?} is declared for {platform}, and it is not\n{base:?}"
            );
            return Ok(());
        }
        DatasetDeclaration::Refused(reason) => {
            assert!(!reason.is_empty(), "a refusal with no reason\n{base:?}");
            assert!(
                refusal_is_justified(base),
                "declare_dataset refuses a file it can edit: {reason}\n{base:?}"
            );
            return Ok(());
        }
    };
    assert!(!edit.title.is_empty());
    oracles::ranges_valid(base, &[edit.range]);
    assert!(
        (edit.range.start.line, edit.range.start.character)
            <= (edit.range.end.line, edit.range.end.character)
    );
    let after = applied(base, edit.range, &edit.new_text);

    // A file that was TOML is still, and declares the name too.
    if toml::from_str::<TomlTable>(base).is_err() {
        return Ok(());
    }
    let now_declared = DeclaredDatasets::from_visibility(&after).unwrap_or_else(|error| {
        panic!(
            "declare_dataset_valid: the edit makes the file not TOML: {error}\n{base:?}\n{after:?}"
        )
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
        match toml::from_str::<TomlTable>(text) {
            Err(_) => assert!(read.is_empty(), "not TOML, and tenants: {text:?}"),
            Ok(table) => {
                let named = table
                    .0
                    .member("tenants")
                    .and_then(Json::as_array)
                    .map_or(0, |all| {
                        all.iter()
                            .filter(|t| t.get("name").is_some_and(|name| name.as_str().is_some()))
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
        let mut tenant = vec![("name", Json::str(name))];
        if let Some(version) = version {
            tenant.push(("setup", table([("version", Json::str(version))])));
        }
        all.push(Json::object(tenant));
    }
    let file = toml_text(&table([("tenants", Json::Array(all))]));
    let read: Vec<_> = elastic_tenants(&file)
        .into_iter()
        .map(|t| (t.name, t.version))
        .collect();
    assert_eq!(read, model, "{file}");
    Ok(())
}

// --- install ---------------------------------------------------------------

/// Installing is the process's: the target runs alone ([`crate::global`]),
/// and this puts the bundled catalogs back when the input is done, whatever
/// happened.
struct Installed;

impl Installed {
    fn take() -> Installed {
        Installed
    }
}

impl Drop for Installed {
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

#[cfg(test)]
mod tests {
    use super::*;

    /// A refusal is justified for a file that is not TOML, or whose
    /// `logsources` is not an array of tables, and for nothing else.
    #[test]
    fn a_refusal_is_justified_only_for_a_file_that_cannot_be_edited() {
        assert!(refusal_is_justified("[[logsources\n"));
        assert!(refusal_is_justified("logsources = 1\n"));
        assert!(refusal_is_justified("logsources = [1]\n"));
        assert!(refusal_is_justified("[logsources]\nname = \"A\"\n"));
        assert!(!refusal_is_justified(""));
        assert!(!refusal_is_justified("logsources = []\n"));
        assert!(!refusal_is_justified(
            "logsources = [{ name = \"A\", system = \"sentinel\" }]\n"
        ));
        assert!(!refusal_is_justified("[[logsources]]\nname = \"A\"\n"));
        assert!(!refusal_is_justified("other = 1\n"));
    }

    /// Refusal is for exactly what #2846 refuses, and an edit for the rest:
    /// each base the outcome and `refusal_is_justified` agree on.
    #[test]
    fn declare_dataset_refuses_what_the_justification_says() {
        for base in [
            // Case 1 and 2: not TOML.
            "[[logsources\n",
            "logsources = [\n",
            // Case 3: not an array of tables, nor a static array.
            "logsources = 1\n",
            "logsources = \"x\"\n",
            "logsources = { name = \"A\" }\n",
            "[logsources]\nname = \"A\"\n",
            // Case 4: a static array with an entry that is not a table.
            "logsources = [1]\n",
            "logsources = [{ name = \"A\", system = \"splunk\" }, \"x\"]\n",
            // Edited: TOML that `from_visibility` reads, leaving entries out.
            "[[logsources]]\nname = 1\n",
            "[[logsources]]\nsystem = \"splunk\"\n",
            "logsources = [{ name = 1 }]\n",
            "logsources = []\n",
            "logsources = [{ name = \"A\", system = \"splunk\" }]\n",
            "[[logsources]]\nname = \"A\"\nsystem = \"sentinel\"\n",
            "other = 1\n",
            "",
        ] {
            let refused = matches!(
                declare_dataset(Some(base), "splunk", "x"),
                DatasetDeclaration::Refused(_)
            );
            assert_eq!(refused, refusal_is_justified(base), "{base:?}");
            assert_eq!(
                refused,
                DeclaredDatasets::from_visibility(base).is_err()
                    || toml::from_str::<TomlTable>(base).is_ok_and(|t| t
                        .0
                        .member("logsources")
                        .is_some_and(|v| match v {
                            Json::Array(items) => items.iter().any(|i| i.as_object().is_none()),
                            _ => true,
                        })),
                "{base:?}"
            );
        }
    }

    /// The edit parses and declares the name, for the shapes of `logsources`
    /// a file has, a static array (#2795) among them.
    #[test]
    fn an_edit_parses_and_declares_the_name() {
        for base in [
            "[[logsources]]\nname = \"A\"\nsystem = \"sentinel\"\n",
            "logsources = []\n",
            "logsources = [{ name = \"A\", system = \"splunk\" }]\n",
            "",
        ] {
            let DatasetDeclaration::Edit(edit) = declare_dataset(Some(base), "splunk", "x\ny")
            else {
                panic!("an edit for {base:?}");
            };
            let after = applied(base, edit.range, &edit.new_text);
            let declared = DeclaredDatasets::from_visibility(&after)
                .unwrap_or_else(|error| panic!("{after:?}: {error}"));
            assert!(
                declared.names("splunk").iter().any(|n| n == "x\ny"),
                "{after:?}"
            );
        }
    }

    /// Bytes a seed draws from.
    fn bytes_of(seed: u32) -> Vec<u8> {
        let mut state = seed.wrapping_mul(2_654_435_761).wrapping_add(12345);
        (0..600)
            .map(|_| {
                state ^= state << 13;
                state ^= state >> 17;
                state ^= state << 5;
                state.to_le_bytes()[1]
            })
            .collect()
    }

    #[test]
    fn a_first_byte_picks_a_facet_by_its_remainder_by_six() {
        let picked: Vec<Facet> = (0..=11).map(facet_for).collect();
        let order = [
            Facet::Globs,
            Facet::Visibility,
            Facet::Declaring,
            Facet::Tenants,
            Facet::Fields,
            Facet::Installed,
        ];
        assert_eq!(picked[..6], order);
        assert_eq!(picked[6..], order);
        assert_eq!(facet_for(255), Facet::Tenants);
    }

    #[test]
    fn a_toml_string_is_empty_blank_padded_a_name_or_anything() {
        let (mut empty, mut blank, mut padded, mut glob, mut underscore, mut escapes) =
            (false, false, false, false, false, false);
        for seed in 0..800 {
            let bytes = bytes_of(seed);
            let Ok(text) = string(&mut Unstructured::new(&bytes)) else {
                continue;
            };
            empty |= text.is_empty();
            blank |= text == "  ";
            padded |= text.len() > 2
                && text.starts_with(' ')
                && text.ends_with(' ')
                && !text.trim().is_empty();
            glob |= text == "logs-*";
            underscore |= text == "Sec*_CL";
            escapes |= text == "tab\tnew\nline\"quote'\\";
        }
        assert!(
            empty && blank && padded && glob && underscore && escapes,
            "{empty} {blank} {padded} {glob} {underscore} {escapes}"
        );
    }

    #[test]
    fn a_drawn_fields_file_is_json_with_rows_of_the_catalogs_shape() {
        let (mut rows, mut text_only, mut wrong_type) = (0, 0, 0);
        for seed in 0..600 {
            let bytes = bytes_of(seed);
            let Ok(drawn) = fields_text(&mut Unstructured::new(&bytes)) else {
                continue;
            };
            let Ok(Json::Object(file)) = Json::parse(&drawn) else {
                text_only += 1;
                continue;
            };
            let Some(Json::Array(list)) = file.member("fields") else {
                continue;
            };
            for row in list {
                let Json::Object(row) = row else { continue };
                assert!(row.member("schema").is_some() && row.member("path").is_some());
                rows += 1;
                wrong_type += usize::from(matches!(row.member("title"), Some(Json::Int(_))));
            }
        }
        assert!(rows > 100, "{rows} rows");
        assert!(text_only > 0, "the input's own text was never used");
        assert!(wrong_type > 0, "no row held the wrong type for a key");
    }

    #[test]
    fn the_reference_glob_matches_by_characters_and_a_star_is_any_run() {
        for (pattern, text, expected) in [
            ("", "", true),
            ("", "a", false),
            ("a", "", false),
            ("a", "a", true),
            ("a", "b", false),
            ("a", "aa", false),
            ("*", "", true),
            ("*", "abc", true),
            ("a*", "a", true),
            ("a*", "abc", true),
            ("a*", "ba", false),
            ("*c", "abc", true),
            ("*c", "abd", false),
            ("a*c", "abc", true),
            ("a*c", "ac", true),
            ("a*c", "acb", false),
            ("a*b*c", "axxbyyc", true),
            ("a*b*c", "axxcyyb", false),
            ("**", "x", true),
            ("é*", "éa😀", true),
            ("?", "a", false),
            ("?", "?", true),
        ] {
            assert_eq!(
                reference_glob(pattern, text),
                expected,
                "{pattern:?} on {text:?}"
            );
        }
    }

    #[test]
    fn the_globs_visibility_declaring_and_tenants_facets_read_their_draws() {
        for first in [0_u8, 1, 2, 3] {
            for seed in 0..4 {
                let mut bytes = vec![first];
                bytes.extend(bytes_of(seed));
                let mut u = Unstructured::new(&bytes);
                assert!(catalogs(&mut u).is_ok());
                assert!(u.len() < bytes.len() - 1, "facet {first}: nothing was read");
            }
        }
    }

    #[test]
    fn the_glob_facet_holds_over_a_spread_of_inputs() {
        for seed in 0..600 {
            let mut bytes = vec![0_u8];
            bytes.extend(bytes_of(seed));
            assert!(globs(&mut Unstructured::new(&bytes[1..])).is_ok());
        }
    }

    #[test]
    fn a_drawn_glob_is_letters_wide_characters_and_stars_only_when_asked() {
        let mut seen = std::collections::BTreeSet::new();
        for seed in 0..400 {
            let bytes = bytes_of(seed);
            let plain = glob_piece(&mut Unstructured::new(&bytes), false).expect("a glob");
            assert!(!plain.contains('*'), "{plain:?}");
            assert!(plain.chars().count() <= 12);
            let starred = glob_piece(&mut Unstructured::new(&bytes), true).expect("a glob");
            for part in ["a", "b", "é", "😀"] {
                if plain.contains(part) {
                    seen.insert(part);
                }
            }
            if starred.contains('*') {
                seen.insert("*");
            }
        }
        assert_eq!(seen.len(), 5, "{seen:?}");
    }

    #[test]
    fn a_drawn_source_names_each_system_and_keeps_its_column_keys_apart() {
        let mut systems = std::collections::BTreeSet::new();
        let mut known_systems = 0;
        let (mut odd_system, mut columned, mut named, mut described) = (false, false, false, false);
        for seed in 0..800 {
            let bytes = bytes_of(seed);
            let drawn = source(&mut Unstructured::new(&bytes)).expect("a source");
            if SYSTEMS.contains(&drawn.system.as_str()) {
                known_systems += 1;
                systems.insert(drawn.system.clone());
            } else {
                odd_system = true;
            }
            columned |= drawn.columns.len() >= 2;
            named |= drawn.name.is_some();
            described |= drawn.description.is_some();
            let mut keys: Vec<&String> = drawn.columns.iter().map(|c| &c.0).collect();
            keys.sort();
            keys.dedup();
            assert_eq!(keys.len(), drawn.columns.len(), "{drawn:?}");
            assert!(drawn.columns.len() <= 3);
        }
        assert_eq!(systems.len(), SYSTEMS.len(), "{systems:?}");
        assert!(known_systems > 600, "{known_systems} of 800 name a system");
        assert!(odd_system && columned && named && described);
    }

    #[test]
    fn a_visibility_file_declares_each_source_with_its_columns_after_its_values() {
        let plain = Source {
            system: "splunk".to_owned(),
            name: Some("A".to_owned()),
            description: None,
            columns: Vec::new(),
        };
        let columned = Source {
            system: "sentinel".to_owned(),
            name: Some("B".to_owned()),
            description: Some("d".to_owned()),
            columns: vec![("c".to_owned(), Some("string".to_owned()), None)],
        };
        let text = visibility_file(&[plain.clone(), columned.clone()]);
        let parsed: toml::Table = toml::from_str(&text).expect("TOML");
        let sources = parsed["logsources"].as_array().expect("an array");
        assert_eq!(sources.len(), 2);
        assert!(sources[0].get("columns").is_none(), "{text}");
        assert!(sources[0].get("description").is_none());
        assert_eq!(sources[1]["columns"]["c"]["type"].as_str(), Some("string"));
        assert_eq!(sources[1]["description"].as_str(), Some("d"));
        assert_eq!(sources[1]["name"].as_str(), Some("B"));
    }

    #[test]
    fn a_glob_case_is_pieces_a_slow_run_or_the_inputs_own_strings() {
        let (mut pieces, mut slow, mut own) = (false, false, false);
        for seed in 0..600 {
            let bytes = bytes_of(seed);
            let (pattern, subject) = glob_case(&mut Unstructured::new(&bytes)).expect("a case");
            if pattern.starts_with("a*") && subject.len() > 12 && subject.chars().all(|c| c == 'a')
            {
                slow = true;
                assert!(subject.len() <= 2400);
            } else if !pattern.is_empty()
                && !subject.is_empty()
                && pattern.chars().all(|c| "abé😀*".contains(c))
                && subject.chars().all(|c| "abé😀".contains(c) || c == '*')
            {
                pieces = true;
            } else {
                own = true;
            }
        }
        assert!(pieces && slow && own, "{pieces} {slow} {own}");
    }

    #[test]
    fn a_toml_string_draw_picks_each_kind() {
        let own = [b'x', b'y', b'z', b'w', 4, 5, 6, 7, 8, 9, 10, 11];
        let pick = |choice| string_for(choice, &mut Unstructured::new(&own)).expect("a string");
        assert_eq!(pick(0), "");
        assert_eq!(pick(1), "  ");
        let padded = pick(2);
        assert!(
            padded.starts_with(' ') && padded.ends_with(' ') && padded.len() > 2,
            "{padded:?}"
        );
        assert_eq!(pick(3), "logs-*");
        assert_eq!(pick(4), "Sec*_CL");
        assert_eq!(pick(5), "tab\tnew\nline\"quote'\\");
        for choice in [6, 7, 99] {
            let own_text = pick(choice);
            assert!(!own_text.is_empty() && own_text != padded, "{own_text:?}");
        }
    }

    #[test]
    fn the_columns_a_read_must_hold_are_those_with_a_key_left_after_trimming() {
        let source = Source {
            system: "sentinel".to_owned(),
            name: Some(" T ".to_owned()),
            description: Some("  ".to_owned()),
            columns: vec![
                ("b".to_owned(), Some(" string ".to_owned()), None),
                ("   ".to_owned(), None, None),
                ("a".to_owned(), None, Some("d".to_owned())),
            ],
        };
        let got = expected(std::slice::from_ref(&source), "sentinel");
        assert_eq!(
            got,
            [(
                "T".to_owned(),
                None,
                vec![
                    ("a".to_owned(), None, Some("d".to_owned())),
                    ("b".to_owned(), Some("string".to_owned()), None),
                ]
            )]
        );
        assert!(expected(std::slice::from_ref(&source), "splunk").is_empty());
        let nameless = Source {
            name: Some("  ".to_owned()),
            ..source
        };
        assert!(expected(&[nameless], "sentinel").is_empty());
    }

    #[test]
    fn what_the_readers_say_of_declared_datasets_is_counted_and_checked() {
        let file = "[[logsources]]\nname = \"A\"\nsystem = \"splunk\"\n\n[[logsources]]\nname = \"B\"\nsystem = \"splunk\"\n\n[[logsources]]\nname = \"C\"\nsystem = \"sentinel\"\n";
        let declared = DeclaredDatasets::from_visibility(file).expect("a file");
        assert_eq!(declared_holds(&declared, SYSTEMS), 3);
        assert_eq!(declared_holds(&declared, &["splunk"]), 2);
        assert_eq!(declared_holds(&DeclaredDatasets::default(), SYSTEMS), 0);
        // A platform that no source names is not declared, and is no check.
        assert_eq!(declared_holds(&declared, &["nonsense"]), 0);
    }

    #[test]
    fn a_file_to_edit_is_none_drawn_small_or_the_inputs_own() {
        let mut sources = Vec::new();
        let mut u = Unstructured::new(&[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]);
        assert_eq!(old_file(0, &mut u, &mut sources).expect("a file"), None);
        assert!(sources.is_empty());
        let drawn = old_file(1, &mut u, &mut sources)
            .expect("a file")
            .expect("Some");
        assert!(
            drawn.starts_with("logsources = []")
                || drawn.contains("[[logsources]]")
                || drawn.contains("logsources")
        );
        assert_eq!(drawn, visibility_file(&sources));
        assert_eq!(
            old_file(2, &mut Unstructured::new(&[0, 0, 0]), &mut Vec::new()).expect("a file"),
            Some(small_file(0))
        );
        let own =
            old_file(3, &mut Unstructured::new(b"own text"), &mut Vec::new()).expect("a file");
        assert_eq!(own.as_deref(), Some("own text"));
        assert_eq!(small_file(0), "# only a comment");
        assert!(small_file(1).starts_with("[[logsources]]\nname"));
        assert!(small_file(2).starts_with('\u{feff}') && small_file(2).contains("\r\n"));
        assert_eq!(small_file(3), "\n\n");
        assert_eq!(small_file(9), "\n\n");
    }

    #[test]
    fn a_platform_to_declare_for_is_a_string_or_one_of_the_systems() {
        let own = [b'q', b'r', b's', 4, 5, 6, 7, 8, 9, 10];
        let text = platform_for(0, &mut Unstructured::new(&own)).expect("a platform");
        assert!(
            !SYSTEMS.contains(&text.as_str()) || text.is_empty(),
            "{text:?}"
        );
        let mut seen = std::collections::BTreeSet::new();
        for byte in 0..=255_u8 {
            let system = platform_for(1, &mut Unstructured::new(&[byte])).expect("a platform");
            assert!(SYSTEMS.contains(&system.as_str()), "{system}");
            seen.insert(system);
        }
        assert_eq!(seen.len(), SYSTEMS.len());
    }

    #[test]
    fn dropping_the_installed_guard_puts_the_bundled_catalogs_back() {
        // One test process each under nextest; the guard owns the process's
        // catalog for this test.
        let _guard = crate::global::hold("catalogs");
        // A drawn `fields.json` the catalog accepts.
        let installed = (0..400).any(|seed| {
            let bytes = bytes_of(seed);
            let text = fields_text(&mut Unstructured::new(&bytes)).expect("a file");
            install_catalog(&Catalog {
                fields: Some(text),
                visibility: None,
            })
            .is_ok()
                && catalog_is_workspace()
        });
        assert!(installed, "no drawn fields file installs");
        drop(Installed::take());
        assert!(!catalog_is_workspace());
    }

    #[test]
    fn a_drawn_fields_file_mostly_has_rows_and_a_version_and_a_row_misses_or_mistypes_a_key() {
        let (mut files, mut as_text, mut versioned, mut rows) = (0, 0, 0, 0);
        let (mut no_title, mut int_title, mut text_title, mut negative_min) = (0, 0, 0, 0);
        for seed in 0..1200 {
            let bytes = bytes_of(seed);
            let drawn = fields_text(&mut Unstructured::new(&bytes)).expect("a file");
            files += 1;
            let Ok(Json::Object(file)) = Json::parse(&drawn) else {
                as_text += 1;
                continue;
            };
            versioned += usize::from(file.member("opentide").is_some());
            let Some(Json::Array(list)) = file.member("fields") else {
                continue;
            };
            for row in list {
                let Json::Object(row) = row else { continue };
                rows += 1;
                match row.member("title") {
                    None => no_title += 1,
                    Some(Json::Int(_)) => int_title += 1,
                    Some(_) => text_title += 1,
                }
                negative_min += usize::from(matches!(row.member("min_items"), Some(Json::Int(-1))));
            }
        }
        assert!(
            as_text > 100 && as_text < files / 2,
            "{as_text} of {files} are text"
        );
        let objects = files - as_text;
        assert!(
            versioned > objects / 2 && versioned < objects,
            "{versioned} of {objects}"
        );
        assert!(rows > 300, "{rows}");
        assert!(
            no_title > 0 && int_title > 0 && text_title > no_title,
            "{no_title} {int_title} {text_title}"
        );
        assert!(negative_min > 0, "no row had a wrong min_items");
    }

    #[test]
    fn a_drawn_visibility_file_is_mostly_a_declaration_of_sources() {
        let (mut declared, mut own) = (0, 0);
        for seed in 0..600 {
            let bytes = bytes_of(seed);
            let drawn = visibility_text(&mut Unstructured::new(&bytes)).expect("a file");
            if drawn.starts_with("logsources = []") || drawn.contains("[[logsources]]") {
                declared += 1;
            } else if !drawn.is_empty() {
                own += 1;
            }
        }
        assert!(declared > 200, "{declared} declare sources");
        assert!(own > 50 && own < declared, "{own} are the input's own text");
    }

    #[test]
    fn the_fixed_texts_a_catalog_bears_on_are_analysed_and_a_catalog_changes_the_answer() {
        let _guard = crate::global::hold("catalogs");
        let _held = Installed::take();
        let bundled = fixed_answer();
        assert_eq!(bundled, fixed_answer(), "the same texts, the same answer");
        // A workspace that declares a table the KQL text does not use.
        let file = visibility_file(&[Source {
            system: "sentinel".to_owned(),
            name: Some("Declared_CL".to_owned()),
            description: None,
            columns: Vec::new(),
        }]);
        install_catalog(&Catalog {
            fields: None,
            visibility: Some(file),
        })
        .expect("a catalog installs");
        let declared = fixed_answer();
        assert!(!declared.is_empty(), "an undeclared table is not reported");
        assert_ne!(declared, bundled);
    }

    #[test]
    fn the_fields_and_installed_facets_read_their_draws_and_leave_the_bundled_catalogs() {
        let _guard = crate::global::hold("catalogs");
        for seed in 0..6 {
            let bytes = bytes_of(seed);
            let mut u = Unstructured::new(&bytes);
            assert!(fields(&mut u).is_ok());
            assert!(u.len() < bytes.len(), "fields read nothing");
            assert!(!catalog_is_workspace());
            let mut u = Unstructured::new(&bytes);
            assert!(installed(&mut u).is_ok());
            assert!(u.len() < bytes.len() - 1, "installed read nothing");
            assert!(!catalog_is_workspace());
        }
    }

    #[test]
    fn each_kind_of_glob_case_is_what_its_draw_says() {
        for seed in 0..60 {
            let bytes = bytes_of(seed);
            let case =
                |choice| glob_case_for(choice, &mut Unstructured::new(&bytes)).expect("a case");
            let (pattern, subject) = case(0);
            assert!(
                pattern
                    .chars()
                    .chain(subject.chars())
                    .all(|c| "abé😀*".contains(c)),
                "{pattern:?} {subject:?}"
            );
            assert!(subject.chars().count() <= 12);
            let (pattern, subject) = case(1);
            assert!(pattern.starts_with("a*"), "{pattern:?}");
            assert!(subject.chars().all(|c| c == 'a') && subject.len() <= 2400);
            let (pattern, subject) = case(2);
            assert!(
                pattern.len() + subject.len() <= bytes.len() + 2,
                "{pattern:?}"
            );
        }
        // Only the first kind is made of the pieces: any other is the input's.
        let own = b"\xe2\x82\xac own text";
        let (pattern, _) = glob_case_for(2, &mut Unstructured::new(own)).expect("a case");
        assert!(pattern.contains('€') || !pattern.is_empty());
    }
}
