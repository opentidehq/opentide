//! The docs' platform tables and lists say what the registry says.
//!
//! The registry, `opentide_schema::platforms::PLATFORMS`, is the one source
//! of truth for what each platform can do (`opentide info --json` prints part
//! of it: `can_deploy`, `can_validate` and `can_query`). These pages restate
//! it in tables a person reads, and went stale when a platform gained an
//! offline engine: each check here names the page, the platform and the
//! column that disagrees.

#![expect(
    clippy::string_slice,
    reason = "a test: a slice off a char boundary panics, and a panic is a failed test"
)]
#![expect(
    clippy::expect_used,
    reason = "test helpers: a panic naming the missing page or section is how the test fails"
)]

use std::collections::BTreeSet;
use std::path::PathBuf;

use opentide_schema::platforms::{
    BacktestSupport, ExclusionSupport, ExternalId, Maturity, PLATFORMS, Platform,
};

fn read(relative: &str) -> String {
    let path = PathBuf::from(concat!(env!("CARGO_MANIFEST_DIR"), "/..")).join(relative);
    let text =
        std::fs::read_to_string(&path).unwrap_or_else(|err| panic!("{}: {err}", path.display()));
    // A Windows checkout (`core.autocrlf`, the runners' default) ends these
    // pages' lines with CRLF: the headings and rows are the same text.
    text.replace("\r\n", "\n")
}

/// The text of `page` from the line that is `heading` to the next heading,
/// a `#` line outside a code fence.
fn section<'t>(page: &'t str, heading: &str) -> &'t str {
    let start = page
        .find(&format!("\n{heading}\n"))
        .unwrap_or_else(|| panic!("no section {heading:?}"))
        + heading.len()
        + 2;
    let rest = &page[start..];
    let mut fenced = false;
    let mut offset = 0;
    for line in rest.split_inclusive('\n') {
        if line.starts_with("```") {
            fenced = !fenced;
        } else if !fenced && line.starts_with('#') {
            return &rest[..offset];
        }
        offset += line.len();
    }
    rest
}

/// A table row's cells: split on `|`, but not on an escaped `\|` (`ES\|QL`).
fn cells(line: &str) -> Vec<String> {
    let inner = line.trim().trim_start_matches('|');
    let inner = inner.strip_suffix('|').unwrap_or(inner);
    let mut cells = Vec::new();
    let mut cell = String::new();
    let mut escaped = false;
    for c in inner.chars() {
        if c == '|' && !escaped {
            cells.push(cell.trim().to_owned());
            cell.clear();
        } else {
            cell.push(c);
        }
        escaped = c == '\\';
    }
    cells.push(cell.trim().to_owned());
    cells
}

/// A row of a platform: its id, its cells, and the cell count of its table's
/// header.
struct Row {
    id: String,
    cells: Vec<String>,
    columns: usize,
}

impl Row {
    fn cell(&self, column: usize) -> &str {
        self.cells.get(column).map_or("", String::as_str)
    }
}

/// Each table row of `text` whose first or second cell names a platform
/// (`` `id` ``, or `` `id` (...) ``).
fn rows(text: &str) -> Vec<Row> {
    let mut found = Vec::new();
    let mut columns = 0;
    let mut in_table = false;
    for line in text.lines() {
        if !line.starts_with('|') {
            in_table = false;
            continue;
        }
        let row = cells(line);
        if !in_table {
            in_table = true;
            columns = row.len();
            continue;
        }
        if line.starts_with("|-") || line.starts_with("|:") {
            continue;
        }
        let id = row.iter().take(2).find_map(|cell| {
            let name = cell.strip_prefix('`')?.split('`').next()?;
            PLATFORMS
                .iter()
                .any(|p| p.id == name)
                .then(|| name.to_owned())
        });
        if let Some(id) = id {
            found.push(Row {
                id,
                cells: row,
                columns,
            });
        }
    }
    found
}

fn platform(id: &str) -> &'static Platform {
    PLATFORMS
        .iter()
        .find(|p| p.id == id)
        .expect("a registry platform")
}

/// The product's name as the docs write it: a beta platform's says so.
fn product(p: &Platform) -> String {
    match p.maturity {
        Maturity::Stable => p.label.to_owned(),
        Maturity::Beta { .. } => format!("{}{BETA}", p.label),
    }
}

/// What follows the product name of a beta platform.
const BETA: &str = " (beta)";

/// What is wrong with the two places a platform's page names its product, the
/// frontmatter's `title` and the `# ` heading, for a platform of `maturity`.
fn page_maturity_wrong(page: &str, text: &str, maturity: Maturity) -> Vec<String> {
    let beta = matches!(maturity, Maturity::Beta { .. });
    let mut wrong = Vec::new();
    for prefix in ["title: ", "# "] {
        let Some(name) = text.lines().find_map(|line| line.strip_prefix(prefix)) else {
            wrong.push(format!("{page}: no {prefix:?} line"));
            continue;
        };
        if name.ends_with(BETA) != beta {
            wrong.push(format!(
                "{page}: {prefix:?} is {name:?}, the registry says {}",
                maturity.name()
            ));
        }
    }
    wrong
}

#[test]
fn each_platform_s_page_says_beta_exactly_when_the_registry_does() {
    let mut wrong = Vec::new();
    for p in PLATFORMS {
        let page = format!("docs/usage/platforms/{}.md", p.id.replace('_', "-"));
        wrong.extend(page_maturity_wrong(&page, &read(&page), p.maturity));
    }
    check(&wrong);
}

#[test]
fn a_page_is_held_to_its_maturity_in_both_directions() {
    let beta = Maturity::Beta { reason: "x" };
    let said = "---\ntitle: Acme (beta)\n---\n\n# Acme (beta)\n";
    let silent = "---\ntitle: Acme\n---\n\n# Acme\n";
    assert_eq!(page_maturity_wrong("p", said, beta), Vec::<String>::new());
    assert_eq!(
        page_maturity_wrong("p", silent, Maturity::Stable),
        Vec::<String>::new()
    );
    assert_eq!(page_maturity_wrong("p", silent, beta).len(), 2);
    assert_eq!(page_maturity_wrong("p", said, Maturity::Stable).len(), 2);
    assert_eq!(page_maturity_wrong("p", "", beta).len(), 2);
}

/// The names a page may give a registry language, any of which will do.
fn display_names(language: &str) -> &'static [&'static str] {
    match language {
        "kql" => &["KQL"],
        "spl" => &["SPL"],
        "esql" => &["ES\\|QL", "ES|QL"],
        "eql" => &["EQL"],
        "kuery" => &["Kibana KQL", "Kuery"],
        "lucene" => &["Lucene"],
        "falco" => &["Falco"],
        "cql" => &["CQL"],
        "yara" => &["YARA"],
        "exabeam" => &["Exabeam Query Language"],
        "yaral" => &["YARA-L"],
        "datadog" => &["Datadog search syntax"],
        "s1ql" => &["S1QL"],
        "sigma" => &["Sigma"],
        "powerquery" => &["PowerQuery"],
        "telemetry" => &["telemetry"],
        other => panic!("no display name for the registry language {other:?}: add one here"),
    }
}

/// Each of `languages` that `cell` does not name.
fn unnamed<'l>(cell: &str, languages: &[&'l str]) -> Vec<&'l str> {
    languages
        .iter()
        .copied()
        .filter(|language| {
            !display_names(language)
                .iter()
                .any(|name| cell.contains(name))
        })
        .collect()
}

/// Every registry platform has exactly one row, each as wide as its header.
fn one_row_each(page: &str, rows: &[Row], wrong: &mut Vec<String>) {
    for p in PLATFORMS {
        let count = rows.iter().filter(|row| row.id == p.id).count();
        if count != 1 {
            wrong.push(format!("{page}: `{}` has {count} rows, not 1", p.id));
        }
    }
    for row in rows {
        if row.cells.len() != row.columns {
            wrong.push(format!(
                "{page}: `{}`'s row has {} cells, its header {}",
                row.id,
                row.cells.len(),
                row.columns
            ));
        }
    }
}

fn check(wrong: &[String]) {
    assert!(
        wrong.is_empty(),
        "the docs disagree with the registry (crates/opentide-schema/src/platforms.rs):\n  {}",
        wrong.join("\n  ")
    );
}

fn count(keep: fn(&Platform) -> bool) -> usize {
    PLATFORMS.iter().filter(|p| keep(p)).count()
}

/// What a table's `backtest` cell says of `support`: `no (target: replayed)`
/// while a backtest is pending, `no` where none exists, `available (native)`
/// once one has shipped.
fn backtest_cell(support: BacktestSupport) -> String {
    match support {
        BacktestSupport::Unsupported => "no".to_owned(),
        BacktestSupport::Pending(fidelity) => format!("no (target: {fidelity})"),
        BacktestSupport::Available(fidelity) => format!("available ({fidelity})"),
    }
}

/// What a table's `Exclusions` cell says of `support`: `no (target: inline)`
/// while the mode is pending, `no` where the platform takes none, `available
/// (inline)` once opentide compiles it.
fn exclusions_cell(support: ExclusionSupport) -> String {
    match support {
        ExclusionSupport::Unsupported => "no".to_owned(),
        ExclusionSupport::Pending(_) => format!("no (target: {})", support.mode_name()),
        ExclusionSupport::Available(_) => format!("available ({})", support.mode_name()),
    }
}

/// What is wrong with the `Exclusions` cell at `column` of `row`, if anything.
fn exclusions_wrong(page: &str, row: &Row, column: usize) -> Option<String> {
    let expected = exclusions_cell(platform(&row.id).exclusions);
    (row.cell(column) != expected).then(|| {
        format!(
            "{page}: `{}`'s exclusions is {:?}, the registry says {expected:?}",
            row.id,
            row.cell(column)
        )
    })
}

/// The registry's exclusions counts.
fn exclusions_counts() -> String {
    format!(
        "{} compile exclusions ({} pending, {} takes none)",
        count(|p| p.exclusions.is_available()),
        count(|p| matches!(p.exclusions, ExclusionSupport::Pending(_))),
        count(|p| p.exclusions == ExclusionSupport::Unsupported),
    )
}

/// What is wrong with the `backtest` cell of `row`'s `column` on `page`
/// against `support`, if anything.
fn backtest_wrong_for(
    page: &str,
    row: &Row,
    column: usize,
    support: BacktestSupport,
) -> Option<String> {
    let want = backtest_cell(support);
    (row.cell(column) != want).then(|| {
        format!(
            "{page}: `{}`'s backtest is {:?}, the registry says {want:?}",
            row.id,
            row.cell(column)
        )
    })
}

/// [`backtest_wrong_for`] against the registry's row of the platform.
fn backtest_wrong(page: &str, row: &Row, column: usize) -> Option<String> {
    backtest_wrong_for(page, row, column, platform(&row.id).backtest)
}

/// The backtest counts of `supports` as the root `AGENTS.md` words them.
fn backtest_counts_of(supports: &[BacktestSupport]) -> String {
    let available = supports.iter().filter(|s| s.is_available()).count();
    let pending = supports
        .iter()
        .filter(|s| matches!(s, BacktestSupport::Pending(_)))
        .count();
    format!("{available} `opentide backtest` ({pending} pending)")
}

/// The registry's backtest counts.
fn backtest_counts() -> String {
    let supports: Vec<_> = PLATFORMS.iter().map(|p| p.backtest).collect();
    backtest_counts_of(&supports)
}

#[test]
fn agents_md_s_platforms_table_and_counts_are_the_registry_s() {
    let page = read("AGENTS.md");
    let text = section(&page, "## Platforms");
    let table = rows(text);
    let mut wrong = Vec::new();
    one_row_each("AGENTS.md", &table, &mut wrong);
    for row in &table {
        let p = platform(&row.id);
        let mut expect = |column: usize, name: &str, ok: bool| {
            if !ok {
                wrong.push(format!(
                    "AGENTS.md: `{}`'s {name} is {:?}",
                    row.id,
                    row.cell(column)
                ));
            }
        };
        expect(1, "product", row.cell(1) == product(p));
        expect(2, "deploy", (row.cell(2) == "✅") == p.deploys);
        expect(
            3,
            "compile without a tenant",
            (row.cell(3) == "✅") == p.compiles_offline,
        );
        expect(4, "tenant check", (row.cell(4) == "✅") == p.live_check);
        let offline = row.cell(5);
        expect(
            5,
            "offline engine",
            !offline.is_empty() && offline.starts_with('—') == p.offline_languages.is_empty(),
        );
        expect(
            5,
            "offline engine's languages",
            unnamed(offline, p.offline_languages).is_empty(),
        );
        let query = row.cell(6);
        expect(
            6,
            "`opentide query`",
            !query.is_empty() && (query == "—") != p.query_runner,
        );
        expect(
            6,
            "`opentide query`'s languages",
            unnamed(query, p.runner_languages).is_empty(),
        );
        wrong.extend(backtest_wrong("AGENTS.md", row, 7));
        let exclusions = exclusions_cell(p.exclusions);
        if row.cell(8) != exclusions {
            wrong.push(format!(
                "AGENTS.md: `{}`'s exclusions is {:?}, the registry says {exclusions:?}",
                row.id,
                row.cell(8)
            ));
        }
    }
    let sentence = format!(
        "All {} deploy; {} have a tenant check, {} an offline engine, {} `opentide query`, {}.",
        count(|p| p.deploys),
        count(|p| p.live_check),
        count(|p| !p.offline_languages.is_empty()),
        count(|p| p.query_runner),
        backtest_counts(),
    );
    let text = text.replace('\n', " ");
    for sentence in [sentence, exclusions_counts()] {
        if !text.contains(&sentence) {
            wrong.push(format!("AGENTS.md: the counts are not {sentence:?}"));
        }
    }
    check(&wrong);
}

#[test]
fn new_s_platform_choices_are_every_platform() {
    let page = read("docs/cli/new.md");
    let row = page
        .lines()
        .find(|line| line.starts_with("| `--platform` |"))
        .expect("docs/cli/new.md's --platform row");
    let named: BTreeSet<&str> = row.split('`').skip(3).step_by(2).collect();
    let registry: BTreeSet<&str> = PLATFORMS.iter().map(|p| p.id).collect();
    let mut wrong = Vec::new();
    if named != registry {
        wrong.push(format!(
            "docs/cli/new.md: `--platform` lists {named:?}, the registry has {registry:?}"
        ));
    }
    check(&wrong);
}

#[test]
fn query_md_s_platform_choices_are_the_query_runners() {
    let page = read("docs/cli/query.md");
    let row = page
        .lines()
        .find(|line| line.starts_with("| `--platform` |"))
        .expect("docs/cli/query.md's --platform row");
    let named: BTreeSet<&str> = row.split('`').skip(1).step_by(2).collect();
    let mut wrong = Vec::new();
    for p in PLATFORMS {
        let said = named.contains(p.id);
        if p.query_runner && !said {
            wrong.push(format!(
                "docs/cli/query.md: `--platform` does not list `{}`",
                p.id
            ));
        }
        if !p.query_runner && said && !row.contains(&format!("`{}` has no query runner", p.id)) {
            wrong.push(format!(
                "docs/cli/query.md: `--platform` lists `{}`, which has no query runner",
                p.id
            ));
        }
    }
    check(&wrong);
}

#[test]
fn setup_md_has_a_flag_for_every_platform() {
    let page = read("docs/cli/setup.md");
    let text = section(&page, "### setup platforms");
    let mut wrong = Vec::new();
    for p in PLATFORMS {
        let flag = format!("| `--{}` |", p.id.replace('_', "-"));
        if text.lines().filter(|line| line.starts_with(&flag)).count() != 1 {
            wrong.push(format!(
                "docs/cli/setup.md: `setup platforms` has no one {flag:?} row"
            ));
        }
    }
    check(&wrong);
}

#[test]
fn validate_md_s_offline_and_live_tables_are_the_registry_s() {
    let page = read("docs/cli/validate-query.md");
    let mut wrong = Vec::new();
    // The offline engine: one row per platform that has one, and no other,
    // naming the platform's languages.
    let offline = rows(section(&page, "### Offline: the analysis engine"));
    let listed: BTreeSet<&str> = offline.iter().map(|row| row.id.as_str()).collect();
    let registry: BTreeSet<&str> = PLATFORMS
        .iter()
        .filter(|p| !p.offline_languages.is_empty())
        .map(|p| p.id)
        .collect();
    if listed != registry {
        wrong.push(format!(
            "docs/cli/validate-query.md, offline engine: lists {listed:?}, the registry has {registry:?}"
        ));
    }
    for row in &offline {
        let missing = unnamed(row.cell(1), platform(&row.id).offline_languages);
        if !missing.is_empty() || row.cells.len() != row.columns {
            wrong.push(format!(
                "docs/cli/validate-query.md, offline engine: `{}`'s row {:?} does not name {missing:?}",
                row.id,
                row.cell(1)
            ));
        }
    }
    // The supported platforms: `--live` and offline per platform.
    let text = section(&page, "### Supported platforms");
    let supported = rows(text);
    one_row_each(
        "docs/cli/validate-query.md, supported platforms",
        &supported,
        &mut wrong,
    );
    for row in &supported {
        let p = platform(&row.id);
        if row.cell(1).starts_with('✅') != p.live_check {
            wrong.push(format!(
                "docs/cli/validate-query.md: `{}`'s --live is {:?}",
                row.id,
                row.cell(1)
            ));
        }
        if row.cell(2).starts_with('✅') == p.offline_languages.is_empty() {
            wrong.push(format!(
                "docs/cli/validate-query.md: `{}`'s offline is {:?}",
                row.id,
                row.cell(2)
            ));
        }
        wrong.extend(backtest_wrong("docs/cli/validate-query.md", row, 3));
    }
    let words = |n: usize| {
        [
            "zero", "one", "two", "three", "four", "five", "six", "seven", "eight", "nine", "ten",
            "eleven", "twelve", "thirteen", "fourteen", "fifteen",
        ]
        .get(n)
        .copied()
        .expect("a count of platforms")
    };
    let sentence = format!(
        "Live query validation works on **{} platforms**; the offline engine on {}, {} of them the same",
        words(count(|p| p.live_check)),
        words(count(|p| !p.offline_languages.is_empty())),
        words(count(|p| p.live_check && !p.offline_languages.is_empty())),
    );
    if !text.replace('\n', " ").contains(&sentence) {
        wrong.push(format!(
            "docs/cli/validate-query.md: the counts are not {sentence:?}"
        ));
    }
    check(&wrong);
}

#[test]
fn the_platforms_page_s_capability_matrix_is_the_registry_s() {
    let page = read("docs/usage/concepts/platforms.md");
    let table = rows(section(&page, "## Capability matrix"));
    let mut wrong = Vec::new();
    one_row_each("docs/usage/concepts/platforms.md", &table, &mut wrong);
    for row in &table {
        let p = platform(&row.id);
        for (column, name, value) in [
            (2, "deploy", p.deploys),
            (3, "query validate (live)", p.live_check),
            (4, "offline query check", !p.offline_languages.is_empty()),
            (5, "query", p.query_runner),
        ] {
            let cell = row.cell(column);
            if cell.is_empty() || (cell != "no") != value {
                wrong.push(format!(
                    "docs/usage/concepts/platforms.md: `{}`'s {name} is {cell:?}",
                    row.id
                ));
            }
        }
    }
    for row in &table {
        wrong.extend(backtest_wrong("docs/usage/concepts/platforms.md", row, 7));
        wrong.extend(exclusions_wrong("docs/usage/concepts/platforms.md", row, 8));
    }
    check(&wrong);
}

#[test]
fn the_exclusions_page_s_platform_table_is_the_registry_s() {
    let page = read("docs/usage/concepts/exclusions.md");
    let table = rows(section(&page, "## Platforms"));
    let mut wrong = Vec::new();
    one_row_each("docs/usage/concepts/exclusions.md", &table, &mut wrong);
    for row in &table {
        wrong.extend(exclusions_wrong(
            "docs/usage/concepts/exclusions.md",
            row,
            2,
        ));
    }
    check(&wrong);
}

#[test]
fn backtest_md_s_platform_table_is_the_registry_s() {
    let page = read("docs/cli/backtest.md");
    let table = rows(section(&page, "## Platforms"));
    let mut wrong = Vec::new();
    one_row_each("docs/cli/backtest.md", &table, &mut wrong);
    for row in &table {
        wrong.extend(backtest_wrong("docs/cli/backtest.md", row, 1));
    }
    check(&wrong);
}

fn row_of(id: &str, backtest: &str) -> Row {
    Row {
        id: id.to_owned(),
        cells: vec![format!("`{id}`"), backtest.to_owned()],
        columns: 2,
    }
}

#[test]
fn a_backtest_cell_is_held_to_what_it_is_given_in_both_directions() {
    use opentide_schema::platforms::{BacktestSupport as B, Fidelity as F};
    // Each state as a table words it (good) and as it must not (bad); the
    // supports are given, so the registry's own values do not matter here.
    for (support, good, bad) in [
        (
            B::Pending(F::Replayed),
            "no (target: replayed)",
            "no (target: estimated)",
        ),
        (
            B::Pending(F::Estimated),
            "no (target: estimated)",
            "no (target: replayed)",
        ),
        (B::Pending(F::Native), "no (target: native)", "no"),
        (B::Unsupported, "no", "no (target: replayed)"),
        (
            B::Available(F::Native),
            "available (native)",
            "no (target: native)",
        ),
    ] {
        assert_eq!(
            backtest_wrong_for("page", &row_of("x", good), 1, support),
            None,
            "{support:?}"
        );
        let wrong = backtest_wrong_for("page", &row_of("x", bad), 1, support).expect("wrong");
        assert!(
            wrong.contains("`x`") && wrong.contains(&format!("{bad:?}")),
            "{wrong}"
        );
    }
    // An empty cell, the retired spellings, and a cell that is not the column.
    let pending = B::Pending(F::Replayed);
    for cell in ["", "pending (replayed)", "—"] {
        assert!(backtest_wrong_for("page", &row_of("x", cell), 1, pending).is_some());
    }
    assert!(
        backtest_wrong_for("page", &row_of("x", "no (target: replayed)"), 5, pending).is_some()
    );
    assert!(backtest_wrong_for("page", &row_of("x", "—"), 1, B::Unsupported).is_some());
}

#[test]
fn the_backtest_cell_of_each_state_is_worded_as_the_tables_word_it() {
    use opentide_schema::platforms::Fidelity as F;
    assert_eq!(backtest_cell(BacktestSupport::Unsupported), "no");
    assert_eq!(
        backtest_cell(BacktestSupport::Pending(F::Native)),
        "no (target: native)"
    );
    assert_eq!(
        backtest_cell(BacktestSupport::Available(F::Estimated)),
        "available (estimated)"
    );
}

#[test]
fn the_backtest_counts_word_available_and_pending_apart() {
    use opentide_schema::platforms::{BacktestSupport as B, Fidelity as F};
    assert_eq!(backtest_counts_of(&[]), "0 `opentide backtest` (0 pending)");
    assert_eq!(
        backtest_counts_of(&[
            B::Unsupported,
            B::Pending(F::Native),
            B::Pending(F::Replayed),
            B::Available(F::Estimated),
        ]),
        "1 `opentide backtest` (2 pending)"
    );
}

/// A count as English, for the prose that names how many platforms there are.
fn count_word(n: usize) -> &'static str {
    [
        "zero", "one", "two", "three", "four", "five", "six", "seven", "eight", "nine", "ten",
        "eleven", "twelve", "thirteen", "fourteen", "fifteen",
    ]
    .get(n)
    .copied()
    .expect("a count of platforms")
}

#[test]
fn the_facade_s_readme_and_crate_docs_name_the_platforms_opentide_deploys_to() {
    // The README is the crates.io page; lib.rs is docs.rs's. Both said "nine"
    // when there were thirteen.
    let sentence = format!(
        "to the {} platforms opentide deploys to",
        count_word(count(|p| p.deploys))
    );
    let mut wrong = Vec::new();
    for page in ["crates/opentide/README.md", "crates/opentide/src/lib.rs"] {
        let text = read(page)
            .lines()
            .map(|line| line.trim_start_matches("//!").trim())
            .collect::<Vec<_>>()
            .join(" ");
        if !text.contains(&sentence) {
            wrong.push(format!("{page}: does not say {sentence:?}"));
        }
    }
    check(&wrong);
}

/// The names a page may give a registry platform in prose, any of which will
/// do.
fn prose_names(platform: &str) -> &'static [&'static str] {
    match platform {
        "sentinel" => &["Microsoft Sentinel", "Sentinel"],
        "microsoft_defender" => &["Microsoft Defender", "Defender"],
        "splunk" => &["Splunk"],
        "sentinel_one" => &["SentinelOne"],
        "crowdstrike" => &["CrowdStrike"],
        "harfanglab" => &["HarfangLab"],
        "carbon_black_cloud" => &["Carbon Black Cloud", "Carbon Black"],
        "elastic" => &["Elastic"],
        "sysdig" => &["Sysdig"],
        "bitdefender" => &["Bitdefender"],
        "graylog" => &["Graylog"],
        "exabeam" => &["Exabeam"],
        "google_secops" => &["Google SecOps", "Google Security Operations"],
        "datadog" => &["Datadog"],
        "rapid7" => &["Rapid7"],
        other => panic!("no prose name for the registry platform {other:?}: add one here"),
    }
}

/// The registry platform a prose `name` is, whole: `Sentinel` is not
/// `SentinelOne`.
fn platform_named(name: &str) -> Option<&'static str> {
    PLATFORMS
        .iter()
        .find(|p| prose_names(p.id).contains(&name))
        .map(|p| p.id)
}

/// The phrases that introduce a prose list of the platforms that keep vendor
/// ids, each followed by the list's `(`.
const LIST_OPENERS: [&str; 4] = [
    "keep vendor ids (",
    "keeps vendor ids (",
    "keep ids (",
    "keeps ids (",
];

/// Each parenthesised list `text` gives after a phrase of [`LIST_OPENERS`],
/// up to its first `)`, with line breaks read as spaces. A parenthesis that
/// starts `see ` points to a page and is no list.
fn vendor_id_lists(text: &str) -> Vec<String> {
    let text = text.replace('\n', " ");
    let mut found = Vec::new();
    for opener in LIST_OPENERS {
        for (at, _) in text.match_indices(opener) {
            let rest = &text[at + opener.len()..];
            // `(see [Deployment state](...))` is a pointer, not a list.
            if let Some(end) = rest.find(')').filter(|_| !rest.starts_with("see ")) {
                found.push((at, rest[..end].to_owned()));
            }
        }
    }
    found.sort();
    found.into_iter().map(|(_, list)| list).collect()
}

/// The items of a prose `list` (`A, B and C, and platform plugins`) that name
/// a platform: the plugin item and empty ones dropped.
fn list_items(list: &str) -> Vec<String> {
    list.replace(" and ", ",")
        .split(',')
        .map(|item| item.trim().trim_start_matches("and ").trim())
        .filter(|item| !item.is_empty() && *item != "platform plugins")
        .map(str::to_owned)
        .collect()
}

/// What is wrong with the `list` of platforms that keep vendor ids on `page`
/// against the `expected` platform ids: the names that are no platform, and
/// the platforms it lists wrongly or leaves out.
fn vendor_id_list_wrong(page: &str, list: &str, expected: &BTreeSet<&str>) -> Vec<String> {
    let mut wrong = Vec::new();
    let mut named = BTreeSet::new();
    for item in list_items(list) {
        match platform_named(&item) {
            Some(id) => {
                named.insert(id);
            }
            None => wrong.push(format!(
                "{page}: the list of platforms that keep vendor ids ({list}) names {item:?}, which is no platform"
            )),
        }
    }
    for id in named.difference(expected) {
        wrong.push(format!(
            "{page}: the list of platforms that keep vendor ids ({list}) names `{id}`, which keeps none"
        ));
    }
    for id in expected.difference(&named) {
        wrong.push(format!(
            "{page}: the list of platforms that keep vendor ids ({list}) leaves out `{id}`"
        ));
    }
    wrong
}

/// Every `.md` file under `dir` (relative to the repository root), as
/// root-relative paths.
fn markdown_pages(dir: &str, found: &mut Vec<String>) {
    let root = PathBuf::from(concat!(env!("CARGO_MANIFEST_DIR"), "/.."));
    let entries = std::fs::read_dir(root.join(dir)).unwrap_or_else(|err| panic!("{dir}: {err}"));
    for entry in entries {
        let name = entry
            .unwrap_or_else(|err| panic!("{dir}: {err}"))
            .file_name()
            .to_string_lossy()
            .into_owned();
        let relative = format!("{dir}/{name}");
        if root.join(&relative).is_dir() {
            markdown_pages(&relative, found);
        } else if std::path::Path::new(&name)
            .extension()
            .is_some_and(|ext| ext.eq_ignore_ascii_case("md"))
        {
            found.push(relative);
        }
    }
}

#[test]
fn every_prose_list_of_the_platforms_that_keep_vendor_ids_is_the_registry_s() {
    let expected: BTreeSet<&str> = opentide_schema::platforms::state_platforms()
        .into_iter()
        .collect();
    let mut pages = vec!["AGENTS.md".to_owned()];
    markdown_pages("docs", &mut pages);
    let mut wrong = Vec::new();
    let mut lists = 0;
    for page in &pages {
        for list in vendor_id_lists(&read(page)) {
            lists += 1;
            wrong.extend(vendor_id_list_wrong(page, &list, &expected));
        }
    }
    if lists == 0 {
        wrong.push(
            "no page has a list of the platforms that keep vendor ids: the phrases this test looks for are gone, or the test is blind"
                .to_owned(),
        );
    }
    check(&wrong);
}

/// The ids of the eight platforms that keep vendor ids, as a unit test's
/// given registry.
fn eight() -> BTreeSet<&'static str> {
    [
        "sentinel_one",
        "crowdstrike",
        "sysdig",
        "bitdefender",
        "graylog",
        "exabeam",
        "google_secops",
        "datadog",
    ]
    .into_iter()
    .collect()
}

const GOOD_LIST: &str = "SentinelOne, CrowdStrike, Sysdig, Bitdefender, Graylog, Exabeam, Google SecOps and Datadog, and platform plugins";

#[test]
fn a_vendor_id_list_is_held_to_the_platforms_it_is_given_in_both_directions() {
    assert_eq!(
        vendor_id_list_wrong("page", GOOD_LIST, &eight()),
        Vec::<String>::new()
    );
    // The serial comma and the long name of Google SecOps are the same list.
    assert_eq!(
        vendor_id_list_wrong(
            "page",
            "SentinelOne, CrowdStrike, Sysdig, Bitdefender, Graylog, Exabeam, Google Security Operations, Datadog, and platform plugins",
            &eight()
        ),
        Vec::<String>::new()
    );

    // Microsoft Defender keeps no ids, and Datadog is missing.
    let list = "Microsoft Defender, SentinelOne, CrowdStrike, Sysdig, Bitdefender, Graylog, Exabeam and Google SecOps";
    assert_eq!(
        vendor_id_list_wrong("page", list, &eight()),
        vec![
            format!(
                "page: the list of platforms that keep vendor ids ({list}) names `microsoft_defender`, which keeps none"
            ),
            format!(
                "page: the list of platforms that keep vendor ids ({list}) leaves out `datadog`"
            ),
        ]
    );

    // A name that is no platform.
    let list = format!("{GOOD_LIST}, Acme");
    assert_eq!(
        vendor_id_list_wrong("page", &list, &eight()),
        vec![format!(
            "page: the list of platforms that keep vendor ids ({list}) names \"Acme\", which is no platform"
        )]
    );
}

#[test]
fn sentinel_is_not_sentinel_one_in_a_vendor_id_list() {
    assert_eq!(platform_named("SentinelOne"), Some("sentinel_one"));
    assert_eq!(platform_named("Sentinel"), Some("sentinel"));
    assert_eq!(platform_named("Microsoft Sentinel"), Some("sentinel"));
    assert_eq!(platform_named("Sentinel One"), None);
    // A list of SentinelOne alone leaves out the others and names no `sentinel`.
    let wrong = vendor_id_list_wrong("page", "SentinelOne", &["sentinel_one"].into());
    assert!(wrong.is_empty(), "{wrong:?}");
    let wrong = vendor_id_list_wrong("page", "Sentinel", &["sentinel_one"].into());
    assert_eq!(wrong.len(), 2, "{wrong:?}");
    assert!(
        wrong[0].contains("`sentinel`, which keeps none"),
        "{wrong:?}"
    );
    assert!(wrong[1].contains("leaves out `sentinel_one`"), "{wrong:?}");
}

#[test]
fn the_vendor_id_lists_of_a_page_are_found_by_their_openers() {
    let text = "a platform that keeps vendor ids (A, B and\nC, and platform plugins) here, and\nplatforms that keep ids (D and E) and the eight that keep vendor ids (F) and one that keeps ids (G).\nNo list: keep vendor ids without one, or keeps ids [H].";
    assert_eq!(
        vendor_id_lists(text),
        vec!["A, B and C, and platform plugins", "D and E", "F", "G"]
    );
    assert!(vendor_id_lists("keep vendor ids (never closed").is_empty());
    assert!(vendor_id_lists("keep vendor ids (see [A](b#c)) and more").is_empty());
    assert!(vendor_id_lists("").is_empty());
}

#[test]
fn the_items_of_a_vendor_id_list_drop_the_plugins_and_the_ands() {
    assert_eq!(
        list_items(GOOD_LIST),
        vec![
            "SentinelOne",
            "CrowdStrike",
            "Sysdig",
            "Bitdefender",
            "Graylog",
            "Exabeam",
            "Google SecOps",
            "Datadog"
        ]
    );
    assert_eq!(list_items("A and B"), vec!["A", "B"]);
    assert_eq!(list_items("A, and platform plugins"), vec!["A"]);
    assert!(list_items("").is_empty());
}

#[test]
fn every_registry_platform_has_prose_names() {
    for p in PLATFORMS {
        assert!(!prose_names(p.id).is_empty(), "{}", p.id);
        for name in prose_names(p.id) {
            assert_eq!(platform_named(name), Some(p.id), "{name}");
        }
    }
}

/// The platforms of `rows` that refuse a pull-request create: those that keep
/// a vendor id (an [`ExternalId`] other than [`ExternalId::None`]) and do not
/// adopt a rule by its opentide marker, so a staging run cannot find again a
/// rule it created and refuses the create (`deployment_state_unpersisted`).
fn refusing_pull_request_creates(rows: &[Platform]) -> Vec<&'static str> {
    rows.iter()
        .filter(|p| p.external_id != ExternalId::None && !p.adopts_by_marker)
        .map(|p| p.id)
        .collect()
}

/// What is wrong with each name-keyed state in `states` (its switch and
/// whether it adopts by name) against `pending`, the exceptions: one that does
/// not adopt refuses a pull-request create (`deployment_state_unpersisted`)
/// unless it is an exception, and an exception that adopts already, or names
/// no state, is stale.
fn name_keyed_refusals(states: &[(&str, bool)], pending: &[(&str, &str)]) -> Vec<String> {
    let excepted = |name: &str| pending.iter().any(|(pending, _)| *pending == name);
    let missing = states
        .iter()
        .filter(|(name, adopts)| !adopts && !excepted(name))
        .map(|(name, _)| {
            format!(
                "`{name}` is false: not adopted by name, so a pull request's staging deploy refuses its creates (#4229)"
            )
        });
    let stale = pending.iter().filter_map(|(name, issue)| {
        match states.iter().find(|(state, _)| state == name) {
            Some((_, true)) => Some(format!(
                "`{name}` adopts by name now: delete its exception ({issue})"
            )),
            Some((_, false)) => None,
            None => Some(format!(
                "`{name}` is an exception ({issue}) but names no name-keyed state: delete its entry"
            )),
        }
    });
    missing.chain(stale).collect()
}

#[test]
fn every_platform_deploys_to_staging_from_a_pull_request() {
    // #4229: every platform creates, updates, disables and deletes on a
    // staging tenant from a pull or merge request, as from the production job.
    let wrong: Vec<String> = refusing_pull_request_creates(PLATFORMS)
        .into_iter()
        .map(|id| {
            format!(
                "`{id}` keeps vendor ids but does not adopt by marker (`adopts_by_marker: false`), so a pull request's staging deploy refuses its creates: every platform stages from pull requests (#4229; specifications' deployment-state, Pull-request staging)"
            )
        })
        .chain(name_keyed_refusals(
            &[
                // Sysdig's Falco macros and lists.
                (
                    "SYSDIG_FALCO_ADOPTS_BY_NAME",
                    opentide_schema::platforms::SYSDIG_FALCO_ADOPTS_BY_NAME,
                ),
                // Splunk's search macros.
                (
                    "SPLUNK_MACROS_ADOPTS_BY_NAME",
                    opentide_schema::platforms::SPLUNK_MACROS_ADOPTS_BY_NAME,
                ),
            ],
            // Every name-keyed state adopts by name (#4383): no exception. An
            // exception is a switch's name with the issue that turns it on.
            &[],
        ))
        .collect();
    assert!(
        wrong.is_empty(),
        "a platform of the registry (crates/opentide-schema/src/platforms.rs) cannot stage from a pull request:\n  {}",
        wrong.join("\n  ")
    );
}

#[test]
fn a_platform_refuses_pull_request_creates_only_when_it_keeps_ids_and_does_not_adopt() {
    let base = PLATFORMS[0];
    let row = |id, external_id, adopts_by_marker| Platform {
        id,
        external_id,
        adopts_by_marker,
        ..base
    };
    let rows = [
        row("derived", ExternalId::None, false),
        row("derived_adopting", ExternalId::None, true),
        row("int_refusing", ExternalId::Int, false),
        row("int_adopting", ExternalId::Int, true),
        row("text_refusing", ExternalId::Text { pattern: None }, false),
        row("text_adopting", ExternalId::Text { pattern: None }, true),
    ];
    assert_eq!(
        refusing_pull_request_creates(&rows),
        vec!["int_refusing", "text_refusing"]
    );
    assert!(refusing_pull_request_creates(&[]).is_empty());
}

#[test]
fn a_name_keyed_state_refuses_pull_request_creates_only_when_it_does_not_adopt() {
    assert!(name_keyed_refusals(&[("A", true), ("B", true)], &[]).is_empty());
    assert!(name_keyed_refusals(&[("A", true), ("B", false)], &[("B", "#1")]).is_empty());
    assert!(name_keyed_refusals(&[], &[]).is_empty());
    assert_eq!(
        name_keyed_refusals(&[("A", true), ("B", false)], &[]),
        vec![
            "`B` is false: not adopted by name, so a pull request's staging deploy refuses its creates (#4229)"
                .to_owned()
        ]
    );
    let stale = name_keyed_refusals(&[("A", true)], &[("A", "#1")]);
    assert_eq!(stale.len(), 1);
    assert!(stale[0].starts_with("`A` adopts by name now"), "{stale:?}");
    let unknown = name_keyed_refusals(&[("A", true)], &[("Z", "#2")]);
    assert_eq!(unknown.len(), 1);
    assert!(unknown[0].starts_with("`Z` is an exception"), "{unknown:?}");
}

/// What is wrong with `deploying` (each built-in platform that deploys, and
/// whether its connector retires staging copies) against `pending`, the
/// exceptions: a platform that does not retire and is not an exception, and an
/// exception that retires already or names no such platform.
fn staging_retire_gaps(deploying: &[(&str, bool)], pending: &[(&str, &str)]) -> Vec<String> {
    let excepted = |id: &str| pending.iter().any(|(pending, _)| *pending == id);
    let missing = deploying
        .iter()
        .filter(|(id, retires)| !retires && !excepted(id))
        .map(|(id, _)| {
            format!(
                "`{id}` deploys, but its connector does not retire a closed pull request's staging copy (`Deployer::retires_staged` is false): `opentide deploy retire-staging` keeps its copies (#4229; specifications' deployment-state, Pull-request staging)"
            )
        });
    let stale = pending.iter().filter_map(|(id, why)| {
        match deploying.iter().find(|(platform, _)| platform == id) {
            Some((_, true)) => Some(format!(
                "`{id}` retires its staging copies now: delete its exception ({why})"
            )),
            Some((_, false)) => None,
            None => Some(format!(
                "`{id}` is an exception ({why}) but is not a built-in platform that deploys: delete its entry"
            )),
        }
    });
    missing.chain(stale).collect()
}

#[test]
fn every_platform_retires_its_staging_copies() {
    // #4229: every platform that stages from a pull request also deletes the
    // copy when the change closes without merging. The
    // connectors are read with an empty environment, as no tenant is opened.
    let registry = opentide_connectors::builtin_with(
        &opentide_connectors::Environment::from_pairs(Vec::<(String, String)>::new()),
    );
    let deploying: Vec<(&str, bool)> = PLATFORMS
        .iter()
        .filter(|p| p.deploys)
        .map(|p| {
            let retires = registry
                .get(p.id)
                .and_then(|platform| platform.deployer())
                .is_some_and(|deployer| deployer.retires_staged());
            (p.id, retires)
        })
        .collect();
    // Every built-in platform retires (#4423, #4434): no exception. An
    // exception is a platform id with the issue that adds its retire, and the
    // test fails once that platform retires.
    let wrong = staging_retire_gaps(&deploying, &[]);
    assert!(
        wrong.is_empty(),
        "a platform of the registry (crates/opentide-schema/src/platforms.rs) cannot retire its pull-request staging copies:\n  {}",
        wrong.join("\n  ")
    );
}

#[test]
fn a_staging_retire_gap_is_a_deploying_platform_that_does_not_retire_and_is_not_excepted() {
    assert!(staging_retire_gaps(&[("a", true), ("b", false)], &[("b", "#1")]).is_empty());
    assert!(staging_retire_gaps(&[], &[]).is_empty());
    let missing = staging_retire_gaps(&[("a", true), ("b", false)], &[]);
    assert_eq!(missing.len(), 1);
    assert!(missing[0].starts_with("`b` deploys, but"), "{missing:?}");
    let stale = staging_retire_gaps(&[("a", true)], &[("a", "#1")]);
    assert_eq!(stale.len(), 1);
    assert!(
        stale[0].starts_with("`a` retires its staging copies now"),
        "{stale:?}"
    );
    let unknown = staging_retire_gaps(&[("a", true)], &[("z", "#2")]);
    assert_eq!(unknown.len(), 1);
    assert!(unknown[0].starts_with("`z` is an exception"), "{unknown:?}");
}
