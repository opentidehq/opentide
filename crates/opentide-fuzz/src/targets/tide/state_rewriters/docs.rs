//! `docs` (#2776): what generates text for people to read, and must write a
//! rule's words as words.
//!
//! The input is `<mode byte><rest>`; the mode (the byte modulo 7) says what
//! the rest is:
//!
//! | mode | the rest | what runs |
//! |------|----------|-----------|
//! | 0 | `<options byte><markdown>` | `markdown::to_text`, in each of its four options |
//! | 1 | `<language byte><text>` | the engine's tokens through `tokens_to_html` |
//! | 2 | `<text>` and bytes that cut it into tokens | `tokens_to_html` on tokens of any shape |
//! | 3 | a text | the Markdown helpers of the pages: `markdown_text`, `table_cell`, `code_span`, `inline_code` |
//! | 4 | bytes a generator turns into a diagram | `mermaid::render` and `legend`, in each dialect |
//! | 5 | `<flavour byte>` and bytes a generator turns into the objects' names | every page, index page and export of a workspace |
//! | 6 | `<flavour byte>` and the names, `\0`-separated: rule, author, organisation, threat, actor, objective, signal | the same, for names written by hand |
//!
//! What each checks: the HTML of tokens is the source, escaped, in spans of a
//! class and nothing else; the helpers' Markdown reads as text and code, never
//! as a link, an image or HTML, and in a cell or a code span as the one it
//! is; a diagram has as many lines whatever its labels say; a page does
//! not turn a name into markup, and an export is JSON.

use arbitrary::Unstructured;
use opentide_analysis::{AnalyzeRequest, LanguageId, MemoryWorkspace};
use opentide_compile::generate::docs::catalog::{Catalog, Scope};
use opentide_compile::generate::docs::facts::Environment as DeploymentFacts;
use opentide_compile::generate::docs::mermaid::{
    Diagram, Dialect, Lane, Link, LinkStyle, Node, NodeKind, legend, render,
};
use opentide_compile::generate::docs::render::Pages;
use opentide_compile::generate::docs::text::{code_span, inline_code, markdown_text, table_cell};
use opentide_compile::generate::docs::vocab::Vocab;
use opentide_compile::generate::docs::{FlavorHints, Settings, index_pages, pages};
use opentide_compile::generate::exports;
use opentide_compile::strategy::Statuses;
use opentide_core::markdown::{self, Lines, Links};
use opentide_core::{ByteSpan, Position, Range};
use opentide_highlight::{HighlightToken, tokens_to_html};
use opentide_schema::vocab::Vocabularies;
use opentide_workspace::fs::{FileSystem, MemoryFs};
use opentide_workspace::{Options as WorkspaceOptions, RootOptions, Workspace};
use pulldown_cmark::{CodeBlockKind, Event, Options as CmarkOptions, Parser, Tag, TagEnd};

use crate::input::text;

/// The most a text of an input may be: more only slows a run.
const MAX_TEXT: usize = 8 * 1024;

pub(super) fn docs(u: &mut Unstructured<'_>) -> arbitrary::Result<()> {
    docs_mode(u).map(|_| ())
}

/// `docs`, saying which check its mode byte (modulo 7) ran.
fn docs_mode(u: &mut Unstructured<'_>) -> arbitrary::Result<&'static str> {
    Ok(match u.arbitrary::<u8>()? % 7 {
        0 => {
            let options = u.arbitrary::<u8>()?;
            to_text(text(u), options);
            "to_text"
        }
        1 => {
            let language = u.arbitrary::<u8>()?;
            engine_html(text(u), language);
            "engine_html"
        }
        2 => {
            let source = u.arbitrary::<String>()?;
            made_up_html(&source, u)?;
            "made_up_html"
        }
        3 => {
            helpers(text(u));
            "helpers"
        }
        4 => {
            diagram(u)?;
            "diagram"
        }
        5 => {
            pages_and_exports(u)?;
            "pages_and_exports"
        }
        _ => {
            named_pages(u)?;
            "named_pages"
        }
    })
}

// ---- markdown::to_text ----

/// `to_text` under each way of reading links and lines. Joined lines are
/// one line a block. Returns how many joined-line checks ran.
fn to_text(source: &str, options: u8) -> usize {
    if source.len() > MAX_TEXT {
        return 0;
    }
    let mut checked = 0;
    for links in [Links::Text, Links::TextAndUrl] {
        for lines in [Lines::Keep, Lines::Join] {
            let out = markdown::to_text(source, markdown::Options { links, lines });
            if lines == Lines::Join && options & 1 == 0 {
                checked += 1;
                assert!(
                    !out.replace("\n\n", "").contains('\n'),
                    "joined lines: a block of {out:?} has a line break, from {source:?}"
                );
            }
        }
    }
    checked
}

// ---- tokens_to_html ----

/// The languages of `engine_html`.
const LANGUAGES: &[LanguageId] = &[
    LanguageId::Kql,
    LanguageId::Spl,
    LanguageId::Esql,
    LanguageId::Eql,
    LanguageId::Cql,
    LanguageId::Falco,
    LanguageId::Yara,
    LanguageId::Yaral,
    LanguageId::Datadog,
    LanguageId::Exabeam,
    LanguageId::Lucene,
    LanguageId::Kuery,
    LanguageId::TideYaml,
];

/// The language a `pick` byte names.
fn language_of(pick: u8) -> LanguageId {
    LANGUAGES[usize::from(pick) % LANGUAGES.len()]
}

/// The engine's tokens of `source`, as HTML. Returns whether it ran (a source over the
/// limit is left).
fn engine_html(source: &str, pick: u8) -> bool {
    if source.len() > MAX_TEXT {
        return false;
    }
    let language = language_of(pick);
    let path = "/w/fuzz.query";
    let host = MemoryWorkspace {
        files: vec![(path.to_owned(), source.to_owned())],
    };
    let response = opentide_analysis::analyze(
        &host,
        AnalyzeRequest {
            uri: path.to_owned(),
            language,
            text: source.to_owned(),
        },
    );
    is_the_source(source, &tokens_to_html(source, &response.tokens));
    true
}

/// Tokens cut from `source` anywhere on its characters, in any order and
/// overlapping, with the captures the highlighter names.
fn made_up_html(source: &str, u: &mut Unstructured<'_>) -> arbitrary::Result<()> {
    if source.len() > MAX_TEXT {
        return Ok(());
    }
    const CAPTURES: &[&str] = &[
        "keyword",
        "string",
        "function.builtin",
        "punctuation.bracket",
    ];
    let boundaries: Vec<usize> = source
        .char_indices()
        .map(|(at, _)| at)
        .chain(std::iter::once(source.len()))
        .collect();
    let mut tokens = Vec::new();
    for _ in 0..u.int_in_range(0..=12)? {
        let a = *u.choose(&boundaries)?;
        let b = *u.choose(&boundaries)?;
        // A token starts before it ends, as every engine's does.
        let (start, end) = (a.min(b), a.max(b));
        tokens.push(HighlightToken {
            span: ByteSpan { start, end },
            range: Range::new(Position::default(), Position::default()),
            capture: (*u.choose(CAPTURES)?).to_owned(),
            token_type: 0,
        });
    }
    is_the_source(source, &tokens_to_html(source, &tokens));
    Ok(())
}

/// `html` is `source`: after the style, only `<span class="…">` and
/// `</span>` are markup, and the text between them, with `&amp;`, `&lt;` and
/// `&gt;` read, is the source, each byte once.
fn is_the_source(source: &str, html: &str) {
    let Some((_, body)) = html.split_once("</style><pre>") else {
        panic!("the page has no <pre>: {html:?}");
    };
    let Some(body) = body.strip_suffix("</pre>") else {
        panic!("the page does not end in </pre>");
    };
    let mut got = String::with_capacity(source.len());
    let mut open = false;
    let mut rest = body;
    while let Some(c) = rest.chars().next() {
        if let Some(after) = rest.strip_prefix("<span class=\"") {
            let Some((class, after)) = after.split_once("\">") else {
                panic!("a span with no end of tag in {html:?}");
            };
            assert!(
                !open
                    && class
                        .chars()
                        .all(|c| c.is_ascii_alphanumeric() || c == '-' || c == '_'),
                "a span of class {class:?} (open: {open}) for {source:?}"
            );
            open = true;
            rest = after;
        } else if let Some(after) = rest.strip_prefix("</span>") {
            assert!(open, "a span that was not open");
            open = false;
            rest = after;
        } else if let Some(after) = rest.strip_prefix("&amp;") {
            got.push('&');
            rest = after;
        } else if let Some(after) = rest.strip_prefix("&lt;") {
            got.push('<');
            rest = after;
        } else if let Some(after) = rest.strip_prefix("&gt;") {
            got.push('>');
            rest = after;
        } else {
            assert!(
                !matches!(c, '<' | '>' | '&'),
                "unescaped {c:?} in the page for {source:?}: {rest:?}"
            );
            got.push(c);
            rest = rest.get(c.len_utf8()..).unwrap_or_default();
        }
    }
    assert!(!open, "a span left open");
    assert_eq!(got, source, "the page's text is not the source");
}

// ---- The helpers of the pages ----

/// What Markdown reads of `markdown`: no event but these.
/// `page` without the Mermaid of Azure DevOps' `::: mermaid` containers,
/// which its wiki draws and no Markdown reads. A label that ends one early
/// leaves the rest of it in the page, as a reader sees it.
pub(super) fn without_containers(page: &str) -> String {
    let mut out = String::with_capacity(page.len());
    let mut inside = false;
    for line in page.split_inclusive('\n') {
        let bare = line.trim_end_matches(['\r', '\n']);
        if !inside && bare == "::: mermaid" {
            inside = true;
        } else if inside && bare == ":::" {
            inside = false;
        } else if !inside {
            out.push_str(line);
        }
    }
    out
}

pub(super) fn events(markdown: &str) -> Vec<Event<'_>> {
    // GitLab's pages open with a YAML front matter: a metadata block, not text.
    let options = CmarkOptions::ENABLE_TABLES
        | CmarkOptions::ENABLE_STRIKETHROUGH
        | CmarkOptions::ENABLE_YAML_STYLE_METADATA_BLOCKS;
    Parser::new_ext(markdown, options).collect()
}

/// Whether an event is a link, an image or HTML.
fn is_markup(event: &Event<'_>) -> bool {
    matches!(
        event,
        Event::Html(_)
            | Event::InlineHtml(_)
            | Event::Start(Tag::Link { .. } | Tag::Image { .. } | Tag::HtmlBlock)
    )
}

/// The page helpers on `text`. Returns whether they ran (a text over the limit is left).
fn helpers(text: &str) -> bool {
    if text.len() > MAX_TEXT {
        return false;
    }
    // A name written as Markdown is text: no link, no image, no HTML.
    let name = markdown_text(text);
    if let Some(markup) = events(&name).iter().find(|event| is_markup(event)) {
        panic!("markdown_text({text:?}) = {name:?} reads as {markup:?}");
    }
    // A cell is one cell of one row, however its text is written.
    for cell in [table_cell(text), table_cell(&name)] {
        let page = format!("| a |\n|---|\n| {cell} |\n");
        // The body's rows and their cells: the header is the page's own.
        assert_eq!(
            body_rows_and_cells(&page),
            (1, 1),
            "{cell:?} (of {text:?}) is not one cell of one row"
        );
    }
    // A code span is one code span, and holds the text it was given.
    for span in [code_span(text), inline_code(text)] {
        if span.is_empty() {
            continue;
        }
        if let Some(problem) = code_span_problem(&span, text) {
            panic!("{problem}");
        }
    }
    true
}

/// The body rows of `page`'s tables and the cells in them (the header is the page's own).
fn body_rows_and_cells(page: &str) -> (usize, usize) {
    let (mut rows, mut cells, mut in_row) = (0, 0, false);
    for event in events(page) {
        match event {
            Event::Start(Tag::TableRow) => {
                rows += 1;
                in_row = true;
            }
            Event::End(TagEnd::TableRow) => in_row = false,
            Event::Start(Tag::TableCell) if in_row => cells += 1,
            _ => {}
        }
    }
    (rows, cells)
}

/// What is wrong with `span` as the code span of `text`, if anything: it is
/// not one code span, or it reads as markup around one.
fn code_span_problem(span: &str, text: &str) -> Option<String> {
    let read = events(span);
    let codes = read
        .iter()
        .filter(|event| matches!(event, Event::Code(_)))
        .count();
    if codes != 1 {
        return Some(format!(
            "{span:?} (of {text:?}) is not one code span: {read:?}"
        ));
    }
    let blocks = read.iter().any(|event| {
        matches!(
            event,
            Event::Start(Tag::CodeBlock(
                CodeBlockKind::Fenced(_) | CodeBlockKind::Indented
            ))
        )
    });
    (read.iter().any(is_markup) || blocks)
        .then(|| format!("{span:?} (of {text:?}) reads as markup: {read:?}"))
}

// ---- Mermaid ----

const KINDS: [NodeKind; 3] = [NodeKind::Threat, NodeKind::Rule, NodeKind::Phase];

/// The word a build puts in a place: `drawn` itself, or, in the plain copy,
/// `x` and the number of the first place that had these words (`seen` holds
/// the words in order); blank words stay as they are.
fn plain_word(seen: &mut Vec<String>, drawn: String, plain: bool) -> String {
    if !plain || !drawn.chars().any(|c| !c.is_whitespace()) {
        return drawn;
    }
    let at = seen
        .iter()
        .position(|known| *known == drawn)
        .unwrap_or_else(|| {
            seen.push(drawn);
            seen.len() - 1
        });
    format!("x{at}")
}

/// A diagram from the bytes: nodes, links and lanes with the texts in `words`
/// (a node's label and caption, a link's label, a lane's title, the diagram's
/// title and description); `plain` has "x" in each place.
fn build(u: &mut Unstructured<'_>, plain: bool) -> arbitrary::Result<Diagram> {
    // The plain copy keeps what is empty or blank empty or blank (a
    // description, a caption, a link label are left out when they are), and
    // the same words the same and different words different (a link is drawn
    // once): only the words change.
    let mut seen: Vec<String> = Vec::new();
    let mut words = |u: &mut Unstructured<'_>| -> arbitrary::Result<String> {
        let drawn: String = u.arbitrary()?;
        let drawn: String = drawn.chars().take(40).collect();
        Ok(plain_word(&mut seen, drawn, plain))
    };
    let mut diagram = Diagram::new(&words(u)?, &words(u)?);
    let count = u.int_in_range(0..=5)?;
    for i in 0..count {
        let key = format!("k{i}");
        let mut node = Node::new(&key, &words(u)?, *u.choose(&KINDS)?).focused(u.ratio(1, 4)?);
        node.caption = if u.ratio(1, 2)? {
            words(u)?
        } else {
            String::new()
        };
        node.gap = u.ratio(1, 6)?;
        diagram.add_node(node);
    }
    for _ in 0..u.int_in_range(0..=6)? {
        let mut link = Link::new(
            &format!("k{}", u.int_in_range(0..=count)?),
            &format!("k{}", u.int_in_range(0..=count)?),
        );
        link.label = if u.ratio(1, 2)? {
            words(u)?
        } else {
            String::new()
        };
        link.style = *u.choose(&LinkStyle::ALL)?;
        link.bidirectional = u.ratio(1, 4)?;
        diagram.add_link(link);
    }
    for _ in 0..u.int_in_range(0..=2)? {
        let members: Vec<String> = (0..count)
            .filter(|_| u.ratio(1, 2).unwrap_or(false))
            .map(|i| format!("k{i}"))
            .collect();
        diagram.lanes.push(Lane::new(&words(u)?, members));
    }
    Ok(diagram)
}

/// A diagram has as many lines, in each dialect, whatever its texts say: a
/// label is a label, never a statement of its own.
fn diagram(u: &mut Unstructured<'_>) -> arbitrary::Result<()> {
    DIAGRAMS.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    // The same bytes drive both builds: the structure is the same, only the
    // words differ.
    let mut first = Unstructured::new(u.peek_bytes(u.len()).unwrap_or_default());
    let mut second = Unstructured::new(u.peek_bytes(u.len()).unwrap_or_default());
    let (Ok(said), Ok(plain)) = (build(&mut first, false), build(&mut second, true)) else {
        return Ok(());
    };
    for dialect in [Dialect::FULL, Dialect::COMMONMARK, Dialect::AZURE_DEVOPS] {
        for (name, a, b) in [
            ("render", render(&said, dialect), render(&plain, dialect)),
            ("legend", legend(&said, dialect), legend(&plain, dialect)),
        ] {
            assert_eq!(
                a.lines().count(),
                b.lines().count(),
                "the {name} of {said:?} has the lines of its words:\n{a}\n---\n{b}"
            );
        }
    }
    Ok(())
}

/// How many times `diagram` ran in this process.
static DIAGRAMS: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);

// ---- Pages and exports ----

/// What a name is drawn from: text that is markup when it is read as
/// Markdown or HTML. Each holds the nonce `zq9`.
const ATTACKS: &[&str] = &[
    "<script>zq9</script>",
    "<img src=x onerror=zq9>",
    "[a](javascript:zq9)",
    "![i](http://zq9.example/x.png)",
    "<!-- zq9 -->",
    "[zq9]: http://zq9.example",
    "<http://zq9.example>",
    "<b>zq9</b>",
    "`zq9`",
    "`\n\n<img src=x onerror=zq9>`",
    "| zq9 | zq9 |",
    "\n# zq9\n",
    "***zq9***",
    "<a href=\"javascript:zq9\">x</a>",
    "x\n:::\n<img src=x onerror=zq9>",
    "x\n```\n<img src=x onerror=zq9>",
    "plain zq9",
    "<br>",
    "x\n::: mermaid\n<img src=x onerror=zq9>",
    "x\n- item zq9",
    "x\n1. item zq9",
    "x\n> quote zq9",
    "x\n\n    code zq9",
    "*em zq9*",
    "_em zq9_",
    "~~gone zq9~~",
    "x\n---",
];

/// An attack, or a string from the bytes, or both.
fn name(u: &mut Unstructured<'_>) -> arbitrary::Result<String> {
    let mut name = String::new();
    for _ in 0..u.int_in_range(1..=2)? {
        if u.ratio(3, 4)? {
            name.push_str(u.choose(ATTACKS)?);
        } else {
            let drawn: String = u.arbitrary()?;
            name.extend(drawn.chars().take(16));
        }
    }
    Ok(name)
}

/// `text` as a YAML double-quoted scalar.
fn quoted(text: &str) -> String {
    serde_json::to_string(text).unwrap_or_else(|_| "\"x\"".to_owned())
}

const RULE: &str = "name: @RULE@
metadata:
  uuid: 00000000-0000-4000-8000-000000000001
  schema: rule::1.1
  version: 1
  created: 2026-01-01
  modified: 2026-01-02
  tlp: clear
  author: @AUTHOR@
  organisation:
    uuid: 00000000-0000-4000-8000-0000000000aa
    name: @ORG@
description: A rule.
status: STAGING
severity: High
techniques: [T1059]
detection_model: 00000000-0000-4000-8000-000000000003
configurations:
  sentinel:
    enabled: true
    name: A rule
    status: STAGING
    query: |
      SecurityEvent
      | take 1
    scheduling:
      frequency: PT1H
      lookback: PT2H
    alert:
      title: A rule
      suppression: false
    grouping:
      event: SingleAlert
      alert:
        enabled: false
";

const THREAT: &str = "name: @THREAT@
criticality: High
metadata:
  uuid: 00000000-0000-4000-8000-000000000002
  schema: threat::1.0
  version: 1
  created: 2026-01-01
  modified: 2026-01-02
  tlp: clear
threat:
  description: A threat.
  severity: High
  impact: [Data Breach]
  leverage: [High]
  viability: High
  terrain: Endpoints.
  surface: [OS::Windows::Desktop]
  mitre_attack: [T1059]
  actors:
    - name: @ACTOR@
      sighting: Seen.
  killchain: Exploitation
";

const OBJECTIVE: &str = "name: @OBJECTIVE@
metadata:
  uuid: 00000000-0000-4000-8000-000000000003
  schema: objective::1.0
  version: 1
  created: 2026-01-01
  modified: 2026-01-02
  tlp: clear
objective:
  priority: High
  type: Threat
  description: An objective.
  composition:
    strategy: synergetic
    description: Composed.
  signals:
    - name: @SIGNAL@
      uuid: 00000000-0000-4000-8000-000000000098
      description: A signal.
      severity: Medium
      methodology: analytics
      entities: [Host::Process]
      data:
        availability: Complete
        requirements: logs
        logsources: [Windows Security]
  investment: Medium
  threats: [00000000-0000-4000-8000-000000000002]
  mitre_attack: [T1059]
";

/// The names the generated objects carry.
pub(super) struct Names {
    rule: String,
    author: String,
    org: String,
    threat: String,
    actor: String,
    objective: String,
    signal: String,
}

impl Names {
    fn draw(u: &mut Unstructured<'_>) -> arbitrary::Result<Self> {
        Ok(Self {
            rule: name(u)?,
            author: name(u)?,
            org: name(u)?,
            threat: name(u)?,
            actor: name(u)?,
            objective: name(u)?,
            signal: name(u)?,
        })
    }

    /// Plain names that nothing reads as markup.
    pub(super) fn plain() -> Self {
        let plain = || "Plain name".to_owned();
        Self {
            rule: plain(),
            author: plain(),
            org: plain(),
            threat: plain(),
            actor: plain(),
            objective: plain(),
            signal: plain(),
        }
    }
}

/// The workspace in memory: the template platforms enabled, a rule, a threat
/// and an objective with `names`.
fn workspace(names: &Names) -> Option<(std::sync::Arc<MemoryFs>, Workspace)> {
    use std::path::PathBuf;
    use std::sync::Arc;
    let fs = Arc::new(MemoryFs::new());
    fs.create_dir("/ws/.opentide/configurations/platforms");
    for platform in super::super::semantic_platforms() {
        fs.write(
            format!("/ws/.opentide/configurations/platforms/{platform}.toml"),
            "[platform]\nenabled = true\n",
        );
    }
    let fill = |template: &str| -> String {
        template
            .replace("@RULE@", &quoted(&names.rule))
            .replace("@AUTHOR@", &quoted(&names.author))
            .replace("@ORG@", &quoted(&names.org))
            .replace("@THREAT@", &quoted(&names.threat))
            .replace("@ACTOR@", &quoted(&names.actor))
            .replace("@OBJECTIVE@", &quoted(&names.objective))
            .replace("@SIGNAL@", &quoted(&names.signal))
    };
    fs.write("/ws/objects/rules/fuzz.yaml", fill(RULE));
    fs.write("/ws/objects/threats/fuzz.yaml", fill(THREAT));
    fs.write("/ws/objects/objectives/fuzz.yaml", fill(OBJECTIVE));
    let workspace = Workspace::open(
        fs.clone() as Arc<dyn FileSystem>,
        WorkspaceOptions {
            roots: RootOptions {
                repo: Some(PathBuf::from("/ws")),
                cwd: PathBuf::from("/ws"),
                ..RootOptions::default()
            },
        },
    )
    .ok()?;
    Some((fs, workspace))
}

/// Every page, index page and export of the workspace of `names`, in the
/// flavour `flavor`: each page reads without markup that a name made, and
/// each export is JSON. `None` when the workspace does not render.
/// What a render wrote: the pages by path, and the exports that failed.
#[derive(Default)]
pub(super) struct Rendered {
    pub(super) pages: Vec<(String, String)>,
    pub(super) export_errors: Vec<String>,
}

pub(super) fn render_all(names: &Names, flavor: &str) -> Result<Rendered, String> {
    let (fs, workspace) = workspace(names).ok_or("the workspace does not open")?;
    let resolved = &workspace.configuration().resolved;
    let settings = Settings::resolve(
        resolved,
        workspace.root(),
        None,
        Some(flavor),
        &FlavorHints::default(),
    )
    .map_err(|error| error.detail)?;
    let catalog = Catalog::build(workspace.index(), Statuses::from_resolved(resolved))
        .map_err(|error| error.detail)?;
    let vocabularies = Vocabularies::bundled();
    let config = opentide_compile::config::Config::from_resolved(resolved)
        .map_err(|error| format!("{error:?}"))?;
    let enabled = opentide_compile::plan::enabled(&config);
    let deployment = DeploymentFacts::read(
        &config,
        &enabled,
        &*fs,
        workspace.root(),
        catalog.rules.iter().map(|record| record.uuid.as_str()),
    );
    let all = Pages {
        catalog: &catalog,
        settings: &settings,
        vocab: Vocab::new(&vocabularies),
        deployment: &deployment,
    };
    let (mut outputs, _) = pages(&all, &Scope::ALL, None).map_err(|error| error.detail)?;
    outputs.extend(index_pages(&all).map_err(|error| error.detail)?);
    let written: Vec<(String, String)> = outputs
        .into_iter()
        .map(|output| {
            (
                crate::slashes(&output.path.display().to_string()),
                String::from_utf8_lossy(&output.bytes).into_owned(),
            )
        })
        .collect();
    let export_settings = exports::Settings::new(workspace.configuration(), workspace.root());
    let mut export_errors = Vec::new();
    for target in exports::Target::ALL {
        match exports::export(target, workspace.index(), &export_settings, &vocabularies) {
            Ok(output) => assert!(
                serde_json::from_slice::<serde_json::Value>(&output.bytes).is_ok(),
                "the {} export is not JSON: {}",
                target.name(),
                String::from_utf8_lossy(&output.bytes)
            ),
            Err(error) => export_errors.push(format!("{}: {}", target.name(), error.detail)),
        }
    }
    Ok(Rendered {
        pages: written,
        export_errors,
    })
}

/// A page reads as the page of plain names does, in what a name can add
/// (`page_structure::problems`): no block, no emphasis, no HTML, no link
/// elsewhere, no container, no table row of another width.
fn no_markup_from_a_name(flavor: &str, path: &str, page: &str, names: &Names, complete: bool) {
    let problems = super::page_structure::problems(flavor, path, page, complete);
    if problems.is_empty() {
        return;
    }
    let all = [
        &names.rule,
        &names.author,
        &names.org,
        &names.threat,
        &names.actor,
        &names.objective,
        &names.signal,
    ];
    let message = format!(
        "{path}: a name changed the page: {}\nnames: {all:?}\n{page}",
        problems
            .iter()
            .map(|problem| problem.text.as_str())
            .collect::<Vec<_>>()
            .join("; "),
    );
    panic!("{message}");
}

pub(super) const FLAVORS: [&str; 4] = ["github", "gitlab", "azure-devops", "generic"];

fn pages_and_exports(u: &mut Unstructured<'_>) -> arbitrary::Result<()> {
    let flavor = FLAVORS[usize::from(u.arbitrary::<u8>()?) % FLAVORS.len()];
    let names = Names::draw(u)?;
    check_pages(&names, flavor);
    Ok(())
}

/// The names of the objects as written: `\0`-separated, a missing one plain.
fn named_pages(u: &mut Unstructured<'_>) -> arbitrary::Result<()> {
    let flavor = FLAVORS[usize::from(u.arbitrary::<u8>()?) % FLAVORS.len()];
    let mut given = text(u).split('\0').map(str::to_owned);
    let mut next = || given.next().unwrap_or_else(|| "Plain name".to_owned());
    let names = Names {
        rule: next(),
        author: next(),
        org: next(),
        threat: next(),
        actor: next(),
        objective: next(),
        signal: next(),
    };
    check_pages(&names, flavor);
    Ok(())
}

fn check_pages(names: &Names, flavor: &str) {
    use std::sync::atomic::Ordering::Relaxed;
    let result = render_all(names, flavor);
    let (rendered, skipped) = match &result {
        Ok(_) => tally(true, RENDERED.fetch_add(1, Relaxed), SKIPPED.load(Relaxed)),
        Err(_) => tally(false, RENDERED.load(Relaxed), SKIPPED.fetch_add(1, Relaxed)),
    };
    // A name that does not make a workspace is not a fault, but a target
    // that skips most of them checks little: the count is said at each power
    // of two of the workspaces tried.
    if say_counts(rendered, skipped) {
        eprintln!(
            "docs: {rendered} of {} workspaces rendered, {skipped} skipped",
            rendered + skipped
        );
    }
    match result {
        Ok(rendered) => {
            let written = &rendered.pages;
            if first_export_failure(&rendered.export_errors, &EXPORT_ERRORS) {
                eprintln!(
                    "docs: an export failed: {}",
                    rendered.export_errors.join("; ")
                );
            }
            let paths: Vec<&str> = written.iter().map(|(path, _)| path.as_str()).collect();
            let complete = super::page_structure::complete(flavor, &paths);
            for (path, page) in written {
                no_markup_from_a_name(flavor, path, page, names, complete);
            }
        }
        Err(why) => {
            if first_skip(skipped) {
                eprintln!("docs: a workspace that does not render is skipped: {why}");
            }
        }
    }
}

/// The counts of rendered and skipped workspaces after one more, given those
/// before it.
fn tally(rendered_ok: bool, rendered: usize, skipped: usize) -> (usize, usize) {
    if rendered_ok {
        (rendered + 1, skipped)
    } else {
        (rendered, skipped + 1)
    }
}

/// Whether the counts are said: at each power of two of the workspaces
/// tried, from 64.
fn say_counts(rendered: usize, skipped: usize) -> bool {
    let tried = rendered + skipped;
    tried.is_power_of_two() && tried >= 64
}

/// Whether these export failures are the first of the process (`seen` counts
/// the renders that had one): only the first is said.
fn first_export_failure(errors: &[String], seen: &std::sync::atomic::AtomicUsize) -> bool {
    !errors.is_empty() && seen.fetch_add(1, std::sync::atomic::Ordering::Relaxed) == 0
}

/// Whether `skipped` workspaces (this one included) make this the first one
/// skipped.
fn first_skip(skipped: usize) -> bool {
    skipped == 1
}

/// How many workspaces `check_pages` rendered and skipped in this process.
static RENDERED: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
/// How many renders had an export fail.
static EXPORT_ERRORS: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
static SKIPPED: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_plain_workspace_renders_its_pages() {
        let rendered = render_all(&Names::plain(), "github").unwrap_or_else(|why| panic!("{why}"));
        assert_eq!(
            rendered.export_errors,
            Vec::<String>::new(),
            "the exports of plain names"
        );
        let written = rendered.pages;
        assert!(
            written.iter().any(|(path, _)| path.contains("rules/")),
            "{:?}",
            written.iter().map(|(path, _)| path).collect::<Vec<_>>()
        );
        assert!(
            written.iter().any(|(path, _)| path.contains("threats/")),
            "{:?}",
            written.iter().map(|(path, _)| path).collect::<Vec<_>>()
        );
    }

    #[test]
    fn the_tokens_of_a_query_are_its_text() {
        engine_html("Event | where A < 1 && B > 2 // a & b", 0);
        is_the_source("a<b", "x</style><pre>a&lt;b</pre>");
    }

    #[test]
    fn a_helper_text_with_markup_is_text() {
        helpers("[a](b) <b>x</b> | y `z`");
    }

    // part A
    #[test]
    fn to_text_checks_joined_lines_only_for_even_options_and_short_sources() {
        let source = "a\nb\n\nc";
        assert_eq!(to_text(source, 0), 2);
        assert_eq!(to_text(source, 2), 2);
        assert_eq!(to_text(source, 1), 0);
        assert_eq!(to_text(source, 3), 0);
        assert_eq!(to_text(&"a".repeat(MAX_TEXT), 0), 2);
        assert_eq!(to_text(&"a".repeat(MAX_TEXT - 1), 0), 2);
        assert_eq!(to_text(&"a".repeat(MAX_TEXT + 1), 0), 0);
    }

    #[test]
    fn engine_html_runs_within_the_limit_and_a_pick_names_a_language() {
        assert!(engine_html("a", 0));
        assert!(engine_html(&"a".repeat(MAX_TEXT - 1), 0));
        assert!(engine_html(&"a".repeat(MAX_TEXT), 0));
        assert!(!engine_html(&"a".repeat(MAX_TEXT + 1), 0));
        assert_eq!(language_of(0), LanguageId::Kql);
        assert_eq!(language_of(12), LanguageId::TideYaml);
        assert_eq!(language_of(13), LanguageId::Kql);
        assert_eq!(language_of(14), LanguageId::Spl);
    }

    #[test]
    fn helpers_run_within_the_limit() {
        assert!(helpers("a"));
        assert!(helpers(&"a".repeat(MAX_TEXT - 1)));
        assert!(helpers(&"a".repeat(MAX_TEXT)));
        assert!(!helpers(&"a".repeat(MAX_TEXT + 1)));
    }

    #[test]
    #[should_panic(expected = "no <pre>")]
    fn a_page_without_a_pre_is_not_the_source() {
        is_the_source("a", "<p>a</p>");
    }

    #[test]
    #[should_panic(expected = "does not end in </pre>")]
    fn a_page_that_does_not_end_in_pre_is_not_the_source() {
        is_the_source("a", "</style><pre>a");
    }

    #[test]
    #[should_panic(expected = "unescaped")]
    fn an_unescaped_angle_is_not_the_source() {
        is_the_source("a", "</style><pre>a<b</pre>");
    }

    #[test]
    #[should_panic(expected = "left open")]
    fn a_span_left_open_is_not_the_source() {
        is_the_source("a", "</style><pre><span class=\"k\">a</pre>");
    }

    #[test]
    #[should_panic(expected = "not the source")]
    fn other_text_is_not_the_source() {
        is_the_source("a", "</style><pre>b</pre>");
    }

    #[test]
    fn a_page_of_spans_is_the_source() {
        is_the_source(
            "a<b&c>",
            "x</style><pre><span class=\"k-1\">a</span>&lt;b&amp;c&gt;</pre>",
        );
    }

    #[test]
    fn containers_are_cut_from_a_page_and_the_rest_is_kept() {
        assert_eq!(without_containers("a\n::: mermaid\nx\n:::\nb\n"), "a\nb\n");
        assert_eq!(
            without_containers("a\r\n::: mermaid\r\nx\r\n:::\r\nb"),
            "a\r\nb"
        );
        // Not inside: `:::` is text, and another opening is text only while inside.
        assert_eq!(without_containers(":::\nb\n"), ":::\nb\n");
        assert_eq!(
            without_containers("::: mermaid\n::: mermaid\n:::\nb\n"),
            "b\n"
        );
        // Inside: every line goes, a line that only starts like the end too.
        assert_eq!(without_containers("::: mermaid\nx\n:::: \ny\n"), "");
        assert_eq!(without_containers("::: mermaidx\n"), "::: mermaidx\n");
        assert_eq!(without_containers(""), "");
    }

    #[test]
    fn events_read_tables_strikethrough_and_front_matter() {
        let has = |md: &str, f: fn(&Event<'_>) -> bool| events(md).iter().any(f);
        assert!(has("| a |\n|---|\n| b |\n", |e| matches!(
            e,
            Event::Start(Tag::Table(_))
        )));
        assert!(has("~~a~~\n", |e| matches!(
            e,
            Event::Start(Tag::Strikethrough)
        )));
        assert!(has("---\na: b\n---\nc\n", |e| matches!(
            e,
            Event::Start(Tag::MetadataBlock(_))
        )));
    }

    #[test]
    fn links_images_and_html_are_markup_and_text_is_not() {
        let markup = |md: &str| events(md).iter().any(is_markup);
        assert!(markup("[a](b)"));
        assert!(markup("![a](b)"));
        assert!(markup("<b>x</b>"));
        assert!(markup("a <i>x</i>"));
        assert!(markup("<div>\nx\n</div>\n"));
        assert!(!markup("plain *text* `code`"));
    }

    #[test]
    fn body_rows_and_cells_count_the_body_of_a_table_only() {
        assert_eq!(body_rows_and_cells("| a |\n|---|\n| b |\n"), (1, 1));
        assert_eq!(
            body_rows_and_cells("| a | c |\n|---|---|\n| b | d |\n| e | f |\n"),
            (2, 4)
        );
        assert_eq!(body_rows_and_cells("plain"), (0, 0));
        // A second table with a header and no body adds neither a row nor a cell.
        assert_eq!(
            body_rows_and_cells("| a |\n|---|\n| b |\n\n| x |\n|---|\n"),
            (1, 1)
        );
    }

    #[test]
    fn a_code_span_problem_is_told() {
        assert_eq!(code_span_problem("`a`", "a"), None);
        assert!(code_span_problem("a", "a").is_some_and(|why| why.contains("not one code span")));
        assert!(
            code_span_problem("`a` `b`", "x").is_some_and(|why| why.contains("not one code span"))
        );
        // One code span, and also a link: markup alone.
        assert!(
            code_span_problem("`a` [x](y)", "x").is_some_and(|why| why.contains("reads as markup"))
        );
        // One code span, and also a code block: a block alone.
        assert!(
            code_span_problem("```\nx\n```\n\n`a`", "x")
                .is_some_and(|why| why.contains("reads as markup"))
        );
    }

    #[test]
    fn a_name_is_quoted_as_a_yaml_double_quoted_scalar() {
        assert_eq!(quoted("plain"), "\"plain\"");
        assert_eq!(quoted("a\"b\\c\nd"), "\"a\\\"b\\\\c\\nd\"");
        assert_eq!(quoted(""), "\"\"");
    }

    #[test]
    fn made_up_tokens_are_drawn_from_the_bytes_and_a_long_source_is_left() {
        let before = |data: &[u8], source: &str| {
            let mut u = Unstructured::new(data);
            made_up_html(source, &mut u).expect("enough bytes");
            data.len() - u.len()
        };
        // No token: the count byte only. Three tokens: that and two boundaries each, and a
        // capture each.
        assert_eq!(before(&[0, 9, 9, 9, 9, 9, 9, 9, 9], "abc"), 1);
        assert!(before(&[3, 0, 1, 0, 1, 1, 2, 2, 3, 1, 0, 0, 0], "abc") > 1);
        // A source over the limit is left alone: no byte of the draw is read.
        assert_eq!(before(&[3, 0, 1, 2, 3], &"a".repeat(MAX_TEXT + 1)), 0);
        assert!(before(&[3, 0, 1, 2, 3, 0, 1, 2, 3], &"a".repeat(MAX_TEXT)) > 0);
        // Characters, not bytes: a boundary never cuts one.
        before(
            &[
                12, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 1, 2, 3,
            ],
            "é😀é",
        );
    }

    #[test]
    fn the_mode_that_draws_made_up_tokens_does_what_that_draw_does() {
        // Mode 2 reads a `String` and draws tokens over it: whatever it leaves is what the
        // draw alone leaves.
        let bytes: Vec<u8> = (0..200u8).map(|at| at.wrapping_mul(13)).collect();
        let mut by_hand = Unstructured::new(&bytes);
        let source = by_hand.arbitrary::<String>().unwrap();
        made_up_html(&source, &mut by_hand).unwrap();
        let mut data = vec![2u8];
        data.extend_from_slice(&bytes);
        let mut u = Unstructured::new(&data);
        docs(&mut u).unwrap();
        assert_eq!(u.len(), by_hand.len());
        // And it is not the mode that reads the rest.
        assert!(!u.is_empty());
    }

    /// How many bytes of `data` (after the mode byte `mode`) `docs` leaves unread.
    fn left_by_docs(mode: u8, rest: &[u8]) -> usize {
        let data = [&[mode][..], rest].concat();
        let mut u = Unstructured::new(&data);
        docs(&mut u).expect("a long input is read");
        u.len()
    }

    #[test]
    fn each_mode_of_docs_runs_its_own_check() {
        let bytes: Vec<u8> = (0..400u32)
            .map(|at| u8::try_from((at * 7 + 3) % 128).unwrap_or(1).max(32))
            .collect();
        // The text modes (the options and language bytes aside) read all of what is left.
        for mode in [0u8, 1, 3] {
            assert_eq!(
                left_by_docs(mode, &bytes),
                0,
                "mode {mode} reads the rest as text"
            );
        }
        // The drawing modes read what they draw, and leave what the call alone leaves.
        let drawn = |run: fn(&mut Unstructured<'_>) -> arbitrary::Result<()>| {
            let mut u = Unstructured::new(&bytes);
            run(&mut u).expect("a long input is read");
            u.len()
        };
        assert_eq!(left_by_docs(4, &bytes), drawn(diagram));
        assert_eq!(left_by_docs(5, &bytes), drawn(pages_and_exports));
        assert_eq!(left_by_docs(6, &bytes), drawn(named_pages));
        assert_eq!(
            left_by_docs(7 + 4, &bytes),
            drawn(diagram),
            "the mode is the byte modulo 7"
        );
        // The three draw different amounts, so each mode is told from the others.
        let amounts = [drawn(diagram), drawn(pages_and_exports), drawn(named_pages)];
        assert!(
            amounts[0] != amounts[1] && amounts[1] != amounts[2] && amounts[0] != amounts[2],
            "{amounts:?}"
        );
    }

    #[test]
    fn each_mode_byte_of_docs_names_its_check() {
        let bytes: Vec<u8> = (0..400u32)
            .map(|at| u8::try_from((at * 7 + 3) % 128).unwrap_or(1).max(32))
            .collect();
        let names: Vec<&str> = (0..14u8)
            .map(|mode| {
                let data = [&[mode][..], &bytes].concat();
                docs_mode(&mut Unstructured::new(&data)).expect("a long input is read")
            })
            .collect();
        let seven = [
            "to_text",
            "engine_html",
            "made_up_html",
            "helpers",
            "diagram",
            "pages_and_exports",
            "named_pages",
        ];
        assert_eq!(names[..7], seven);
        assert_eq!(names[7..], seven, "the mode is the byte modulo 7");
    }

    // part B

    #[test]
    fn the_plain_copy_of_a_word_keeps_blank_and_same_and_different() {
        let mut seen = Vec::new();
        let mut word = |drawn: &str, plain: bool| plain_word(&mut seen, drawn.to_owned(), plain);
        // Not the plain copy: the words as drawn.
        assert_eq!(word("a<b", false), "a<b");
        assert_eq!(word("a<b", false), "a<b");
        // Blank stays blank, in the plain copy too.
        assert_eq!(word("", true), "");
        assert_eq!(word(" \t", true), " \t");
        // Words become the number of their first place: the same the same, others apart.
        assert_eq!(word("a", true), "x0");
        assert_eq!(word("b", true), "x1");
        assert_eq!(word("a", true), "x0");
        assert_eq!(word("c", true), "x2");
        assert_eq!(word("b", true), "x1");
    }

    #[test]
    fn a_diagram_is_built_and_compared() {
        let bytes: Vec<u8> = (0..400u32)
            .map(|at| u8::try_from(at * 7 % 251).unwrap_or(1))
            .collect();
        let before = DIAGRAMS.load(std::sync::atomic::Ordering::Relaxed);
        diagram(&mut Unstructured::new(&bytes)).expect("a long input is read");
        assert!(DIAGRAMS.load(std::sync::atomic::Ordering::Relaxed) > before);
        // The two builds of one input have the same structure, whatever the words.
        let said = build(&mut Unstructured::new(&bytes), false).expect("built");
        let plain = build(&mut Unstructured::new(&bytes), true).expect("built");
        assert_eq!(said.nodes.len(), plain.nodes.len());
        assert_eq!(said.links.len(), plain.links.len());
    }

    #[test]
    fn a_name_is_an_attack_or_drawn_text() {
        let zeros = [0u8; 8];
        let drawn = name(&mut Unstructured::new(&zeros)).expect("enough bytes");
        assert!(
            ATTACKS.iter().any(|attack| drawn.starts_with(attack)),
            "{drawn:?}"
        );
        let mut seen = std::collections::BTreeSet::new();
        for start in 0..=255u8 {
            let data: Vec<u8> = (0..24u8)
                .map(|at| start.wrapping_add(at.wrapping_mul(37)))
                .collect();
            let name = name(&mut Unstructured::new(&data)).expect("enough bytes");
            assert_ne!(name, "xyzzy");
            seen.insert(name);
        }
        assert!(seen.len() > 20, "{} names", seen.len());
    }

    #[test]
    fn the_workspace_is_the_folder_of_the_template() {
        let (_fs, workspace) = workspace(&Names::plain()).expect("opens");
        assert_eq!(workspace.root(), std::path::Path::new("/ws"));
        assert_eq!(workspace.roots().workspace, std::path::PathBuf::from("/ws"));
        assert_eq!(workspace.roots().repo, std::path::PathBuf::from("/ws"));
    }

    #[test]
    #[should_panic(expected = "a name changed the page")]
    fn a_page_with_markup_a_name_made_is_a_fault() {
        let names = Names::plain();
        let rendered = render_all(&names, "github").expect("renders");
        let (path, page) = rendered.pages.first().expect("a page").clone();
        let page = format!("{page}\n<script>zq9</script>\n");
        no_markup_from_a_name("github", &path, &page, &names, false);
    }

    #[test]
    fn check_pages_renders_a_workspace_and_counts_it() {
        use std::sync::atomic::Ordering::Relaxed;
        let before = RENDERED.load(Relaxed);
        check_pages(&Names::plain(), "github");
        assert!(RENDERED.load(Relaxed) > before);
    }

    #[test]
    fn the_counts_after_one_more_workspace() {
        assert_eq!(tally(true, 3, 2), (4, 2));
        assert_eq!(tally(false, 3, 2), (3, 3));
        assert_eq!(tally(true, 0, 0), (1, 0));
        assert_eq!(tally(false, 0, 0), (0, 1));
    }

    #[test]
    fn the_counts_are_said_at_each_power_of_two_from_64() {
        assert!(say_counts(64, 0));
        assert!(say_counts(0, 64));
        assert!(say_counts(32, 32));
        assert!(say_counts(63, 1));
        assert!(say_counts(100, 28));
        assert!(!say_counts(63, 0));
        assert!(!say_counts(32, 0));
        assert!(!say_counts(2, 0));
        assert!(!say_counts(100, 0));
        assert!(!say_counts(65, 0));
        assert!(!say_counts(0, 0));
    }

    #[test]
    fn only_the_first_export_failure_is_said() {
        let seen = std::sync::atomic::AtomicUsize::new(0);
        let failed = vec!["x: broke".to_owned()];
        assert!(!first_export_failure(&[], &seen));
        assert!(!first_export_failure(&[], &seen));
        assert!(first_export_failure(&failed, &seen));
        assert!(!first_export_failure(&failed, &seen));
        assert!(!first_export_failure(&[], &seen));
    }

    #[test]
    fn only_the_first_skipped_workspace_is_said() {
        assert!(first_skip(1));
        assert!(!first_skip(0));
        assert!(!first_skip(2));
    }
}
