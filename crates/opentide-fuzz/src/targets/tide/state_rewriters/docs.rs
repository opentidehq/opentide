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
//!
//! Three faults are open (`known.toml`): `markdown_text_blank_line` (#2800),
//! `code_span_break` (#2801) and `table_cell_metadata` (#2802). A check that
//! meets one fails through `known::fail` with that code, so a random run
//! goes on past it; the known inputs run strict and fail.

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
use crate::known;

/// The most a text of an input may be: more only slows a run.
const MAX_TEXT: usize = 8 * 1024;

pub(super) fn docs(u: &mut Unstructured<'_>) -> arbitrary::Result<()> {
    match u.arbitrary::<u8>()? % 7 {
        0 => {
            let options = u.arbitrary::<u8>()?;
            to_text(text(u), options);
        }
        1 => {
            let language = u.arbitrary::<u8>()?;
            engine_html(text(u), language);
        }
        2 => {
            let source = u.arbitrary::<String>()?;
            made_up_html(&source, u)?;
        }
        3 => helpers(text(u)),
        4 => diagram(u)?,
        5 => pages_and_exports(u)?,
        _ => named_pages(u)?,
    }
    Ok(())
}

// ---- markdown::to_text ----

/// `to_text` under each way of reading links and lines. Joined lines are
/// one line a block.
fn to_text(source: &str, options: u8) {
    if source.len() > MAX_TEXT {
        return;
    }
    for links in [Links::Text, Links::TextAndUrl] {
        for lines in [Lines::Keep, Lines::Join] {
            let out = markdown::to_text(source, markdown::Options { links, lines });
            if lines == Lines::Join && options & 1 == 0 {
                assert!(
                    !out.replace("\n\n", "").contains('\n'),
                    "joined lines: a block of {out:?} has a line break, from {source:?}"
                );
            }
        }
    }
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

/// The engine's tokens of `source`, as HTML.
fn engine_html(source: &str, pick: u8) {
    if source.len() > MAX_TEXT {
        return;
    }
    let language = LANGUAGES[usize::from(pick) % LANGUAGES.len()];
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
fn without_containers(page: &str) -> String {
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

fn events(markdown: &str) -> Vec<Event<'_>> {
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

/// The page helpers on `text`.
fn helpers(text: &str) {
    if text.len() > MAX_TEXT {
        return;
    }
    let broken = text.contains(['\n', '\r']);
    // A name written as Markdown is text: no link, no image, no HTML.
    let name = markdown_text(text);
    if let Some(markup) = events(&name).iter().find(|event| is_markup(event)) {
        let message = format!("markdown_text({text:?}) = {name:?} reads as {markup:?}");
        // A backtick pair across a blank line is #2800.
        if text.contains('`') && broken {
            known::fail(
                "markdown_text_blank_line",
                &format!("markdown_text_blank_line: {message}"),
            );
        } else {
            panic!("{message}");
        }
    }
    // A cell is one cell of one row, however its text is written.
    for cell in [table_cell(text), table_cell(&name)] {
        let page = format!("| a |\n|---|\n| {cell} |\n");
        // The body's rows and their cells: the header is the page's own.
        let (mut rows, mut cells, mut in_row) = (0, 0, false);
        for event in events(&page) {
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
        assert_eq!(
            (rows, cells),
            (1, 1),
            "{cell:?} (of {text:?}) is not one cell of one row"
        );
    }
    // A code span is one code span, and holds the text it was given. A text
    // with a line break is #2801 for `code_span`; `inline_code` collapses it.
    for (span, open) in [(code_span(text), broken), (inline_code(text), false)] {
        if span.is_empty() {
            continue;
        }
        let Some(problem) = code_span_problem(&span, text) else {
            continue;
        };
        if open {
            known::fail("code_span_break", &format!("code_span_break: {problem}"));
        } else {
            panic!("{problem}");
        }
    }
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
        if !plain || !drawn.chars().any(|c| !c.is_whitespace()) {
            return Ok(drawn);
        }
        let at = seen
            .iter()
            .position(|known| *known == drawn)
            .unwrap_or_else(|| {
                seen.push(drawn);
                seen.len() - 1
            });
        Ok(format!("x{at}"))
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
struct Names {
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
    fn plain() -> Self {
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
fn render_all(names: &Names, flavor: &str) -> Result<Vec<(String, String)>, String> {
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
                output.path.display().to_string(),
                String::from_utf8_lossy(&output.bytes).into_owned(),
            )
        })
        .collect();
    let export_settings = exports::Settings::new(workspace.configuration(), workspace.root());
    for target in exports::Target::ALL {
        if let Ok(output) =
            exports::export(target, workspace.index(), &export_settings, &vocabularies)
        {
            assert!(
                serde_json::from_slice::<serde_json::Value>(&output.bytes).is_ok(),
                "the {} export is not JSON: {}",
                target.name(),
                String::from_utf8_lossy(&output.bytes)
            );
        }
    }
    Ok(written)
}

/// The HTML the pages write themselves, in every flavour, for plain names:
/// what a name may not add to.
fn own_html() -> &'static std::collections::BTreeSet<String> {
    static OWN: std::sync::OnceLock<std::collections::BTreeSet<String>> =
        std::sync::OnceLock::new();
    OWN.get_or_init(|| {
        let mut own = std::collections::BTreeSet::new();
        for flavor in FLAVORS {
            for (_, page) in render_all(&Names::plain(), flavor).unwrap_or_default() {
                for event in events(&without_containers(&page)) {
                    if let Event::Html(html) | Event::InlineHtml(html) = event {
                        own.insert(html.to_string());
                    }
                }
            }
        }
        own
    })
}

/// A page reads without HTML its own code did not write, and without a link or
/// an image that goes where an attack says (a page's own links hold a slug
/// of the name, which holds the nonce too, and go nowhere else).
fn no_markup_from_a_name(path: &str, page: &str, names: &Names) {
    let read = without_containers(page);
    let own = own_html();
    for event in events(&read) {
        let (kind, text, bad) = match &event {
            Event::Html(text) | Event::InlineHtml(text) => {
                ("HTML", text.as_ref(), !own.contains(text.as_ref()))
            }
            Event::Start(Tag::Link { dest_url, .. }) => (
                "a link",
                dest_url.as_ref(),
                dest_url.contains("javascript:") || dest_url.contains("zq9.example"),
            ),
            Event::Start(Tag::Image { dest_url, .. }) => (
                "an image",
                dest_url.as_ref(),
                dest_url.contains("javascript:") || dest_url.contains("zq9.example"),
            ),
            _ => continue,
        };
        if bad {
            let message = format!(
                "{path}: a name became {kind}: {text:?}\nnames: {:?}\n{page}",
                [
                    &names.rule,
                    &names.author,
                    &names.org,
                    &names.threat,
                    &names.actor,
                    &names.objective,
                    &names.signal
                ]
            );
            match culprit(names, text) {
                Some(code) => {
                    known::fail(code, &format!("{code}: {message}"));
                    return;
                }
                None => panic!("{message}"),
            }
        }
    }
}

/// The open fault a page's markup comes from, when it does: the text it
/// holds is in the rule's author or its organisation's name (#2802: written
/// through `table_cell` alone), or in a name that has a backtick and a line
/// break (#2800). Anything else is a fault nobody knows.
fn culprit(names: &Names, markup: &str) -> Option<&'static str> {
    if names.author.contains(markup) || names.org.contains(markup) {
        return Some("table_cell_metadata");
    }
    [&names.rule, &names.threat, &names.objective, &names.signal]
        .iter()
        .any(|name| name.contains('`') && name.contains(['\n', '\r']) && name.contains(markup))
        .then_some("markdown_text_blank_line")
}

const FLAVORS: [&str; 4] = ["github", "gitlab", "azure-devops", "generic"];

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
    if let Ok(written) = render_all(names, flavor) {
        for (path, page) in &written {
            no_markup_from_a_name(path, page, names);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_plain_workspace_renders_its_pages() {
        let written = render_all(&Names::plain(), "github").unwrap_or_else(|why| panic!("{why}"));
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
}
