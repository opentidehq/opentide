//! What a generated page may differ in from the same page written for plain
//! names (#2852): a name is a run of text, so it adds no block, no emphasis,
//! no HTML, no link that goes elsewhere, no Azure DevOps container and no
//! table row of another width.
//!
//! The reference is the page of the same flavour and place for the plain
//! names (`Names::plain`): one object of each kind, so a page is found by its
//! folder and whether it is the folder's index.

use std::collections::{BTreeMap, BTreeSet};

use pulldown_cmark::{Event, Tag};

use super::docs::{FLAVORS, Names, events, render_all, without_containers};

/// What a page holds that a name must not add to.
#[derive(Default, Debug)]
pub(super) struct Shape {
    /// Blocks and emphasis, by kind.
    blocks: BTreeMap<&'static str, usize>,
    /// Raw HTML, by its text.
    html: BTreeMap<String, usize>,
    /// Link and image targets that name a scheme (a place elsewhere).
    absolute: BTreeSet<String>,
    /// `::: mermaid` lines.
    containers: usize,
}

/// A page's place: its folder and whether it is the folder's index; `None`
/// for what is no Markdown page (GitLab's `.order`).
fn place(path: &str) -> Option<String> {
    let rest = path.strip_prefix("/ws/docs/")?;
    let (folder, file) = rest.rsplit_once('/').unwrap_or(("", rest));
    let markdown = std::path::Path::new(file)
        .extension()
        .is_some_and(|extension| extension.eq_ignore_ascii_case("md"));
    if !markdown {
        return None;
    }
    Some(format!(
        "{folder}/{}",
        if file == "README.md" {
            "README.md"
        } else {
            "*.md"
        }
    ))
}

/// The kinds of block and emphasis a page is held to.
fn kind(event: &Event<'_>) -> Option<&'static str> {
    Some(match event {
        Event::Start(Tag::Heading { .. }) => "heading",
        Event::Start(Tag::List(_)) => "list",
        Event::Start(Tag::BlockQuote(_)) => "block quote",
        Event::Start(Tag::CodeBlock(_)) => "code block",
        Event::Start(Tag::Table(_)) => "table",
        Event::Rule => "rule",
        Event::Start(Tag::Emphasis) => "emphasis",
        Event::Start(Tag::Strong) => "strong",
        Event::Start(Tag::Strikethrough) => "strikethrough",
        _ => return None,
    })
}

/// The shape of `page`.
fn shape(page: &str) -> Shape {
    let mut shape = Shape {
        containers: page
            .lines()
            .filter(|line| line.trim_end_matches('\r') == "::: mermaid")
            .count(),
        ..Shape::default()
    };
    for event in events(&without_containers(page)) {
        if let Some(kind) = kind(&event) {
            *shape.blocks.entry(kind).or_default() += 1;
        }
        match &event {
            Event::Html(html) | Event::InlineHtml(html) => {
                *shape.html.entry(html.to_string()).or_default() += 1;
            }
            Event::Start(Tag::Link { dest_url, .. } | Tag::Image { dest_url, .. })
                if is_absolute(dest_url) =>
            {
                shape.absolute.insert(dest_url.to_string());
            }
            _ => {}
        }
    }
    shape
}

/// A target that goes elsewhere: it names a scheme, or starts at the root
/// with more than a page's slug (a wiki flavour links `/slug` and
/// `/slug#anchor`, made of the letters, digits and `-` a slug has).
fn is_absolute(dest: &str) -> bool {
    if dest.contains(':') {
        return true;
    }
    match dest.strip_prefix('/') {
        None => false,
        Some(rest) => !rest
            .chars()
            .all(|c| c.is_ascii_alphanumeric() || matches!(c, '-' | '#' | '_')),
    }
}

/// The shapes of the plain pages, by flavour and place.
fn baseline() -> &'static BTreeMap<(String, String), Shape> {
    static BASE: std::sync::OnceLock<BTreeMap<(String, String), Shape>> =
        std::sync::OnceLock::new();
    BASE.get_or_init(|| {
        let mut base = BTreeMap::new();
        for flavor in FLAVORS {
            for (path, page) in render_all(&Names::plain(), flavor)
                .unwrap_or_default()
                .pages
            {
                if let Some(place) = place(&path) {
                    base.insert((flavor.to_owned(), place), shape(&page));
                }
            }
        }
        base
    })
}

/// Whether `paths` hold every page the plain render of `flavor` has.
pub(super) fn complete(flavor: &str, paths: &[&str]) -> bool {
    let have: BTreeSet<String> = paths.iter().filter_map(|path| place(path)).collect();
    baseline()
        .keys()
        .filter(|(f, _)| f == flavor)
        .all(|(_, place)| have.contains(place))
}

/// The cells of each table row of `page`: a line that starts with `|`, in a
/// table that follows a line of its own kind, outside a fence. A pipe that a
/// backslash escapes is no cell's end.
fn table_widths(page: &str) -> Vec<(usize, usize)> {
    let mut widths = Vec::new();
    let mut fenced = false;
    let mut header: Option<usize> = None;
    for (number, line) in page.lines().enumerate() {
        if line.starts_with("```") || line.starts_with(":::") {
            fenced = !fenced;
        }
        if fenced || !line.starts_with('|') {
            header = None;
            continue;
        }
        let (mut cells, mut backslashes) = (0usize, 0usize);
        for c in line.chars() {
            if c == '|' && backslashes % 2 == 0 {
                cells += 1;
            }
            backslashes = if c == '\\' { backslashes + 1 } else { 0 };
        }
        let first = *header.get_or_insert(cells);
        widths.push((number, cells.abs_diff(first)));
    }
    widths
}

/// The kinds that are emphasis, not a block.
const EMPHASIS: [&str; 3] = ["emphasis", "strong", "strikethrough"];

/// One way a page differs from its plain page.
#[derive(Debug, PartialEq, Eq)]
pub(super) struct Problem {
    pub(super) text: String,
    /// It is emphasis (a name's `*`, `_` or `~~`), no block, HTML or link.
    pub(super) emphasis: bool,
}

impl Problem {
    fn other(text: String) -> Self {
        Self {
            text,
            emphasis: false,
        }
    }
}

/// What `page` (at `path`, in `flavor`) holds that its plain page does not;
/// empty when it holds nothing more.
pub(super) fn problems(flavor: &str, path: &str, page: &str, complete: bool) -> Vec<Problem> {
    let mut out: Vec<Problem> = Vec::new();
    for (line, difference) in table_widths(page) {
        if difference != 0 {
            out.push(Problem::other(format!(
                "line {} of a table has {difference} cells more or fewer than its header",
                line + 1
            )));
        }
    }
    let Some(place) = place(path) else {
        return out;
    };
    let Some(plain) = baseline().get(&(flavor.to_owned(), place.clone())) else {
        out.push(Problem::other(format!(
            "{place}: no plain page to compare with"
        )));
        return out;
    };
    let got = shape(page);
    // The pages relate the objects (a threat counts its rules, an index lists
    // them): one that a name made the catalog drop changes the blocks of
    // them all, so the blocks and the diagrams are held to the plain page's only when
    // every page is there. HTML, links and tables always are.
    for (kind, count) in got.blocks.iter().filter(|_| complete) {
        let was = plain.blocks.get(kind).copied().unwrap_or(0);
        if *count != was {
            out.push(Problem {
                text: format!("{count} {kind}(s) where the plain page has {was}"),
                emphasis: EMPHASIS.contains(kind),
            });
        }
    }
    for (kind, was) in plain.blocks.iter().filter(|_| complete) {
        if !got.blocks.contains_key(kind) {
            out.push(Problem {
                text: format!("no {kind} where the plain page has {was}"),
                emphasis: EMPHASIS.contains(kind),
            });
        }
    }
    for (html, count) in &got.html {
        let was = plain.html.get(html).copied().unwrap_or(0);
        if *count > was {
            out.push(Problem::other(format!(
                "HTML {html:?} {count} time(s), the plain page {was}"
            )));
        }
    }
    for dest in got.absolute.difference(&plain.absolute) {
        out.push(Problem::other(format!(
            "a link or image to {dest:?}, which the plain page does not have"
        )));
    }
    if complete && got.containers != plain.containers {
        out.push(Problem::other(format!(
            "{} `::: mermaid` lines where the plain page has {}",
            got.containers, plain.containers
        )));
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_plain_page_has_nothing_more_than_itself() {
        for flavor in FLAVORS {
            for (path, page) in render_all(&Names::plain(), flavor)
                .unwrap_or_default()
                .pages
            {
                assert_eq!(
                    problems(flavor, &path, &page, true),
                    Vec::<Problem>::new(),
                    "{path}"
                );
            }
        }
    }

    #[test]
    fn a_table_row_of_another_width_is_found() {
        let page = "| a | b |\n| --- | --- |\n| 1 | 2 | 3 |\n| 1 \\| 2 |\n";
        assert_eq!(
            table_widths(page).iter().filter(|(_, d)| *d != 0).count(),
            2
        );
    }

    #[test]
    fn table_widths_lists_each_row_against_the_first_and_a_text_line_starts_a_new_table() {
        let page = "| a | b |\n| - | - |\n| 1 | 2 | 3 |\ntext\n| x |\n| y | z |\n";
        assert_eq!(table_widths(page), [(0, 0), (1, 0), (2, 1), (4, 0), (5, 1)]);
    }

    #[test]
    fn table_rows_inside_a_fence_or_container_are_not_counted() {
        let fenced = "```\n| a |\n```\n| b | c |\n";
        assert_eq!(table_widths(fenced), [(3, 0)]);
        let container = ":::\n| a |\n:::\n| b | c |\n";
        assert_eq!(table_widths(container), [(3, 0)]);
    }

    #[test]
    fn the_shape_counts_mermaid_containers() {
        let page = "::: mermaid\r\ngraph\n:::\n\n::: mermaid\ngraph\n:::\n:::  mermaid\n";
        assert_eq!(shape(page).containers, 2);
    }

    #[test]
    fn the_shape_counts_blocks_and_only_links_that_leave_the_site() {
        let page =
            "# h\n\n- a\n\n> q\n\n[x](https://e.com) [y](/slug) [z](rel.md) [w](https://e.com)\n";
        let shape = shape(page);
        assert_eq!(shape.blocks.get("heading"), Some(&1));
        assert_eq!(shape.blocks.get("list"), Some(&1));
        assert_eq!(shape.blocks.get("block quote"), Some(&1));
        let two = super::shape("a\n\n---\n\nb\n\n---\n");
        assert_eq!(two.blocks.get("rule"), Some(&2));
        assert_eq!(
            shape
                .absolute
                .iter()
                .map(String::as_str)
                .collect::<Vec<_>>(),
            ["https://e.com"]
        );
    }

    #[test]
    fn the_places_of_pages_are_folders_and_indexes() {
        assert_eq!(place("/ws/docs/rules/a.md").as_deref(), Some("rules/*.md"));
        assert_eq!(
            place("/ws/docs/rules/README.md").as_deref(),
            Some("rules/README.md")
        );
        assert_eq!(place("/ws/docs/README.md").as_deref(), Some("/README.md"));
        assert_eq!(place("/ws/docs/rules/.order"), None);
    }
}
