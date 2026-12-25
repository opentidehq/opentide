//! `opentide explain [CODE]`: what a diagnostic
//! code means and how to fix it, or the list of every code.
//!
//! `human` mode renders the page's Markdown for the terminal (parsed by
//! pulldown-cmark, styled and wrapped by this crate's renderers); `plain`
//! and `agent` print its source; `--json` gives `{code, meaning, markdown}`.

use pulldown_cmark::{CodeBlockKind, Event, HeadingLevel, Parser, Tag, TagEnd};

use super::{Block, Report, Terminal, USAGE_INVALID_CHOICE};
use crate::explain::{self, Page};
use crate::json::{Json, Object};
use crate::mode::Mode;
use crate::render::code;
use crate::render::text::{Text, layer};
use anstyle::Style;

/// The shortest code that starts with `value` (three characters or more,
/// in any case), the first in code order on a tie.
fn prefixed<'c>(value: &str, codes: &[&'c str]) -> Option<&'c str> {
    let value = value.trim().to_lowercase();
    if value.chars().count() < 3 {
        return None;
    }
    codes
        .iter()
        .copied()
        .filter(|code| code.starts_with(&value))
        .min_by_key(|code| code.len())
}

/// Runs `explain`, with `code` when one was given.
pub fn run(code: Option<&str>, terminal: &Terminal) -> Report {
    let Some(code) = code else {
        return list(terminal);
    };
    let Some(page) = explain::page(code.trim()) else {
        let codes = explain::codes();
        let mut report = Report::usage(
            "explain",
            format!("No diagnostic code {code:?}. Run 'opentide explain' to list them."),
            USAGE_INVALID_CHOICE,
            "code",
            Some(code),
            &codes,
        );
        // A code the value starts (`kql_parse` of `kql_parse_error`) wins
        // over one a few edits away (`yaml_parse`, B19).
        if let Some(prefixed) = prefixed(code, &codes)
            && let Some(failure) = report.outcome.failure.as_mut()
        {
            failure.suggestion = Some(prefixed.to_owned());
        }
        return report;
    };
    let mut report = Report::completed(
        "explain",
        vec![
            ("code".into(), Json::str(&page.code)),
            ("meaning".into(), Json::str(&page.summary)),
            ("markdown".into(), Json::str(&page.markdown)),
        ],
    );
    page.summary.clone_into(&mut report.outcome.message);
    if terminal.text() {
        report.body_only = true;
        let text = if terminal.mode == Mode::Human {
            render_markdown(&page.markdown, terminal)
        } else {
            let mut source = page.markdown.trim_end_matches('\n').to_owned();
            source.push('\n');
            source
        };
        report.body.push(Block::Raw(text));
    }
    report
}

/// Every code, with its one-sentence meaning.
fn list(terminal: &Terminal) -> Report {
    let pages = explain::all();
    let codes = Json::Array(
        pages
            .iter()
            .map(|page| {
                Json::object([
                    ("code", Json::str(&page.code)),
                    ("meaning", Json::str(&page.summary)),
                ])
            })
            .collect(),
    );
    let mut report = Report::completed("explain", vec![("codes".into(), codes)]);
    report.outcome.message = format!("{} diagnostic codes", pages.len());
    report.outcome.summary = Object::from([("codes".into(), Json::from(pages.len()))]);
    if terminal.text() {
        report.body.push(Block::Raw(index_text(&pages, terminal)));
    }
    report
}

/// One line per page: the code, padded, then its meaning, continued under
/// itself between words on a terminal.
fn index_text(pages: &[Page], terminal: &Terminal) -> String {
    let width = pages.iter().map(|page| page.code.len()).max().unwrap_or(0);
    let bold = Style::new().bold();
    let mut out = String::new();
    for page in pages {
        let mut line = Text::styled(&format!("{:<width$}  ", page.code), &bold);
        line.push_str(&page.summary);
        out.push_str(&terminal.stdout.print_line(&line, width + 2));
    }
    out
}

/// What a block of the page is, as it is laid out.
enum Part {
    /// A heading's text.
    Heading(Text),
    /// A paragraph or a list item's text, with its indent and bullet.
    Para(Text, String),
    /// A code block's text, and the language its fence names.
    Code(String, String),
}

/// The Markdown events' running state while the page is collected into parts.
#[derive(Default)]
struct Collector {
    parts: Vec<Part>,
    current: Text,
    styles: Vec<Style>,
    code: Option<(String, String)>,
    lists: Vec<Option<u64>>,
    bullet: String,
    target: Option<String>,
}

impl Collector {
    /// The style the open spans layer to.
    fn style(&self) -> Style {
        self.styles
            .iter()
            .fold(Style::new(), |acc, style| layer(acc, *style))
    }

    /// Starts a list item: its indent and bullet or number.
    fn start_item(&mut self) {
        let depth = self.lists.len().saturating_sub(1);
        let mark = match self.lists.last_mut() {
            Some(Some(number)) => {
                let mark = format!("{number}.");
                *number += 1;
                mark
            }
            _ => "•".to_owned(),
        };
        self.bullet = format!("{}{mark} ", "  ".repeat(depth));
    }

    /// Ends an item or a paragraph: its text becomes a part when it has any.
    fn end_para(&mut self) {
        if !self.current.as_plain().is_empty() {
            self.parts.push(Part::Para(
                std::mem::take(&mut self.current),
                std::mem::take(&mut self.bullet),
            ));
        }
    }

    /// Ends a link: the style closes and its target follows the text.
    fn end_link(&mut self) {
        self.styles.pop();
        if let Some(url) = self.target.take() {
            self.current
                .append(&format!(" ({url})"), &Style::new().dimmed());
        }
    }

    /// Plain text: a code block's lines, or styled text of the paragraph.
    fn text(&mut self, text: &str) {
        if let Some((_, code)) = self.code.as_mut() {
            code.push_str(text);
        } else {
            let style = self.style();
            self.current.append(text, &style);
        }
    }

    /// Takes one Markdown event.
    fn event(&mut self, event: Event<'_>) {
        match event {
            Event::Start(Tag::Heading { level, .. }) => {
                let bold = if level == HeadingLevel::H1 {
                    Style::new().bold().underline()
                } else {
                    Style::new().bold()
                };
                self.styles.push(bold);
            }
            Event::End(TagEnd::Heading(_)) => {
                self.styles.pop();
                self.parts
                    .push(Part::Heading(std::mem::take(&mut self.current)));
            }
            Event::Start(Tag::List(start)) => self.lists.push(start),
            Event::End(TagEnd::List(_)) => {
                self.lists.pop();
            }
            Event::Start(Tag::Item) => self.start_item(),
            Event::End(TagEnd::Item | TagEnd::Paragraph) => self.end_para(),
            Event::Start(Tag::Emphasis) => self.styles.push(Style::new().italic()),
            Event::Start(Tag::Strong) => self.styles.push(Style::new().bold()),
            Event::End(TagEnd::Emphasis | TagEnd::Strong) => {
                self.styles.pop();
            }
            Event::Start(Tag::Link { dest_url, .. }) => {
                self.styles.push(Style::new().underline());
                self.target = Some(dest_url.to_string());
            }
            Event::End(TagEnd::Link) => self.end_link(),
            Event::Start(Tag::CodeBlock(kind)) => {
                let info = match kind {
                    CodeBlockKind::Fenced(info) => info.to_string(),
                    CodeBlockKind::Indented => String::new(),
                };
                self.code = Some((info, String::new()));
            }
            Event::End(TagEnd::CodeBlock) => {
                if let Some((info, code)) = self.code.take() {
                    self.parts.push(Part::Code(info, code));
                }
            }
            Event::Text(text) => self.text(&text),
            Event::Code(text) => {
                let style = layer(self.style(), Style::new().bold());
                code::append_snippet(&mut self.current, &text, &style, None);
            }
            Event::SoftBreak => {
                let style = self.style();
                self.current.append(" ", &style);
            }
            Event::HardBreak => {
                let style = self.style();
                self.current.append("\n", &style);
            }
            _ => {}
        }
    }
}

/// The page's Markdown as styled, wrapped lines for a terminal.
pub fn render_markdown(markdown: &str, terminal: &Terminal) -> String {
    let mut collector = Collector::default();
    for event in Parser::new(markdown) {
        collector.event(event);
    }
    let console = terminal.stdout;
    let mut out = String::new();
    for (index, part) in collector.parts.iter().enumerate() {
        if index > 0 {
            out.push('\n');
        }
        match part {
            Part::Heading(text) => out.push_str(&console.print_line(text, 0)),
            Part::Para(text, bullet) => {
                let mut line = Text::plain(bullet);
                line.append_text(text);
                out.push_str(&console.print_line(&line, bullet.chars().count()));
            }
            Part::Code(info, code) => {
                for row in code_lines(info, code) {
                    let mut line = Text::plain("    ");
                    line.append_text(&row);
                    out.push_str(&console.line(&line));
                }
            }
        }
    }
    out
}

/// A code block's lines: a command bold, what a command prints with the code
/// it quotes highlighted, anything else in the language its fence names.
fn code_lines(info: &str, code: &str) -> Vec<Text> {
    let code = code.strip_suffix('\n').unwrap_or(code);
    match info.split(' ').next().unwrap_or_default() {
        "bash" | "sh" => code
            .split('\n')
            .map(|line| {
                if line.trim_start().starts_with('#') {
                    Text::styled(line, &Style::new().dimmed())
                } else {
                    Text::styled(line, &Style::new().bold())
                }
            })
            .collect(),
        "text" => {
            let mut text = Text::default();
            code::append_message(&mut text, code, &Style::new(), None);
            text.split_lines()
        }
        _ => code::block(code, code::fence_language(info)).split_lines(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::commands::result::ExitCode;
    use crate::render::text::Colour;

    #[test]
    fn a_page_is_its_document_and_its_source_in_plain_mode() {
        let report = run(Some("vocab_unknown"), &Terminal::plain(Mode::Plain));
        let keys: Vec<&str> = report
            .outcome
            .data
            .iter()
            .map(|(key, _)| key.as_str())
            .collect();
        assert_eq!(keys, ["code", "meaning", "markdown"]);
        assert_eq!(
            report.outcome.message,
            "A value is not in the vocabulary its field uses."
        );
        assert!(report.body_only);
        let Some(Block::Raw(text)) = report.body.first() else {
            panic!("no body");
        };
        assert!(text.starts_with("# vocab_unknown\n\nA value"));
        assert!(text.ends_with("recommends it to the team).\n"));
    }

    #[test]
    fn a_code_the_value_starts_is_suggested_before_a_near_one() {
        // B19 (smoke test): `explain kql_parse` suggested "yaml_parse".
        let report = run(Some("kql_parse"), &Terminal::plain(Mode::Json));
        assert_eq!(report.outcome.exit_code, ExitCode::Usage);
        let failure = report.outcome.failure.unwrap();
        assert_eq!(failure.suggestion.as_deref(), Some("kql_parse_error"));
        let report = run(Some("SPL_PARSE"), &Terminal::plain(Mode::Json));
        let failure = report.outcome.failure.unwrap();
        assert_eq!(failure.suggestion.as_deref(), Some("spl_parse_error"));
    }

    #[test]
    fn an_unknown_code_is_a_usage_error_with_the_closest_code() {
        let report = run(Some("vocab_unknwn"), &Terminal::plain(Mode::Json));
        assert_eq!(report.outcome.exit_code, ExitCode::Usage);
        let failure = report.outcome.failure.unwrap();
        assert_eq!(failure.code, "usage_invalid_choice");
        assert_eq!(failure.argument.as_deref(), Some("code"));
        assert_eq!(failure.suggestion.as_deref(), Some("vocab_unknown"));
        assert_eq!(
            failure.message,
            "No diagnostic code \"vocab_unknwn\". Run 'opentide explain' to list them."
        );
    }

    #[test]
    fn the_list_names_every_code_once() {
        let report = run(None, &Terminal::plain(Mode::Plain));
        let count = explain::all().len();
        assert_eq!(report.outcome.message, format!("{count} diagnostic codes"));
        let Some(Block::Raw(text)) = report.body.first() else {
            panic!("no body");
        };
        assert_eq!(text.lines().count(), count);
        assert!(text.lines().any(|line| line.starts_with("yaml_parse ")));
    }

    #[test]
    fn markdown_renders_headings_code_and_paragraphs() {
        let text = render_markdown(
            "# code\n\nA `value` and *more*.\n\n## Example\n\n```yaml\nk: v\n```\n\n- one\n- two\n",
            &Terminal::plain(Mode::Human),
        );
        assert_eq!(
            text,
            "code\n\nA value and more.\n\nExample\n\n    k: v\n\n• one\n\n• two\n"
        );
    }

    /// A terminal that writes bold, dim, italic and underline, no colour.
    fn mono() -> Terminal {
        let mut terminal = Terminal::plain(Mode::Human);
        terminal.stdout.colour = Colour::Mono;
        terminal
    }

    #[test]
    fn a_page_is_rendered_for_a_person_at_a_terminal() {
        let report = run(Some("vocab_unknown"), &Terminal::plain(Mode::Human));
        let Some(Block::Raw(text)) = report.body.first() else {
            panic!("no body");
        };
        // The heading without its `#`, then the first paragraph.
        assert!(text.starts_with("vocab_unknown\n\nA value"), "{text}");
    }

    #[test]
    fn an_ordered_list_is_numbered_from_where_it_starts() {
        assert_eq!(
            render_markdown(
                "3. three\n4. four\n\n- dot\n",
                &Terminal::plain(Mode::Human)
            ),
            "3. three\n\n4. four\n\n• dot\n"
        );
    }

    #[test]
    fn a_line_break_of_the_source_is_a_space_and_a_hard_one_a_new_line() {
        let page = render_markdown("one\ntwo\\\nthree\n", &Terminal::plain(Mode::Human));
        let lines: Vec<&str> = page.lines().map(str::trim_start).collect();
        assert_eq!(lines, ["one two", "three"]);
    }

    #[test]
    fn strong_text_is_bold_and_a_link_is_underlined_with_its_address_after_it() {
        let terminal = mono();
        let mut line = Text::default();
        line.append("Read ", &Style::new());
        line.append("this", &Style::new().bold());
        line.append(" ", &Style::new());
        line.append("page", &Style::new().underline());
        line.append(" (https://opentide.org)", &Style::new().dimmed());
        line.append(".", &Style::new());
        assert_eq!(
            render_markdown("Read **this** [page](https://opentide.org).\n", &terminal),
            terminal.stdout.line(&line)
        );
    }

    #[test]
    fn a_command_block_is_bold_with_its_comments_dimmed() {
        let bold = Style::new().bold();
        for fence in ["bash", "sh"] {
            assert_eq!(
                code_lines(fence, "  # why\nopentide doctor\n"),
                [
                    Text::styled("  # why", &Style::new().dimmed()),
                    Text::styled("opentide doctor", &bold),
                ],
                "{fence}"
            );
        }
    }

    #[test]
    fn what_a_command_prints_has_the_code_it_quotes_highlighted() {
        let printed = "error: use `opentide lint`\ndone";
        let mut expected = Text::default();
        code::append_message(&mut expected, printed, &Style::new(), None);
        assert_eq!(code_lines("text", printed), expected.split_lines());
        // The quoted command is styled apart from the words around it.
        assert_ne!(
            expected.split_lines()[0],
            Text::plain("error: use `opentide lint`")
        );
    }

    #[test]
    fn an_indented_block_is_code() {
        assert_eq!(
            render_markdown(
                "Run:\n\n    a: 1\n    b: 2\n",
                &Terminal::plain(Mode::Human)
            ),
            "Run:\n\n    a: 1\n    b: 2\n"
        );
        // Laid out as a fence that names no language is.
        assert_eq!(
            render_markdown("    a: 1\n", &mono()),
            render_markdown("```\na: 1\n```\n", &mono())
        );
    }
}
