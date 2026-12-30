//! Diagnostics as code frames, for the `human`, `plain` and `agent` modes.
//!
//! ```text
//! error[vocab_unknown]: Value 'clearr' is not a valid 'tlp::1.0' vocabulary entry
//!   ╭─▶ objects/rules/sentinel-kql-rule.yaml:8:8
//!   │
//! 7 │   modified: 2026-01-02
//! 8 │   tlp: clearr
//!   │        ━━━━━━ not in tlp::1.0
//!   │
//!   ╰─ help: did you mean 'clear'?
//! ```
//!
//! The layout is the CLI's contract (plan §3 invariant 1, `docs/cli/diagnostics.md`), so it
//! is drawn here rather than by `annotate-snippets`: rustc's renderer draws ` --> `,
//! `^^^` and `= help:` (or, in its Unicode style, `╭▸` and `╰╴`), always numbers the
//! underline row's gutter differently and shows no previous line, and none of that can
//! be configured to this frame.
//!
//! Diagnostics are grouped by file and ordered by line. A frame line is never
//! wrapped by the terminal: at a terminal ([`Frames::columns`]) the message and
//! notes wrap at a space or after a `/`, and the location is shortened in the
//! middle; on a pipe each line is whole. The underline is placed by terminal
//! cell, so it stays under its value after a tab or a wide character. In
//! `human` mode the location is an OSC 8 link and query lines are coloured as
//! the editor colours them.

use super::diagnostic::{
    Diagnostic, Severity, Sources, relative_path, sort_diagnostics, split_yaml_lines,
};
use super::text::{Colour, Text, cell_len};
use super::{code, glyphs};
use crate::env::Env;
use anstyle::{AnsiColor, Style};
use percent_encoding::{AsciiSet, NON_ALPHANUMERIC, utf8_percent_encode};
use std::collections::HashMap;
use std::path::{Path, PathBuf};
use unicode_segmentation::UnicodeSegmentation;

/// How frames are drawn on one stream.
#[derive(Clone, Debug)]
pub struct Frames {
    /// The styles the stream gets.
    pub colour: Colour,
    /// Whether locations are hyperlinks (`human` mode).
    pub links: bool,
    /// The terminal's width; `None` on a pipe or a file, whose reader wraps lines itself.
    pub columns: Option<usize>,
    /// Whether query lines are coloured (`human` mode).
    pub highlight: bool,
    /// Where paths are shown relative to: the current directory.
    pub cwd: PathBuf,
    /// The environment the link scheme is read from (`OPENTIDE_LINKS`, `TERM_PROGRAM`).
    pub env: Env,
}

/// `OPENTIDE_LINKS` values.
pub const LINK_SCHEMES: [&str; 4] = ["file", "vscode", "cursor", "none"];

/// The query languages' reference pages, by the code prefix of their
/// findings: the one table `validate` and `lint` read (`crate::queries`).
pub use crate::queries::ENGINE_REFERENCES;

/// `(language, url)` of the reference for an engine `code`, when it is a query code.
pub fn engine_reference(code: &str) -> Option<(&'static str, &'static str)> {
    ENGINE_REFERENCES
        .iter()
        .find(|(prefix, _, _)| code.starts_with(prefix))
        .map(|(_, language, url)| (*language, *url))
}

/// The style of a severity's header and underline.
fn severity_style(severity: Severity) -> Style {
    match severity {
        Severity::Error => AnsiColor::Red.on_default().bold(),
        Severity::Warning => AnsiColor::Yellow.on_default().bold(),
        Severity::Note => AnsiColor::Blue.on_default().bold(),
    }
}

fn note_style(label: &str) -> Style {
    match label {
        "help" | "fix" => AnsiColor::Cyan.on_default().bold(),
        "note" => AnsiColor::Blue.on_default().bold(),
        _ => Style::new().bold(),
    }
}

fn gutter_style() -> Style {
    AnsiColor::Blue.on_default()
}

/// What a path keeps unencoded in a link or a SARIF URI: the RFC 3986
/// unreserved characters (letters, digits, `_.-~`) and the `/` separator.
/// SARIF readers compare these URIs as text, so the set is part of the
/// report's contract.
pub const PATH_SAFE: &AsciiSet = &NON_ALPHANUMERIC
    .remove(b'_')
    .remove(b'.')
    .remove(b'-')
    .remove(b'~')
    .remove(b'/');

/// [`PATH_SAFE`] and `:`, for an editor link's `path:line:column`.
pub const EDITOR_SAFE: &AsciiSet = &PATH_SAFE.remove(b':');

/// The OSC 8 target for a location: `file://` unless the editor can open a line.
///
/// `OPENTIDE_LINKS` picks the scheme; otherwise `vscode://` when
/// `TERM_PROGRAM=vscode` (Cursor reports it as well), else `file://`.
pub fn link_url(
    file_path: &Path,
    line: Option<usize>,
    column: Option<usize>,
    cwd: &Path,
    env: &Env,
) -> Option<String> {
    let requested = env
        .get("OPENTIDE_LINKS")
        .unwrap_or_default()
        .trim()
        .to_lowercase();
    let scheme = if LINK_SCHEMES.contains(&requested.as_str()) {
        requested
    } else if env.get("TERM_PROGRAM").unwrap_or_default().to_lowercase() == "vscode" {
        "vscode".to_owned()
    } else {
        "file".to_owned()
    };
    if scheme == "none" {
        return None;
    }
    let absolute = if file_path.is_absolute() {
        file_path.to_path_buf()
    } else {
        cwd.join(file_path)
    };
    let posix = absolute.to_string_lossy().replace('\\', "/");
    if scheme == "file" {
        let posix = if posix.starts_with('/') {
            posix
        } else {
            format!("/{posix}")
        };
        return Some(format!("file://{}", utf8_percent_encode(&posix, PATH_SAFE)));
    }
    let mut target = utf8_percent_encode(&posix, EDITOR_SAFE).to_string();
    if let Some(line) = line {
        target.push_str(&format!(":{line}"));
        if let Some(column) = column {
            target.push_str(&format!(":{column}"));
        }
    }
    Some(format!(
        "{scheme}://file/{}",
        target.trim_start_matches('/')
    ))
}

/// Blanks that reach `column` in `source` as the terminal draws it: tabs kept,
/// so they expand to the same stop, and a wide character as many spaces as its cells.
pub fn underline_offset(source: &str, column: usize) -> String {
    let prefix: String = source.chars().take(column.saturating_sub(1)).collect();
    let mut parts = prefix.split('\t');
    let mut out = " ".repeat(parts.next().map_or(0, cell_len));
    for part in parts {
        out.push('\t');
        out.push_str(&" ".repeat(cell_len(part)));
    }
    out
}

/// The longest message a frame's headline shows, in characters.
pub const MAX_MESSAGE: usize = 500;

/// The longest source line a frame shows whole, in characters.
const MAX_SOURCE: usize = 400;

/// `text` cut to `limit` characters, `…` marking the cut.
pub fn shortened(text: &str, limit: usize) -> std::borrow::Cow<'_, str> {
    if text.chars().nth(limit).is_some() {
        let kept: String = text.chars().take(limit).collect();
        format!("{kept}…").into()
    } else {
        text.into()
    }
}

/// How a window moved a line's columns: the first character shown, and
/// whether a `…` stands before it.
#[derive(Clone, Copy, Debug)]
struct Shift {
    start: usize,
    marked: bool,
}

impl Shift {
    /// Column `column` (from 1) of the whole line, in the window: inside
    /// it, or just past its end.
    fn column(self, column: usize) -> usize {
        column.saturating_sub(self.start).max(1) + usize::from(self.marked)
    }
}

/// [`MAX_SOURCE`] characters of `line` around `column` (from 1), with `…`
/// where the line goes on, and the shift of its columns.
fn window(line: &str, column: usize) -> (String, Shift) {
    let chars: Vec<char> = line.chars().collect();
    let start = column
        .saturating_sub(1)
        .min(chars.len())
        .saturating_sub(MAX_SOURCE / 4);
    let end = (start + MAX_SOURCE).min(chars.len());
    let start = end.saturating_sub(MAX_SOURCE).min(start);
    let mut shown = String::new();
    if start > 0 {
        shown.push('…');
    }
    shown.extend(&chars[start..end]);
    if end < chars.len() {
        shown.push('…');
    }
    (
        shown,
        Shift {
            start,
            marked: start > 0,
        },
    )
}

/// The cell a terminal reaches after writing `text` from cell `from`: a tab
/// moves to the next stop of 8, as [`Text::expand_tabs`] expands it.
pub fn expanded_end(text: &str, from: usize) -> usize {
    let mut parts = text.split('\t');
    let first = from + parts.next().map_or(0, cell_len);
    parts.fold(first, |cell, part| (cell / 8 + 1) * 8 + cell_len(part))
}

/// The path to show: relative to `cwd` when inside it, else the workspace path.
pub fn display_path(diagnostic: &Diagnostic, cwd: &Path) -> Option<String> {
    let Some(file_path) = &diagnostic.file_path else {
        return diagnostic.path.clone();
    };
    let shown = relative_path(file_path, Some(cwd));
    if Path::new(&shown).is_absolute()
        && let Some(path) = &diagnostic.path
    {
        return Some(path.clone());
    }
    Some(shown)
}

fn location(diagnostic: &Diagnostic, cwd: &Path) -> Option<String> {
    let mut shown = display_path(diagnostic, cwd)?;
    if let Some(line) = diagnostic.line {
        shown.push_str(&format!(":{line}"));
        if let Some(column) = diagnostic.column {
            shown.push_str(&format!(":{column}"));
        }
    }
    Some(shown)
}

fn notes(diagnostic: &Diagnostic) -> Vec<(String, String)> {
    let mut notes = diagnostic.notes.clone();
    if let Some(help) = diagnostic.help.as_deref().filter(|help| !help.is_empty()) {
        notes.push(("help".to_owned(), help.to_owned()));
    } else if let Some(fix) = diagnostic.fix.as_ref().filter(|fix| !fix.edits.is_empty()) {
        let values: Vec<String> = fix
            .edits
            .iter()
            .map(|edit| format!("{:?}", edit.replacement))
            .collect();
        notes.push((
            "fix".to_owned(),
            format!("replace with {}", values.join(", ")),
        ));
    }
    notes
}

/// `location` in at most `room` cells, its middle folders replaced by `…`.
///
/// Keeps the first folder, the file name and the `:line:col`; cuts the middle
/// of what is left only when even that is too long.
pub fn shorten_path(location: &str, room: usize) -> String {
    if cell_len(location) <= room || room < 1 {
        return location.to_owned();
    }
    let parts: Vec<&str> = location.split('/').collect();
    if parts.len() > 2 {
        let mut kept: Vec<&str> = vec![parts[parts.len() - 1]];
        for part in parts[1..parts.len() - 1].iter().rev() {
            let mut candidate = vec![parts[0], "…", part];
            candidate.extend(&kept);
            if cell_len(&candidate.join("/")) > room {
                break;
            }
            kept.insert(0, part);
        }
        let mut shortened = vec![parts[0], "…"];
        shortened.extend(&kept);
        let shortened = shortened.join("/");
        if cell_len(&shortened) <= room {
            return shortened;
        }
    }
    let head = ((room.saturating_sub(1)) / 3).max(1);
    let tail = room.saturating_sub(1).saturating_sub(head).max(1);
    // Cut by cells, at grapheme boundaries: the start and the end of
    // `location` that fit in `head` and `tail` cells.
    fn within<'a>(cells: usize, graphemes: impl Iterator<Item = &'a str>) -> Vec<&'a str> {
        let mut used = 0;
        graphemes
            .take_while(|grapheme| {
                used += cell_len(grapheme);
                used <= cells
            })
            .collect()
    }
    let head_text: String = within(head, location.graphemes(true)).concat();
    let mut tail_parts = within(tail, location.graphemes(true).rev());
    tail_parts.reverse();
    let tail_text = tail_parts.concat();
    format!("{head_text}…{tail_text}")
}

/// A file's styled spans, by line.
type ByLine = HashMap<usize, Vec<(usize, usize, Style)>>;

/// The engine's highlight tokens for each file a frame shows, YAML and queries
/// alike, read once per file.
/// A file the engine cannot read is shown without colour: highlighting never
/// fails a command.
#[derive(Debug, Default)]
pub struct QueryHighlighter {
    files: HashMap<PathBuf, ByLine>,
}

impl QueryHighlighter {
    fn read(path: &Path, sources: &mut dyn Sources) -> ByLine {
        let mut by_line = ByLine::new();
        let Some(language) = language_of(path) else {
            return by_line;
        };
        let Some(text) = sources.text(path) else {
            return by_line;
        };
        // As a text file is read: every line break a `\n`.
        let text = opentide_core::text::universal_newlines(text);
        let bounds = opentide_core::text::line_bounds(&text);
        for (run, style) in code::runs(&text, language) {
            let (first, column) = position(&text, &bounds, run.start);
            let (last, end_column) = position(&text, &bounds, run.end);
            // A run over several lines (a folded description, a block
            // comment) colours its part of each.
            for line in first..=last {
                let start = if line == first { column } else { 1 };
                let end = if line == last { end_column } else { usize::MAX };
                by_line.entry(line).or_default().push((start, end, style));
            }
        }
        by_line
    }
}

/// The 1-based line and code-point column of byte `offset` in `text`, whose
/// lines are `bounds` ([`opentide_core::text::line_bounds`]: `\n`, `\r\n` and
/// a lone `\r` end a line, as LSP 3.17 has it). An offset inside a line break
/// reads as the end of its line's content.
fn position(text: &str, bounds: &[(usize, usize)], offset: usize) -> (usize, usize) {
    let offset = text.floor_char_boundary(offset);
    // The last line that starts at or before `offset`; `bounds` is never
    // empty and starts at 0.
    let index = bounds
        .partition_point(|&(start, _)| start <= offset)
        .saturating_sub(1);
    let (start, end) = bounds.get(index).copied().unwrap_or((0, 0));
    let head = opentide_core::text::cut(text, start, offset.min(end).max(start));
    (index + 1, head.chars().count() + 1)
}

/// `opentide-yaml` for an object file, a query language for its extension.
fn language_of(path: &Path) -> Option<opentide_analysis::LanguageId> {
    let extension = path.extension()?.to_str()?;
    if matches!(extension.to_ascii_lowercase().as_str(), "yaml" | "yml") {
        return Some(opentide_analysis::LanguageId::TideYaml);
    }
    opentide_analysis::LanguageId::from_extension(extension)
}

impl QueryHighlighter {
    /// The `(column, end_column, style)` spans of line `line` (1-based) of
    /// `path`, whose text `sources` holds: 1-based code points.
    pub fn styles(
        &mut self,
        path: &Path,
        line: usize,
        sources: &mut dyn Sources,
    ) -> Vec<(usize, usize, Style)> {
        self.files
            .entry(path.to_path_buf())
            .or_insert_with(|| QueryHighlighter::read(path, sources))
            .get(&line)
            .cloned()
            .unwrap_or_default()
    }
}

/// `diagnostic` with its place moved to the end of the file when its line is
/// the one right after the last the file has: a parser that reaches the end
/// of the stream inside a value (`name: [`) reports that line, which has no
/// text to draw. The frame then shows the last line with the marker one
/// column past its last character, as rustc does for an unexpected end of
/// file. `None` when the line exists, the file cannot be read or it is empty.
/// A line further past the end is no end-of-file position (the finding is
/// stale or wrong), so it is drawn as reported, with no source row.
/// Only the source rows move: the headline's location, the `--json` document,
/// SARIF and the CI sinks keep the finding's own `line` and `column`.
fn at_end_of_file(diagnostic: &Diagnostic, sources: &mut dyn Sources) -> Option<Diagnostic> {
    let (path, line) = (diagnostic.file_path.as_deref()?, diagnostic.line?);
    let lines = split_yaml_lines(sources.text(path)?);
    let last = lines.last()?;
    if line != lines.len() + 1 {
        return None;
    }
    let mut moved = diagnostic.clone();
    moved.line = Some(lines.len());
    moved.column = Some(last.chars().count() + 1);
    moved.end_line = None;
    moved.end_column = None;
    Some(moved)
}

/// The gutter of a frame: the line number, right-aligned to the widest one,
/// then the bar.
struct Gutter {
    width: usize,
    /// Blank, as wide as a numbered gutter without its bar.
    pad: String,
    blue: Style,
}

impl Gutter {
    fn new(width: usize) -> Self {
        Self {
            width,
            pad: " ".repeat(width + 1),
            blue: gutter_style(),
        }
    }

    /// A row's gutter: with the line `number`, or blank.
    fn row(&self, number: Option<usize>) -> Text {
        let width = self.width;
        let mut text = Text::default();
        match number {
            Some(number) => text.append(&format!("{number:>width$} "), &self.blue),
            None => text.append(&self.pad, &self.blue),
        };
        text.append(glyphs::FRAME_BAR, &self.blue);
        text
    }
}

/// The finding's source line, as it is shown, and how far its columns moved.
/// A long line is shown as a window around the column (B22: a 989 KB line
/// printed whole, then a caret line of as many spaces): the shift is how far
/// the columns moved.
fn shown_source(
    diagnostic: &Diagnostic,
    sources: &mut dyn Sources,
) -> (Option<String>, Option<Shift>) {
    let source = match (&diagnostic.file_path, diagnostic.line) {
        (Some(path), Some(line)) => sources.line(path, line),
        _ => None,
    };
    match source {
        Some(text) if text.chars().count() > MAX_SOURCE => {
            let (shown, shift) = window(&text, diagnostic.column.unwrap_or(1));
            (Some(shown), Some(shift))
        }
        other => (other, None),
    }
}

impl Frames {
    /// The lines of one diagnostic's frame.
    pub fn diagnostic_lines(
        &self,
        diagnostic: &Diagnostic,
        sources: &mut dyn Sources,
        styles: Option<&mut QueryHighlighter>,
    ) -> Vec<Text> {
        // The headline's location stays where the finding is (the `✗` line,
        // the message and `--json` say the same); the source rows are drawn
        // at the end of the file when that is where it points.
        let reported = diagnostic;
        let moved = at_end_of_file(diagnostic, sources);
        let diagnostic = moved.as_ref().unwrap_or(diagnostic);
        let style = severity_style(diagnostic.severity);
        let mut lines = self.headline(diagnostic, &style);

        let (source, shift) = shown_source(diagnostic, sources);
        let width = match (&source, diagnostic.line) {
            (Some(_), Some(line)) if line > 0 => line.to_string().len(),
            _ => 1,
        };
        let gutter = Gutter::new(width);
        let notes = notes(diagnostic);

        if let Some(location) = location(reported, &self.cwd) {
            let framed = source.is_some() || !notes.is_empty();
            lines.push(self.location_row(reported, &location, framed, &gutter));
        }

        if let (Some(source), Some(number)) = (&source, diagnostic.line) {
            lines.push(gutter.row(None));
            lines.extend(
                self.source_rows(diagnostic, source, number, shift, &gutter, sources, styles),
            );
            if let Some(column) = diagnostic.column {
                lines.extend(
                    self.underline_rows(diagnostic, source, column, shift, &gutter, &style),
                );
            }
            if !notes.is_empty() {
                lines.push(gutter.row(None));
            }
        }

        lines.extend(self.note_rows(diagnostic, &notes, &gutter));
        lines
    }

    /// The `error[code]: message` rows: a line break in the message continues
    /// it on an indented row, so no printed line starts with text from a
    /// file; wrapped at the terminal's width.
    fn headline(&self, diagnostic: &Diagnostic, style: &Style) -> Vec<Text> {
        let bold = Style::new().bold();
        let mut header = Text::default();
        header.append(
            &format!("{}[{}]", diagnostic.severity.as_str(), diagnostic.code),
            style,
        );
        header.append(": ", &bold);
        self.append_message(
            &mut header,
            &shortened(&diagnostic.message, MAX_MESSAGE),
            &bold,
            diagnostic,
        );
        let mut lines = Vec::new();
        for (index, part) in header.split_lines().into_iter().enumerate() {
            let mut row = if index == 0 {
                Text::default()
            } else {
                Text::plain("  ")
            };
            row.append_text(&part);
            match self.columns {
                Some(columns) if columns > 0 => {
                    lines.extend(row.wrap(columns, &Text::plain("  ")));
                }
                _ => lines.push(row),
            }
        }
        lines
    }

    /// Adds `text`, with the code it quotes highlighted where the frame has
    /// colours, in the language of the finding.
    fn append_message(&self, line: &mut Text, text: &str, base: &Style, diagnostic: &Diagnostic) {
        if self.highlight {
            let language = code::finding_language(&diagnostic.code);
            code::append_message(line, text, base, language);
        } else {
            line.append(text, base);
        }
    }

    /// The `--> path:line:column` row, a hyperlink where links are on;
    /// `framed` where source rows or notes follow.
    fn location_row(
        &self,
        reported: &Diagnostic,
        location: &str,
        framed: bool,
        gutter: &Gutter,
    ) -> Text {
        let opener = if framed {
            glyphs::FRAME_OPEN
        } else {
            glyphs::FRAME_ONLY
        };
        let mut line = Text::plain(&gutter.pad);
        line.append(opener, &gutter.blue);
        line.push_str(" ");
        let url = if self.links {
            reported.file_path.as_deref().and_then(|path| {
                link_url(path, reported.line, reported.column, &self.cwd, &self.env)
            })
        } else {
            None
        };
        // `␤`: a file name's line break stays on its row.
        let mut shown = location.replace('\n', "\u{2424}");
        if let Some(columns) = self.columns.filter(|columns| *columns > 0) {
            shown = shorten_path(&shown, columns.saturating_sub(line.cell_len()));
        }
        match url {
            Some(url) => line.append_link(&shown, url),
            None => line.push_str(&shown),
        };
        line
    }

    /// The finding's line, with the line before it where that is not blank;
    /// both coloured as the engine's highlighter has them.
    #[expect(
        clippy::too_many_arguments,
        reason = "the frame's pieces: the finding and its line, the gutter, the sources and the colours"
    )]
    fn source_rows(
        &self,
        diagnostic: &Diagnostic,
        source: &str,
        number: usize,
        shift: Option<Shift>,
        gutter: &Gutter,
        sources: &mut dyn Sources,
        mut styles: Option<&mut QueryHighlighter>,
    ) -> Vec<Text> {
        let file = diagnostic.file_path.clone();
        let previous = match (&file, number) {
            (Some(path), number) if number > 1 => sources.line(path, number - 1),
            _ => None,
        };
        let mut source_text = |text: &str, line_number: usize| -> Text {
            // The finding's own line is cut already ([`window`]), and any
            // other long one is cut here: its colours move with it.
            let target = line_number == number;
            let (text, shift) = if !target && text.chars().count() > MAX_SOURCE {
                let (shown, shift) = window(text, 1);
                (shown, Some(shift))
            } else {
                (text.to_owned(), shift.filter(|_| target))
            };
            let text = text.trim_end();
            let mut line = Text::plain(&format!(" {text}"));
            if let (Some(styles), Some(path)) = (styles.as_deref_mut(), &file) {
                let last = text.chars().count();
                for (column, end_column, span_style) in
                    styles.styles(path, line_number, &mut *sources)
                {
                    // One cell in: the source starts after the gutter's blank. A run
                    // outside the part shown is left empty, which styles nothing.
                    let (column, end_column) = match shift {
                        Some(shift) => (shift.column(column), shift.column(end_column)),
                        None => (column, end_column),
                    };
                    line.stylize(&span_style, column, end_column.min(last + 1));
                }
            }
            line
        };
        let mut lines = Vec::new();
        if let Some(previous) = previous.filter(|text| !text.trim().is_empty()) {
            let mut row = gutter.row(Some(number - 1));
            row.append_text(&source_text(&previous, number - 1));
            lines.push(row);
        }
        let mut row = gutter.row(Some(number));
        row.append_text(&source_text(source, number));
        lines.push(row);
        lines
    }

    /// The underline below the finding's span and its label: on the same
    /// row where it fits, else on the next, and each further line of the
    /// label on a row of its own.
    fn underline_rows(
        &self,
        diagnostic: &Diagnostic,
        source: &str,
        column: usize,
        shift: Option<Shift>,
        gutter: &Gutter,
        style: &Style,
    ) -> Vec<Text> {
        let mut lines = Vec::new();
        let end = diagnostic
            .single_line_end()
            .unwrap_or(column.saturating_add(1));
        let (column, end) = match shift {
            Some(shift) => (shift.column(column), shift.column(end)),
            None => (column, end),
        };
        let start = column.saturating_sub(1);
        let marked: String = source
            .chars()
            .skip(start)
            .take(end.saturating_sub(1).saturating_sub(start))
            .collect();
        // Measured as the terminal shows the row: the source starts one
        // cell after the gutter, and a tab reaches the next stop of 8.
        let from = gutter.row(None).cell_len() + 1;
        let prefix: String = source.chars().take(start).collect();
        let span_start = expanded_end(&prefix, from);
        let length = if marked.is_empty() {
            end.saturating_sub(column)
        } else {
            expanded_end(&marked, span_start) - span_start
        }
        .max(1);
        let mut row = gutter.row(None);
        row.push_str(&format!(" {}", underline_offset(source, column)));
        row.append(&glyphs::UNDERLINE.repeat(length), style);
        let label_lines: Vec<&str> = diagnostic
            .label
            .as_deref()
            .filter(|label| !label.is_empty())
            .map(|label| label.split('\n').collect())
            .unwrap_or_default();
        if let Some(label) = label_lines.first() {
            match self.columns {
                Some(columns) if columns > 0 && row.cell_len() + 1 + cell_len(label) > columns => {
                    // Past the edge the terminal would break the label
                    // mid-word: it goes on the next row, under the
                    // underline when it fits there.
                    lines.push(row);
                    row = gutter.row(None);
                    let mut offset = underline_offset(source, column);
                    if row.cell_len() + 1 + cell_len(&offset) + cell_len(label) > columns {
                        offset = String::new();
                    }
                    row.push_str(&format!(" {offset}"));
                    self.append_message(&mut row, label, style, diagnostic);
                }
                _ => {
                    row.append(" ", style);
                    self.append_message(&mut row, label, style, diagnostic);
                }
            }
        }
        // The label's further lines, each on its own row under the first.
        for part in label_lines.iter().skip(1) {
            lines.push(row);
            row = gutter.row(None);
            row.push_str(&format!(" {}", underline_offset(source, column)));
            self.append_message(&mut row, part, style, diagnostic);
        }
        lines.push(row);
        lines
    }

    /// The `= note:` and `= help:` rows below the frame, a line break in one
    /// continuing it under its text.
    fn note_rows(
        &self,
        diagnostic: &Diagnostic,
        notes: &[(String, String)],
        gutter: &Gutter,
    ) -> Vec<Text> {
        let mut lines = Vec::new();
        let (pad, blue) = (&gutter.pad, &gutter.blue);
        let count = notes.len();
        for (index, (label, text)) in notes.iter().enumerate() {
            let last = index + 1 == count;
            let mut row = Text::plain(pad);
            row.append(
                if last {
                    glyphs::FRAME_CLOSE
                } else {
                    glyphs::FRAME_NOTE
                },
                blue,
            );
            row.push_str(" ");
            row.append(&format!("{label}:"), &note_style(label));
            let lead = row.cell_len() + 1;
            row.push_str(" ");
            self.append_message(&mut row, text, &Style::new(), diagnostic);
            // Continuation lines keep the frame's bar and start under the text.
            let mut indent = Text::plain(pad);
            indent.append(if last { " " } else { glyphs::FRAME_BAR }, blue);
            let fill = lead.saturating_sub(indent.cell_len());
            indent.push_str(&" ".repeat(fill));
            // A line break in the note continues it on such a line too.
            for (index, part) in row.split_lines().into_iter().enumerate() {
                let part = if index == 0 {
                    part
                } else {
                    let mut continued = indent.clone();
                    continued.append_text(&part);
                    continued
                };
                match self.columns.filter(|columns| *columns > 0) {
                    Some(columns) => lines.extend(part.wrap(columns, &indent)),
                    None => lines.push(part),
                }
            }
        }
        lines
    }

    /// Every diagnostic as a frame, a blank line after each one, as the stream gets
    /// it. `quiet` keeps errors only.
    pub fn render(
        &self,
        diagnostics: &[Diagnostic],
        sources: &mut dyn Sources,
        quiet: bool,
    ) -> String {
        self.render_notes(diagnostics, sources, quiet, true).0
    }

    /// [`Frames::render`], and with `notes` false without the notes (a
    /// missing optional field, say): `validate`, `lint` and `validate query`
    /// leave them out without `--verbose`. Also how many notes it left out,
    /// for [`crate::commands::Terminal::hidden_notes_step`].
    pub fn render_notes(
        &self,
        diagnostics: &[Diagnostic],
        sources: &mut dyn Sources,
        quiet: bool,
        notes: bool,
    ) -> (String, usize) {
        let shown: Vec<&Diagnostic> = diagnostics
            .iter()
            .filter(|item| shows(item.severity, quiet, notes))
            .collect();
        let hidden = if notes || quiet {
            0
        } else {
            diagnostics.len() - shown.len()
        };
        let mut highlighter = QueryHighlighter::default();
        let mut out = String::new();
        for diagnostic in sort_diagnostics(shown) {
            let styles: Option<&mut QueryHighlighter> = if self.highlight {
                Some(&mut highlighter)
            } else {
                None
            };
            for mut line in self.diagnostic_lines(diagnostic, sources, styles) {
                line.expand_tabs();
                out.push_str(&line.render(self.colour, self.links));
                out.push('\n');
            }
            out.push('\n');
        }
        (out, hidden)
    }
}

/// Whether a finding of `severity` prints (`shows`): `quiet` keeps errors,
/// `notes` false leaves out notes.
fn shows(severity: Severity, quiet: bool, notes: bool) -> bool {
    if quiet {
        return severity == Severity::Error;
    }
    notes || severity != Severity::Note
}

/// A unified diff (`validate --fix --dry-run`), then a blank line: the sign of
/// a changed line green or red and its code highlighted as the file's
/// language, the lines around it dimmed.
pub fn render_diff(diff: &str, colour: Colour) -> String {
    if diff.is_empty() {
        return String::new();
    }
    let mut out = String::new();
    let mut language = None;
    let lines: Vec<&str> = diff.lines().collect();
    let mut index = 0;
    while let Some(&raw) = lines.get(index) {
        if raw.starts_with("@@") {
            // The hunk's lines are read together: a line alone does not say
            // whether it is inside a block scalar.
            let hunk = &lines[index + 1..];
            let count = hunk
                .iter()
                .position(|line| line.starts_with("@@") || line.starts_with("--- "))
                .unwrap_or(hunk.len());
            write_line(
                &mut out,
                Text::styled(raw, &AnsiColor::Cyan.on_default()),
                colour,
            );
            for line in hunk_lines(&hunk[..count], language) {
                write_line(&mut out, line, colour);
            }
            index += count + 1;
            continue;
        }
        if let Some(path) = raw.strip_prefix("+++ ") {
            language = language_of(Path::new(path.trim_end()));
        }
        let style = if raw.starts_with("+++") || raw.starts_with("---") {
            Style::new().bold()
        } else {
            Style::new()
        };
        write_line(&mut out, Text::styled(raw, &style), colour);
        index += 1;
    }
    out.push('\n');
    out
}

fn write_line(out: &mut String, mut line: Text, colour: Colour) {
    line.expand_tabs();
    out.push_str(&line.render(colour, false));
    out.push('\n');
}

/// The lines of one hunk. Each side is highlighted as a text of its own, the
/// removed lines in the old one and the others in the new one.
fn hunk_lines(hunk: &[&str], language: Option<opentide_analysis::LanguageId>) -> Vec<Text> {
    let side = |skipped: char| -> Vec<Text> {
        let text: Vec<&str> = hunk
            .iter()
            .filter(|line| !line.starts_with([skipped, '\\']))
            .map(|line| line.get(1..).unwrap_or_default())
            .collect();
        match language {
            Some(language) => code::block(&text.join("\n"), Some(language)).split_lines(),
            None => text.into_iter().map(Text::plain).collect(),
        }
    };
    let (mut old, mut new) = (side('+').into_iter(), side('-').into_iter());
    hunk.iter()
        .map(|raw| {
            let (sign, body) = match raw.chars().next() {
                Some('-') => (AnsiColor::Red.on_default().bold(), old.next()),
                Some('+') => (AnsiColor::Green.on_default().bold(), new.next()),
                Some('\\') => return Text::styled(raw, &Style::new().dimmed()),
                // Both sides hold it.
                _ => {
                    old.next();
                    (Style::new(), new.next())
                }
            };
            let mut line = Text::styled(raw.get(..1).unwrap_or_default(), &sign);
            line.append_text(&body.unwrap_or_default());
            if sign.is_plain() {
                line.stylize(&Style::new().dimmed(), 0, line.len());
            }
            line
        })
        .collect()
}

/// One value `validate --fix` replaced.
#[derive(Clone, Debug)]
pub struct FixedValue {
    /// The file, absolute.
    pub file_path: PathBuf,
    /// The workspace path, shown when the file is outside the current directory.
    pub path: String,
    /// 1-based.
    pub line: usize,
    /// 1-based, code points.
    pub column: usize,
    /// The value before.
    pub before: String,
    /// The value after.
    pub after: String,
}

/// `fixed: objects/rules/x.yaml:8:8 "clearr" → "clear"`, one line per value replaced.
pub fn render_fixed(changes: &[FixedValue], cwd: &Path, colour: Colour) -> String {
    if changes.is_empty() {
        return String::new();
    }
    let mut out = String::new();
    for change in changes {
        let mut shown = relative_path(&change.file_path, Some(cwd));
        if Path::new(&shown).is_absolute() {
            shown.clone_from(&change.path);
        }
        let mut line = Text::default();
        line.append("fixed:", &AnsiColor::Green.on_default().bold());
        line.push_str(&format!(" {shown}:{}:{} ", change.line, change.column));
        line.append(
            &format!("{:?}", change.before),
            &AnsiColor::Red.on_default(),
        );
        line.push_str(&format!(" {} ", glyphs::NEXT));
        line.append(
            &format!("{:?}", change.after),
            &AnsiColor::Green.on_default(),
        );
        out.push_str(&line.render(colour, false));
        out.push('\n');
    }
    out.push('\n');
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::render::diagnostic::MemorySources;

    const FAMILY: &str = "\u{1f468}\u{200d}\u{1f469}\u{200d}\u{1f467}";
    const HEART: &str = "\u{2764}\u{fe0f}";

    #[test]
    fn the_underline_reaches_a_column_past_an_emoji_sequence_in_its_cells() {
        // The family is five characters and two cells; the heart two and two.
        assert_eq!(underline_offset(&format!("{FAMILY} x"), 7), "   ");
        assert_eq!(underline_offset(&format!("{HEART}x"), 3), "  ");
        // A column inside the sequence counts the part before it.
        assert_eq!(underline_offset(&format!("{FAMILY}x"), 2), "  ");
        // A tab stays a tab, the text around it in cells.
        assert_eq!(underline_offset(&format!("{FAMILY}\tx"), 7), "  \t");
    }

    #[test]
    fn the_end_cell_counts_an_emoji_sequence_as_the_terminal_draws_it() {
        assert_eq!(expanded_end(FAMILY, 0), 2);
        assert_eq!(expanded_end(HEART, 3), 5);
        // Two cells, then the tab stop at 8, then `x`.
        assert_eq!(expanded_end(&format!("{FAMILY}\tx"), 0), 9);
    }

    #[test]
    fn a_shortened_path_fits_its_room_and_never_cuts_an_emoji_sequence() {
        let location = format!("{FAMILY}{FAMILY}{FAMILY}/{HEART}{HEART}/file.rs:1:1");
        // Below 3 cells nothing is left of the head, the `…` and the tail.
        for room in 3..location.chars().count() {
            let shown = shorten_path(&location, room);
            assert!(cell_len(&shown) <= room, "{room}: {shown}");
            // Whole sequences only: a ZWJ always has a character on both sides.
            assert!(!shown.starts_with('\u{200d}') && !shown.ends_with('\u{200d}'));
            assert_eq!(shown.matches('\u{200d}').count() % 2, 0, "{room}: {shown}");
            assert_eq!(shown.matches('\u{fe0f}').count() % 2, 0, "{room}: {shown}");
        }
    }

    #[test]
    fn paths_are_percent_encoded_for_links() {
        assert_eq!(
            utf8_percent_encode("/a b#c/名.yaml", PATH_SAFE).to_string(),
            "/a%20b%23c/%E5%90%8D.yaml"
        );
        assert_eq!(utf8_percent_encode("C:/x", EDITOR_SAFE).to_string(), "C:/x");
    }

    #[test]
    fn link_schemes() {
        let cwd = Path::new("/ws");
        let at = |pairs: &[(&str, &str)]| {
            link_url(
                Path::new("/ws/a b.yaml"),
                Some(3),
                Some(4),
                cwd,
                &Env::from_pairs(pairs.iter().copied()),
            )
        };
        assert_eq!(at(&[]).as_deref(), Some("file:///ws/a%20b.yaml"));
        assert_eq!(
            at(&[("TERM_PROGRAM", "vscode")]).as_deref(),
            Some("vscode://file/ws/a%20b.yaml:3:4")
        );
        assert_eq!(
            at(&[("OPENTIDE_LINKS", " Cursor ")]).as_deref(),
            Some("cursor://file/ws/a%20b.yaml:3:4")
        );
        assert_eq!(at(&[("OPENTIDE_LINKS", "none")]), None);
        assert_eq!(
            link_url(Path::new("rel.yaml"), None, None, cwd, &Env::default()).as_deref(),
            Some("file:///ws/rel.yaml")
        );
    }

    #[test]
    fn shorten_and_wrap() {
        assert_eq!(
            shorten_path("a/b/c/d/file.yaml:1:2", 19),
            "a/…/d/file.yaml:1:2"
        );
        assert_eq!(
            shorten_path("a/b/c/d/file.yaml:1:2", 18),
            "a/…/file.yaml:1:2"
        );
        assert_eq!(shorten_path("abcdefghijkl", 7), "ab…ijkl");
        assert_eq!(shorten_path("short", 10), "short");
        let lines = &Text::plain("aaa bbb/ccc/ddd").wrap(6, &Text::plain("  "));
        let plain: Vec<String> = lines.iter().map(Text::as_plain).collect();
        assert_eq!(plain, ["aaa", "  bbb/", "  ccc/", "  ddd"]);
        let lines = &Text::plain("abcdefghij").wrap(4, &Text::plain(" "));
        let plain: Vec<String> = lines.iter().map(Text::as_plain).collect();
        assert_eq!(plain, ["abcd", " efg", " hij"]);
    }

    #[test]
    fn tabs_and_wide_characters_are_underlined_by_cells() {
        assert_eq!(underline_offset("\t名x", 4), "\t   ");
        assert_eq!(
            engine_reference("cql_parse"),
            Some((
                "CQL",
                "https://library.humio.com/crowdstrike-query-language/"
            ))
        );
        // 0.28.1: the Graylog dialect's warnings have their reference, so
        // `lint` keeps them (`graylog_analyzed_field`, `graylog_regex_operator`).
        assert_eq!(
            engine_reference("graylog_analyzed_field").map(|(language, _)| language),
            Some("Graylog search query")
        );
        assert_eq!(engine_reference("vocab_unknown"), None);
        assert_eq!(
            engine_reference("yara_slow_pattern").map(|(language, _)| language),
            Some("YARA rule")
        );
        // 0.28.1's reference page, word for word.
        assert_eq!(
            engine_reference("exabeam_unknown_value"),
            Some((
                "Exabeam Query Language",
                "https://docs.exabeam.com/en/exa-search/all/search-guide/performing-searches/advanced-search/query-syntax.html"
            ))
        );
        assert_eq!(place("ab\ncd", 4), (2, 2));
    }

    /// `notes` false leaves the notes out and counts them; `quiet` keeps
    /// errors only and hides nothing it would count (opentide 0.28.1).
    #[test]
    fn notes_print_only_when_asked_and_are_counted_when_left_out() {
        let frames = Frames {
            colour: Colour::None,
            links: false,
            columns: None,
            highlight: false,
            cwd: std::env::temp_dir(),
            env: Env::default(),
        };
        let found = [
            Diagnostic::new("e", Severity::Error, "broken"),
            Diagnostic::new("w", Severity::Warning, "style"),
            Diagnostic::new("n1", Severity::Note, "optional one"),
            Diagnostic::new("n2", Severity::Note, "optional two"),
        ];
        let mut sources = super::super::diagnostic::MemorySources::default();
        let (all, hidden) = frames.render_notes(&found, &mut sources, false, true);
        assert_eq!(hidden, 0);
        assert!(
            all.contains("optional one") && all.contains("style"),
            "{all}"
        );
        assert_eq!(all, frames.render(&found, &mut sources, false));
        let (some, hidden) = frames.render_notes(&found, &mut sources, false, false);
        assert_eq!(hidden, 2);
        assert!(!some.contains("optional") && some.contains("style") && some.contains("broken"));
        let (quiet, hidden) = frames.render_notes(&found, &mut sources, true, false);
        assert_eq!(hidden, 0);
        assert!(
            quiet.contains("broken") && !quiet.contains("style"),
            "{quiet}"
        );
    }

    /// A frame of `diagnostic` over `/…/ws/a.yaml` holding `text`, at `columns`.
    fn framed(diagnostic: &mut Diagnostic, text: &str, columns: Option<usize>) -> String {
        let cwd = std::env::temp_dir().join("ws");
        let file = cwd.join("a.yaml");
        diagnostic.file_path = Some(file.clone());
        diagnostic.path = Some("a.yaml".into());
        let mut sources = super::super::diagnostic::MemorySources::default();
        sources.texts.insert(file, text.to_owned());
        let frames = Frames {
            colour: Colour::None,
            links: false,
            columns,
            highlight: false,
            cwd,
            env: Env::default(),
        };
        frames.render(std::slice::from_ref(diagnostic), &mut sources, false)
    }

    fn at(line: usize, column: usize, end_column: usize) -> Diagnostic {
        let mut item = Diagnostic::new("x", Severity::Error, "m");
        item.line = Some(line);
        item.column = Some(column);
        item.end_column = Some(end_column);
        item
    }

    #[test]
    fn a_long_line_and_a_long_message_are_shown_in_part() {
        // B22 (smoke test): a 989 KB line was printed whole, then a caret
        // line of as many spaces, and a 10,000-paren headline ran to 19 KB.
        let line = format!("{}XY{}", "a".repeat(100_000), "b".repeat(50_000));
        let mut item = at(1, 100_001, 100_003);
        item.message = format!("near `{}`", "(".repeat(10_000));
        let out = framed(&mut item, &format!("{line}\n"), None);
        assert!(out.len() < 2_000, "{} bytes", out.len());
        let lines: Vec<&str> = out.lines().collect();
        assert!(lines[0].ends_with('…'), "{}", lines[0]);
        let source = lines.iter().find(|row| row.starts_with("1 │")).unwrap();
        assert!(source.contains("…aaa") && source.contains("XYbbb") && source.ends_with('…'));
        // The underline is under `XY`.
        let caret = lines
            .iter()
            .position(|row| row.starts_with("1 │"))
            .map(|at| lines[at + 1])
            .unwrap();
        let under: String = source
            .chars()
            .zip(caret.chars())
            .filter(|(_, mark)| *mark == '━')
            .map(|(character, _)| character)
            .collect();
        assert_eq!(under, "XY", "{source}\n{caret}");
        // A short line is unchanged.
        let out = framed(&mut at(1, 4, 7), "k: abc\n", None);
        assert!(out.contains("1 │ k: abc\n"), "{out}");
    }

    /// The characters the underline row marks under the source row.
    fn underlined(out: &str) -> String {
        let lines: Vec<&str> = out.lines().collect();
        let at = lines.iter().position(|row| row.starts_with("1 │")).unwrap();
        lines[at]
            .chars()
            .chain(std::iter::repeat(' '))
            .zip(lines[at + 1].chars())
            .filter(|(_, mark)| *mark == '━')
            .map(|(character, _)| character)
            .collect()
    }

    #[test]
    fn a_long_line_ends_where_the_line_does_under_a_finding_at_its_end() {
        // Review of #1691: the line was cut twice, so a finding on its last
        // character was underlined under a `…`.
        let line = format!("{}(END)", "a".repeat(1_000));
        let length = line.chars().count();
        let out = framed(&mut at(1, length, length + 1), &format!("{line}\n"), None);
        let source = out.lines().find(|row| row.starts_with("1 │")).unwrap();
        assert!(source.ends_with("(END)"), "{source}");
        assert_eq!(underlined(&out), ")", "{out}");
        // At the end of the input: one cell past the last character.
        let out = framed(
            &mut at(1, length + 1, length + 2),
            &format!("{line}\n"),
            None,
        );
        let source = out.lines().find(|row| row.starts_with("1 │")).unwrap();
        assert!(source.ends_with("(END)"), "{source}");
        assert_eq!(underlined(&out), " ", "{out}");
    }

    #[test]
    fn an_underline_covers_a_tab_inside_its_span() {
        let out = framed(&mut at(1, 4, 7), "k: a\tb\n", None);
        let lines: Vec<&str> = out.lines().collect();
        assert_eq!(lines[3], "1 │ k: a        b", "{out}");
        // `a` at cell 7, the tab to the stop at 16, `b` at cell 16.
        assert_eq!(lines[4], format!("  │    {}", "━".repeat(10)), "{out}");
        // A tab before the span moves it; the span after it is one cell.
        let out = framed(&mut at(1, 3, 4), "\tk: v\n", None);
        let lines: Vec<&str> = out.lines().collect();
        assert_eq!(lines[3], "1 │     k: v");
        assert_eq!(lines[4], "  │      ━");
        assert_eq!(expanded_end("a\tb", 4), 9);
        assert_eq!(expanded_end("\t", 8), 16);
    }

    #[test]
    fn wide_text_stays_within_the_terminal() {
        let columns = 20;
        let mut item = at(1, 4, 6);
        item.message = "漢字漢字漢字漢字漢字漢字漢字 漢字 漢字漢字漢字漢字漢字漢字漢字漢字".into();
        item.label = Some("名前".into());
        item.help = Some("名前名前名前名前名前名前 名前".into());
        let out = framed(&mut item, "k: 名前\n", Some(columns));
        for line in out.lines() {
            assert!(
                cell_len(line) <= columns,
                "{line:?} is wider than {columns}:\n{out}"
            );
        }
        let lines = Text::plain("名前名前名前名前名前 x").wrap(10, &Text::plain("  "));
        let plain: Vec<String> = lines.iter().map(Text::as_plain).collect();
        assert_eq!(plain, ["名前名前名", "  前名前名", "  前 x"]);
        let shortened = shorten_path("名前名前名前名前名前名前.yaml:1:2", 9);
        assert!(cell_len(&shortened) <= 9, "{shortened}");
        assert_eq!(shortened, "名…ml:1:2");
        // A character wider than the row still moves on.
        let lines = &Text::plain("名名").wrap(1, &Text::default());
        assert_eq!(lines.len(), 2);
    }

    #[test]
    fn controls_and_line_breaks_from_a_file_never_reach_the_terminal_raw() {
        let mut item = at(1, 4, 5);
        item.message = "bad\n::error::x".into();
        item.label = Some("one\n::warning::y".into());
        item.help = Some("h\n::notice::z".into());
        let out = framed(&mut item, "k: \u{1b}[2Jv\u{9b}\n", None);
        assert!(!out.contains('\u{1b}') && !out.contains('\u{9b}'), "{out}");
        for line in out.lines() {
            assert!(!line.starts_with("::"), "{line:?}:\n{out}");
        }
        let lines: Vec<&str> = out.lines().collect();
        assert_eq!(
            lines,
            [
                "error[x]: bad",
                "  ::error::x",
                "  ╭─▶ a.yaml:1:4",
                "  │",
                "1 │ k: ␛[2Jv\u{fffd}",
                "  │    ━ one",
                "  │    ::warning::y",
                "  │",
                "  ╰─ help: h",
                "           ::notice::z",
                "",
            ]
        );
    }

    #[test]
    fn a_column_past_any_line_is_drawn_without_overflow() {
        let mut item = at(1, usize::MAX, 0);
        item.end_column = None;
        let out = framed(&mut item, "k: v\n", None);
        assert!(out.contains(&format!("a.yaml:1:{}", usize::MAX)), "{out}");
    }

    #[test]
    fn a_label_moves_to_its_own_row_only_past_the_edge() {
        let mut item = at(1, 4, 5);
        item.label = Some("ab".into());
        // `  │    ━ ab` is 11 cells.
        let fits = framed(&mut item, "k: v\n", Some(11));
        assert!(fits.lines().any(|line| line == "  │    ━ ab"), "{fits}");
        let past = framed(&mut item, "k: v\n", Some(10));
        let lines: Vec<&str> = past.lines().collect();
        let underline = lines.iter().position(|line| *line == "  │    ━");
        assert!(underline.is_some(), "{past}");
        assert_eq!(
            underline.map(|at| lines[at + 1]),
            Some("  │    ab"),
            "{past}"
        );
    }

    /// The styles the engine gives a line of a query file.
    fn styled_line(file: &str, text: &str, line: usize) -> Vec<(usize, usize, Style)> {
        let path = std::env::temp_dir().join(file);
        let mut sources = super::super::diagnostic::MemorySources::default();
        sources.texts.insert(path.clone(), text.to_owned());
        QueryHighlighter::default().styles(&path, line, &mut sources)
    }

    #[test]
    fn query_colours_land_on_code_point_columns() {
        // `é` and `名` before the tokens: two bytes and three, one column each.
        let text = "T | where Name == \"é名\" and Count > 3\n";
        let styles = styled_line("q.kql", text, 1);
        let string = styles
            .iter()
            .find(|(_, _, style)| *style == AnsiColor::Green.on_default())
            .map(|(column, end, _)| (*column, *end));
        // `"é名"` runs from column 19 up to 23 (exclusive).
        assert_eq!(string, Some((19, 23)), "{styles:?}");
        let number = styles
            .iter()
            .find(|(_, _, style)| *style == AnsiColor::Yellow.on_default())
            .map(|(column, end, _)| (*column, *end));
        assert_eq!(number, Some((36, 37)), "{styles:?}");
        // A token over two lines colours its part of each.
        let text = "T\n| where x == \"a\nb\" and y > 1\n";
        for (line, part) in [(2, (14, usize::MAX)), (3, (1, 3))] {
            let styles = styled_line("m.kql", text, line);
            let string = styles
                .iter()
                .find(|(_, _, style)| *style == AnsiColor::Green.on_default())
                .map(|(column, end, _)| (*column, *end));
            assert_eq!(string, Some(part), "line {line}: {styles:?}");
        }
        assert_eq!(place("é名\nx", "é名".len()), (1, 3));
        assert_eq!(place("é名", 1), (1, 1));
    }

    /// `position` over `text`'s own line bounds.
    fn place(text: &str, offset: usize) -> (usize, usize) {
        position(text, &opentide_core::text::line_bounds(text), offset)
    }

    #[test]
    fn a_position_is_on_the_line_and_column_the_language_server_reports() {
        // `\n`, `\r\n` and a lone `\r` each end one line, as in LSP 3.17.
        let text = "a\rbé\r\nd😀\n\ne";
        let bounds = opentide_core::text::line_bounds(text);
        assert_eq!(bounds.len(), 5, "{bounds:?}");
        for (line, &(start, end)) in bounds.iter().enumerate() {
            for (column, offset) in (start..=end)
                .filter(|&at| text.is_char_boundary(at))
                .enumerate()
            {
                assert_eq!(position(text, &bounds, offset), (line + 1, column + 1));
                // The core's inverse lands on the same byte.
                assert_eq!(
                    opentide_core::text::line_offset(text, &bounds, line, column),
                    offset
                );
            }
        }
        // Inside `\r\n`, the middle of the break reads as the line's end.
        assert_eq!(position(text, &bounds, "a\rbé\r".len()), (2, 3));
        // After the last break, an empty line.
        assert_eq!(
            position("a\r", &opentide_core::text::line_bounds("a\r"), 2),
            (2, 1)
        );
    }

    #[test]
    fn query_colours_follow_lone_carriage_returns() {
        let text = "T\r| where Name == \"x\"\r\n| take 1\r";
        let styles = styled_line("cr.kql", text, 2);
        let string = styles
            .iter()
            .find(|(_, _, style)| *style == AnsiColor::Green.on_default())
            .map(|(column, end, _)| (*column, *end));
        assert_eq!(string, Some((17, 20)), "{styles:?}");
    }

    #[test]
    fn multi_byte_text_is_shortened_and_located_by_characters() {
        // #1946: the cut and the column count characters, never bytes.
        assert_eq!(shortened("é😀ab", 2), "é😀…");
        assert_eq!(shortened("é😀", 2), "é😀");
        assert_eq!(shortened("😀", 0), "…");
        assert_eq!(shortened("", 0), "");
        let text = "😀é\né😀x\n";
        assert_eq!(place(text, text.find('x').unwrap()), (2, 3));
        // Inside `😀`: its start.
        assert_eq!(place(text, "😀é\né".len() + 2), (2, 2));
        assert_eq!(place(text, text.len()), (3, 1));
        assert_eq!(place(text, text.len() + 5), (3, 1));
    }

    /// `text` with each styled run as `⟨n;n|text⟩`, its SGR codes.
    fn runs_of(text: &str) -> String {
        text.replace("\u{1b}[0m", "⟩")
            .replace("m\u{1b}[", ";")
            .replace("\u{1b}[", "⟨")
            .replace('m', "|")
    }

    #[test]
    fn a_diff_highlights_the_files_yaml_on_both_sides() {
        let diff = "--- a/r.yaml\n+++ b/r.yaml\n@@ -1,3 +1,3 @@\n a: 1\n-tlp: Clear\n+tlp: clear\n\\ No newline at end of file\n";
        assert_eq!(
            runs_of(&render_diff(diff, Colour::Full)),
            "⟨1|--- a/r.ya|l⟩\n⟨1|+++ b/r.ya|l⟩\n⟨36|@@ -1,3 +1,3 @@⟩\n\
             ⟨2| ⟩⟨2;36|a⟩⟨2|: ⟩⟨2;33|1⟩\n\
             ⟨1;31|-⟩⟨36|tlp⟩: ⟨32|Clear⟩\n\
             ⟨1;32|+⟩⟨36|tlp⟩: ⟨32|clear⟩\n\
             ⟨2|\\ No newline at end of file⟩\n\n"
        );
        // The words are the diff's own.
        assert_eq!(render_diff(diff, Colour::None), format!("{diff}\n"));
        // A line of a hunk in no known language, and one that is not ASCII.
        assert_eq!(
            render_diff("+++ b/x.md\n@@ @@\n+é 名\n+\n", Colour::None),
            "+++ b/x.md\n@@ @@\n+é 名\n+\n\n"
        );
    }

    /// A finding of `code` on `line` of a YAML file, drawn in full colour.
    fn coloured_frame(code: &str, message: &str, text: &str, line: usize, column: usize) -> String {
        let base = std::env::temp_dir().join("ws");
        let file = base.join("rule.yaml");
        let mut sources = MemorySources::default();
        sources.texts.insert(file.clone(), text.to_owned());
        let mut diagnostic = Diagnostic::new(code, Severity::Error, message);
        diagnostic.path = Some("rule.yaml".into());
        diagnostic.file_path = Some(file);
        diagnostic.line = Some(line);
        diagnostic.column = Some(column);
        diagnostic.help = Some("write `tlp: clear`".into());
        let frames = Frames {
            colour: Colour::Full,
            links: false,
            columns: None,
            highlight: true,
            cwd: base,
            env: Env::default(),
        };
        frames.render(&[diagnostic], &mut sources, false)
    }

    #[test]
    fn a_finding_on_yaml_highlights_its_lines_its_message_and_its_help() {
        // #4888: only a query-language finding's lines were highlighted.
        let text = "metadata:\n  version: 1\n  tlp: clearr\n";
        let frame = coloured_frame("vocab_unknown", "Value 'clearr' is unknown", text, 3, 8);
        let (key, string) = (AnsiColor::Cyan.on_default(), AnsiColor::Green.on_default());
        let number = AnsiColor::Yellow.on_default();
        assert!(
            frame.contains(&format!("{key}version{key:#}: {number}1{number:#}")),
            "{frame}"
        );
        assert!(frame.contains(&format!("{key}tlp{key:#}: ")), "{frame}");
        let bold = string.bold();
        assert!(
            frame.contains(&format!("{bold}'clearr'{bold:#}")),
            "{frame}"
        );
        assert!(
            frame.contains(&format!("{key}tlp{key:#}: {string}clear{string:#}")),
            "{frame}"
        );
    }

    #[test]
    fn a_line_shown_in_part_keeps_its_colours_in_place() {
        let filler = "x".repeat(600);
        let text = format!("description: {filler} \ntags: [{filler}, \"é名\", 7]\n");
        let frame = coloured_frame("schema", "m", &text, 2, 620);
        let number = AnsiColor::Yellow.on_default();
        assert!(frame.contains(&format!("{number}7{number:#}")), "{frame}");
        // The line above is cut at its end, its key still coloured.
        let key = AnsiColor::Cyan.on_default();
        assert!(
            frame.contains(&format!("{key}description{key:#}: ")),
            "{frame}"
        );
    }

    #[test]
    fn a_long_line_above_the_finding_is_cut_at_its_end() {
        let out = frame_at_line(&format!("{}\nb: 1\n", "y".repeat(500)), 2);
        assert!(out.contains(&format!(" {}…\n", "y".repeat(400))), "{out}");
    }

    #[test]
    fn each_file_of_a_diff_has_its_own_header() {
        let diff = "--- a/r.yaml\n+++ b/r.yaml\n@@ -1 +1 @@\n-a: 1\n+a: 2\n\
                    --- a/s.yaml\n+++ b/s.yaml\n";
        let out = runs_of(&render_diff(diff, Colour::Full));
        assert!(
            out.ends_with("⟨1|--- a/s.ya|l⟩\n⟨1|+++ b/s.ya|l⟩\n\n"),
            "{out}"
        );
    }

    #[test]
    fn diff_and_fixed() {
        assert_eq!(render_diff("", Colour::Full), "");
        assert_eq!(
            render_diff("--- a\n+x\n y", Colour::Full),
            "\u{1b}[1m--- a\u{1b}[0m\n+x\n y\n\n"
        );
        // Absolute on every platform (`/ws` is not on Windows).
        let base = std::env::temp_dir();
        let change = FixedValue {
            file_path: base.join("ws").join("objects").join("x.yaml"),
            path: "objects/x.yaml".into(),
            line: 8,
            column: 8,
            before: "clearr".into(),
            after: "clear".into(),
        };
        assert_eq!(
            render_fixed(
                std::slice::from_ref(&change),
                &base.join("ws"),
                Colour::None
            ),
            "fixed: objects/x.yaml:8:8 \"clearr\" → \"clear\"\n\n"
        );
        // Outside the current directory: the workspace path.
        assert_eq!(
            render_fixed(&[change], &base.join("elsewhere"), Colour::None),
            "fixed: objects/x.yaml:8:8 \"clearr\" → \"clear\"\n\n"
        );
        assert_eq!(render_fixed(&[], Path::new("/"), Colour::None), "");
    }

    /// The frame of a YAML end-of-stream error on `text`, as `plain` draws it.
    fn frame_at_line(text: &str, line: usize) -> String {
        let base = std::env::temp_dir().join("ws");
        let file = base.join("objects").join("rule.yaml");
        let mut sources = MemorySources::default();
        sources.texts.insert(file.clone(), text.to_owned());
        let mut diagnostic = Diagnostic::new("yaml_parse", Severity::Error, "bad YAML");
        diagnostic.path = Some("objects/rule.yaml".into());
        diagnostic.file_path = Some(file);
        // What saphyr reports for an end of stream inside `[`: the position
        // after the last line, which is empty.
        diagnostic.line = Some(line);
        diagnostic.column = Some(1);
        diagnostic.end_line = Some(line);
        diagnostic.end_column = Some(2);
        let frames = Frames {
            colour: Colour::None,
            links: false,
            columns: None,
            highlight: false,
            cwd: base,
            env: Env::default(),
        };
        frames.render(&[diagnostic], &mut sources, false)
    }

    #[test]
    fn a_line_past_the_end_of_the_file_draws_the_last_line_with_the_marker_after_it() {
        // With and without the final line break the file has the same last
        // line: `name: [` is 7 characters, so the marker is at column 8.
        let expected = "error[yaml_parse]: bad YAML\n  \
             ╭─▶ objects/rule.yaml:2:1\n  \
             │\n\
             1 │ name: [\n  \
             │        ━\n\n";
        assert_eq!(frame_at_line("name: [\n", 2), expected);
        assert_eq!(frame_at_line("name: [", 2), expected);
        assert_eq!(frame_at_line("name: [\r\n", 2), expected);
        // The line before it is shown when it has text, as for any finding.
        assert_eq!(
            frame_at_line("a: 1\nb: [\n", 3),
            "error[yaml_parse]: bad YAML\n  \
             ╭─▶ objects/rule.yaml:3:1\n  \
             │\n\
             1 │ a: 1\n\
             2 │ b: [\n  \
             │     ━\n\n"
        );
    }

    #[test]
    fn a_line_inside_the_file_or_a_file_with_no_lines_is_drawn_as_reported() {
        assert!(frame_at_line("name: [\n", 1).contains("objects/rule.yaml:1:1\n"));
        // Further past the end is no end of file: the location alone.
        assert_eq!(
            frame_at_line("name: [\n", 9),
            "error[yaml_parse]: bad YAML\n  ╰─▶ objects/rule.yaml:9:1\n\n"
        );
        // Nothing to draw: the location alone, where the finding says.
        assert_eq!(
            frame_at_line("", 2),
            "error[yaml_parse]: bad YAML\n  ╰─▶ objects/rule.yaml:2:1\n\n"
        );
    }

    #[test]
    fn moving_a_frame_to_the_end_of_the_file_leaves_the_finding_alone() {
        let file = PathBuf::from("rule.yaml");
        let mut sources = MemorySources::default();
        sources.texts.insert(file.clone(), "name: [\n".to_owned());
        let mut diagnostic = Diagnostic::new("yaml_parse", Severity::Error, "bad YAML");
        diagnostic.file_path = Some(file);
        diagnostic.line = Some(2);
        diagnostic.column = Some(1);
        let moved = at_end_of_file(&diagnostic, &mut sources).unwrap();
        assert_eq!((moved.line, moved.column), (Some(1), Some(8)));
        assert_eq!((diagnostic.line, diagnostic.column), (Some(2), Some(1)));
        diagnostic.line = Some(1);
        assert_eq!(at_end_of_file(&diagnostic, &mut sources), None);
    }

    #[test]
    fn a_file_in_no_known_language_or_that_cannot_be_read_is_not_coloured() {
        let mut sources = MemorySources::default();
        sources
            .texts
            .insert("notes.unknown".into(), "a: 1\n".to_owned());
        assert!(QueryHighlighter::read(Path::new("gone.yaml"), &mut sources).is_empty());
        assert!(QueryHighlighter::read(Path::new("notes.unknown"), &mut sources).is_empty());
    }

    #[test]
    fn a_path_under_a_drive_letter_gets_the_slash_a_file_url_needs() {
        let url = link_url(
            Path::new("rules\\a.yaml"),
            None,
            None,
            Path::new("C:\\work"),
            &Env::default(),
        );
        assert_eq!(url.as_deref(), Some("file:///C%3A/work/rules/a.yaml"));
    }
}
