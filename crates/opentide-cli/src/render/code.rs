//! Queries and YAML inside a message, coloured as the editor colours them.
//!
//! One place decides how code looks on a terminal: the source lines of a code
//! frame, the snippets a message quotes, a fix's diff and `explain`'s
//! examples all take the engine's own tokens ([`opentide_analysis::highlight`])
//! and the styles of [`capture_style`].
//!
//! Only styles are added. The text stays as written, so a stream without
//! colour reads the same, and each [`Text`] neutralises the control
//! characters a file or a tenant's answer may hold.
//!
//! Verus: out of scope (rule 2): decides colours only; `Text` holds the words, cut by the proved `cut`.

use super::text::Text;
use anstyle::{AnsiColor, Style};
use opentide_analysis::LanguageId;
use std::ops::Range;

/// The longest snippet the engine reads, in bytes: a message quotes a line of
/// a query, and a vendor's whole answer is not worth a parse.
const MAX_SNIPPET: usize = 4096;

/// The longest message searched for code, in bytes: each mark with no partner
/// reads to the end of its line, which a vendor's answer can make very long.
const MAX_MESSAGE: usize = 16 * 1024;

/// A HighlightSpec capture's style in a terminal. A capture not listed
/// (variables, a query's fields, brackets) keeps the terminal's colour.
pub fn capture_style(capture: &str) -> Option<Style> {
    Some(match capture {
        "keyword" | "operator.pipe" | "tide.keyword" => AnsiColor::Magenta.on_default().bold(),
        "operator" => AnsiColor::Magenta.on_default(),
        "function" | "function.builtin" | "macro" | "tide.property" => AnsiColor::Cyan.on_default(),
        "type" | "tide.schema" => AnsiColor::BrightCyan.on_default(),
        "string" => AnsiColor::Green.on_default(),
        "number" | "boolean" | "constant" | "tide.uuid" => AnsiColor::Yellow.on_default(),
        "comment" => Style::new().dimmed(),
        "error" => AnsiColor::Red.on_default(),
        _ => return None,
    })
}

/// A code span no language claims: a field name, a flag, a file.
fn plain_code() -> Style {
    AnsiColor::Cyan.on_default()
}

/// A quoted value, as a string is coloured in a query.
fn quoted() -> Style {
    AnsiColor::Green.on_default()
}

/// The language of the snippets a finding of `code` quotes, from the code's
/// prefix: `kql_unknown_table` is about KQL. `None` for a finding on the YAML
/// around a query.
pub fn finding_language(code: &str) -> Option<LanguageId> {
    let (prefix, _) = code.split_once('_')?;
    Some(match prefix {
        // Carbon Black Cloud's and Graylog's searches are Lucene dialects,
        // and an ECS field is named in any of Elastic's languages.
        "cbc" | "graylog" | "ecs" => LanguageId::Lucene,
        other => LanguageId::parse(other).filter(|id| LanguageId::QUERY_LANGUAGES.contains(id))?,
    })
}

/// Bytes `range` of `text`; every range here lies on the boundaries of a
/// token, a mark or a line.
fn slice(text: &str, range: Range<usize>) -> &str {
    opentide_core::text::cut(text, range.start, range.end)
}

/// The language a Markdown fence names (```` ```kusto ````).
pub fn fence_language(info: &str) -> Option<LanguageId> {
    let name = info.split([' ', ',', '{']).next().unwrap_or_default();
    match name {
        "yml" => Some(LanguageId::TideYaml),
        "toml" => Some(LanguageId::Config),
        name => LanguageId::parse(name),
    }
}

/// The runs of a configuration's TOML, a line at a time: the engine has no
/// tokens for it. A value that goes on over several lines keeps the
/// terminal's colour after its first.
fn toml_runs(code: &str) -> Vec<(Range<usize>, Style)> {
    let mut found = Vec::new();
    let mut at = 0;
    for line in code.split_inclusive('\n') {
        let start = at + line.len() - line.trim_start().len();
        let entry = line.trim();
        let mut add = |from: usize, text: &str, capture: &str| {
            if let Some(style) = capture_style(capture).filter(|_| !text.is_empty()) {
                found.push((from..from + text.len(), style));
            }
        };
        if entry.starts_with('#') {
            add(start, entry, "comment");
        } else if entry.starts_with('[') {
            let header = entry.split('#').next().unwrap_or_default().trim_end();
            add(start, header, "tide.keyword");
        } else if let Some((key, value)) = entry.split_once('=') {
            add(start, key.trim_end(), "tide.property");
            let from = start + key.len() + 1 + value.len() - value.trim_start().len();
            let value = value.trim_start();
            let capture = match value.chars().next() {
                Some('"' | '\'') => "string",
                Some(ch) if ch.is_ascii_digit() || value.starts_with(['t', 'f', '-']) => "number",
                _ => "",
            };
            let quote = value.chars().next().filter(|ch| matches!(ch, '"' | '\''));
            let end = match quote.and_then(|mark| closing(value, 1, mark)) {
                Some(last) => last + 1,
                None => value.find([' ', '#']).unwrap_or(value.len()),
            };
            add(from, slice(value, 0..end), capture);
            let rest = slice(value, end..value.len());
            if rest.trim_start().starts_with('#') {
                let comment = rest.trim_start();
                add(from + end + rest.len() - comment.len(), comment, "comment");
            }
        }
        at += line.len();
    }
    found
}

/// The styled runs of `code`, in order and without overlap.
pub(super) fn runs(code: &str, language: LanguageId) -> Vec<(Range<usize>, Style)> {
    if language == LanguageId::Config {
        return toml_runs(code);
    }
    let yaml = language == LanguageId::TideYaml;
    let mut found: Vec<(Range<usize>, Style)> = Vec::new();
    for token in opentide_analysis::highlight(language, code).tokens {
        // A key the object model does not know is still a key.
        let style = match token.capture.as_str() {
            "property" if yaml && follows_as_key(code, token.span.end) => {
                capture_style("tide.property")
            }
            // Half a query, quoted in a message, is no mistake of its own.
            "error" => None,
            capture => capture_style(capture),
        };
        let Some(style) = style else { continue };
        let taken = found.last().map_or(0, |(run, _)| run.end);
        if let Some(run) = clipped(code, token.span.start..token.span.end, taken) {
            found.push((run, style));
        }
    }
    found
}

/// The part of `span` that a run of `code` may have: past the `taken` bytes the runs before it
/// cover, within the text, and between two characters. `None` where nothing is left.
fn clipped(code: &str, span: Range<usize>, taken: usize) -> Option<Range<usize>> {
    let start = span.start.max(taken);
    let end = span.end.min(code.len());
    (start < end && code.is_char_boundary(start) && code.is_char_boundary(end))
        .then_some(start..end)
}

/// Whether the token that ends at `end` is a YAML key: a `:` comes next.
/// A query field inside the YAML (`EventID == 1`) is not one.
fn follows_as_key(code: &str, end: usize) -> bool {
    code.get(end..)
        .and_then(|rest| rest.strip_prefix(':'))
        .is_some_and(|rest| rest.is_empty() || rest.starts_with([' ', '\n', '\r']))
}

/// Adds `code` to `line` with its `runs`, over `base`.
fn append_runs(line: &mut Text, code: &str, runs: &[(Range<usize>, Style)], base: &Style) {
    let mut at = 0;
    for (run, style) in runs {
        line.append(slice(code, at..run.start), base);
        line.append(slice(code, run.clone()), &super::text::layer(*base, *style));
        at = run.end;
    }
    line.append(slice(code, at..code.len()), base);
}

/// `code` as styled text, its line breaks kept ([`Text::split_lines`]); one
/// flat colour when no engine reads its language.
pub fn block(code: &str, language: Option<LanguageId>) -> Text {
    let mut text = Text::default();
    match language {
        Some(language) => append_runs(&mut text, code, &runs(code, language), &Style::new()),
        None => {
            text.append(code, &plain_code());
        }
    }
    text
}

/// The runs of a snippet a message quotes.
fn snippet_runs(code: &str, hint: Option<LanguageId>) -> Vec<(Range<usize>, Style)> {
    let whole = |style: Style| vec![(0..code.len(), style)];
    if code.len() > MAX_SNIPPET {
        return Vec::new();
    }
    if code.starts_with("opentide ") {
        return whole(Style::new().bold());
    }
    let word = !code.contains(|ch: char| ch.is_whitespace() || "=<>()|:".contains(ch));
    if let Some(language) = hint {
        // An operator is quoted without the pipe before it: `where`,
        // `summarize count()`. Read as a pipeline's stage it is a keyword.
        if matches!(
            language,
            LanguageId::Kql | LanguageId::Esql | LanguageId::Spl | LanguageId::Cql
        ) && code.starts_with(|ch: char| ch.is_ascii_alphabetic())
        {
            const LEAD: &str = "T | ";
            let staged: Vec<_> = runs(&format!("{LEAD}{code}"), language)
                .into_iter()
                .filter(|(run, _)| run.start >= LEAD.len())
                .map(|(run, style)| (run.start - LEAD.len()..run.end - LEAD.len(), style))
                .collect();
            let keyword = capture_style("keyword");
            if staged
                .first()
                .is_some_and(|(run, style)| run.start == 0 && Some(*style) == keyword)
            {
                return staged;
            }
        }
        // One word alone has no place in a query to read it from.
        if !word {
            let found = runs(code, language);
            if !found.is_empty() {
                return found;
            }
        }
    } else if is_yaml(code) {
        let found = runs(code, LanguageId::TideYaml);
        if !found.is_empty() {
            return found;
        }
    }
    whole(plain_code())
}

/// Whether a snippet reads as YAML: `key: value`, `key:` or `- item`.
fn is_yaml(code: &str) -> bool {
    let entry = code.trim_start().trim_start_matches("- ");
    let key = entry.split(':').next().unwrap_or_default();
    entry.len() < code.trim_start().len()
        || (follows_as_key(entry, key.len())
            && !key.is_empty()
            && key
                .chars()
                .all(|ch| ch.is_ascii_alphanumeric() || "_-.".contains(ch)))
}

/// Adds a snippet to `line` over `base`, as a message's `` `code` `` is
/// highlighted.
pub fn append_snippet(line: &mut Text, code: &str, base: &Style, hint: Option<LanguageId>) {
    append_runs(line, code, &snippet_runs(code, hint), base);
}

/// Adds `message` to `line` over `base`, with the code it quotes highlighted:
/// `` `code` `` in `hint`'s language (else as YAML where it reads as YAML),
/// and `'value'` or `"value"` as a string.
pub fn append_message(line: &mut Text, message: &str, base: &Style, hint: Option<LanguageId>) {
    if message.len() > MAX_MESSAGE {
        line.append(message, base);
        return;
    }
    let mut at = 0;
    while let Some((open, mark)) = next_open(message, at) {
        let inside = open + 1;
        let Some(end) = closing(message, inside, mark) else {
            // An apostrophe, or a mark with no partner.
            line.append(slice(message, at..inside), base);
            at = inside;
            continue;
        };
        let code = slice(message, inside..end);
        if mark == '`' {
            line.append(slice(message, at..open), base);
            line.append("`", &base.dimmed());
            append_snippet(line, code, base, hint);
            line.append("`", &base.dimmed());
        } else {
            line.append(slice(message, at..open), base);
            line.append(
                slice(message, open..end + 1),
                &super::text::layer(*base, quoted()),
            );
        }
        at = end + 1;
    }
    line.append(slice(message, at..message.len()), base);
}

/// The next mark from byte `from` that can open a span: a backtick, or a quote
/// that no word runs into (`doesn't` opens none).
fn next_open(message: &str, from: usize) -> Option<(usize, char)> {
    let mut before = slice(message, 0..from).chars().next_back();
    for (offset, ch) in slice(message, from..message.len()).char_indices() {
        let opens = match ch {
            '`' => true,
            '\'' | '"' => !before.is_some_and(|ch| ch.is_alphanumeric() || ch == '\\'),
            _ => false,
        };
        if opens {
            return Some((from + offset, ch));
        }
        before = Some(ch);
    }
    None
}

/// Where the span `mark` opened before byte `from` ends: on the same line, and
/// for a quote where no word goes on (`'the rule's name'` ends at the last).
fn closing(message: &str, from: usize, mark: char) -> Option<usize> {
    let line = slice(message, from..message.len()).split('\n').next()?;
    let mut escaped = false;
    line.char_indices()
        .find(|&(offset, ch)| {
            let ends = ch == mark
                && offset > 0
                && !escaped
                && (mark == '`'
                    || !slice(line, offset + 1..line.len())
                        .starts_with(|next: char| next.is_alphanumeric()));
            escaped = ch == '\\' && !escaped && mark == '"';
            ends
        })
        .map(|(offset, _)| from + offset)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::render::text::Colour;

    /// `message` with each styled run as `⟨style|text⟩`.
    fn marked(message: &str, hint: Option<LanguageId>) -> String {
        let mut line = Text::default();
        append_message(&mut line, message, &Style::new(), hint);
        assert_eq!(line.as_plain(), message, "the text is as written");
        named(&line)
    }

    fn named(line: &Text) -> String {
        let mut text = line.render(Colour::Full, false);
        for (name, style) in [
            ("kw", capture_style("keyword").unwrap()),
            ("op", capture_style("operator").unwrap()),
            ("key", capture_style("tide.property").unwrap()),
            ("str", quoted()),
            ("num", capture_style("number").unwrap()),
            ("dim", Style::new().dimmed()),
            ("bold", Style::new().bold()),
        ] {
            text = text.replace(&style.to_string(), &format!("⟨{name}|"));
        }
        text.replace("\u{1b}[0m", "⟩")
    }

    #[test]
    fn a_quoted_query_is_highlighted_in_the_findings_language() {
        let kql = finding_language("kql_where_not_first");
        assert_eq!(kql, Some(LanguageId::Kql));
        assert_eq!(
            marked("`where` is late; write `where EventID == 4688`", kql),
            "⟨dim|`⟩⟨kw|where⟩⟨dim|`⟩ is late; write \
             ⟨dim|`⟩⟨kw|where⟩ EventID ⟨op|==⟩ ⟨num|4688⟩⟨dim|`⟩"
        );
        // A column alone is code, not the table a lone name would be.
        assert_eq!(marked("`EventID`", kql), "⟨dim|`⟩⟨key|EventID⟩⟨dim|`⟩");
    }

    #[test]
    fn a_quoted_yaml_entry_is_highlighted_as_yaml() {
        assert_eq!(
            marked("write `enabled: true` or `tlp: clear`", None),
            "write ⟨dim|`⟩⟨key|enabled⟩: ⟨num|true⟩⟨dim|`⟩ \
             or ⟨dim|`⟩⟨key|tlp⟩: ⟨str|clear⟩⟨dim|`⟩"
        );
        assert_eq!(
            marked("run `opentide validate`", None),
            "run ⟨dim|`⟩⟨bold|opentide validate⟩⟨dim|`⟩"
        );
        // A URL and a vocabulary name are no YAML entry.
        assert!(!is_yaml("https://x"));
        assert!(!is_yaml("tlp::1.0"));
        assert!(is_yaml("- one"));
    }

    #[test]
    fn values_in_quotes_are_strings_and_apostrophes_are_not() {
        assert_eq!(
            marked("Value 'clearr' isn't in \"tlp::1.0\"", None),
            "Value ⟨str|'clearr'⟩ isn't in ⟨str|\"tlp::1.0\"⟩"
        );
        for plain in [
            "the rules' names don't match",
            "a ` alone",
            "''",
            "5' \"",
            "'",
        ] {
            assert_eq!(marked(plain, None), plain);
        }
        assert_eq!(marked("'the rule's name'", None), "⟨str|'the rule's name'⟩");
        assert_eq!(
            marked(r#""a \"b\" c" d"#, None),
            "⟨str|\"a \\\"b\\\" c\"⟩ d"
        );
        // A span never crosses a line.
        assert_eq!(marked("a 'b\nc' d", None), "a 'b\nc' d");
    }

    #[test]
    fn a_capture_of_an_error_is_red() {
        assert_eq!(capture_style("error"), Some(AnsiColor::Red.on_default()));
        assert_eq!(capture_style("comment"), Some(Style::new().dimmed()));
        assert_eq!(capture_style("variable"), None);
        // Half a query is no mistake of its own: the engine's error tokens have no run.
        assert!(
            runs("T | where (", LanguageId::Kql)
                .iter()
                .all(|(_, style)| *style != AnsiColor::Red.on_default())
        );
    }

    /// A run is what a token has past the runs before it, within the text and between two
    /// characters.
    #[test]
    fn a_run_is_clipped_to_what_is_free_and_on_characters() {
        // `é` is two bytes, `名` three.
        let code = "aé名b";
        assert_eq!(clipped(code, 0..6, 0), Some(0..6));
        assert_eq!(clipped(code, 1..3, 0), Some(1..3));
        // Past what the runs before it cover.
        assert_eq!(clipped(code, 0..6, 3), Some(3..6));
        assert_eq!(clipped(code, 0..6, 1), Some(1..6));
        // Nothing is left, or less than nothing.
        assert_eq!(clipped(code, 0..3, 3), None);
        assert_eq!(clipped(code, 0..3, 4), None);
        assert_eq!(clipped(code, 2..2, 0), None);
        // Within the text: what is past it is cut, and what starts past it is nothing.
        assert_eq!(clipped(code, 3..99, 0), Some(3..7));
        assert_eq!(clipped(code, 7..99, 0), None);
        // Between two characters: inside the `é`, or inside the `名`.
        assert_eq!(clipped(code, 2..3, 0), None);
        assert_eq!(clipped(code, 1..2, 0), None);
        assert_eq!(clipped(code, 3..5, 0), None);
        assert_eq!(clipped(code, 4..6, 0), None);
        assert_eq!(clipped(code, 0..6, 2), None);
    }

    #[test]
    fn a_very_long_message_is_not_searched_for_code() {
        // 16 KiB, as written: the longest message that is read, and not one byte more.
        let at = |length: usize| format!("{} 'x'", "a".repeat(length - 4));
        assert_eq!(
            marked(&at(16 * 1024), None),
            format!("{}⟨str|'x'⟩", "a".repeat(16 * 1024 - 4) + " ")
        );
        assert_eq!(marked(&at(16 * 1024 + 1), None), at(16 * 1024 + 1));

        let long = " \"a".repeat(MAX_MESSAGE / 3 + 1);
        assert_eq!(marked(&format!("{long} 'x'"), None), format!("{long} 'x'"));
        let fits = "a".repeat(MAX_MESSAGE - 4);
        assert_eq!(
            marked(&format!("{fits} 'x'"), None),
            format!("{fits} ⟨str|'x'⟩")
        );
    }

    #[test]
    fn the_messages_own_style_stays_under_the_code() {
        let bold = Style::new().bold();
        let mut line = Text::default();
        append_message(&mut line, "x 'y'", &bold, None);
        assert_eq!(
            line.render(Colour::Full, false),
            format!("{bold}x {bold:#}{0}'y'{0:#}", quoted().bold())
        );
        assert_eq!(line.render(Colour::None, false), "x 'y'");
    }

    #[test]
    fn quoted_code_never_reaches_the_terminal_as_an_escape_sequence() {
        let mut line = Text::default();
        let hostile = "`where x == \"\u{1b}[2J\"` '\u{1b}]8;;x\u{7}' é`名`";
        append_message(&mut line, hostile, &Style::new(), Some(LanguageId::Kql));
        assert_eq!(line.as_plain(), "`where x == \"␛[2J\"` '␛]8;;x' é`名`");
        assert!(!line.render(Colour::Full, false).contains("\u{1b}[2J"));
    }

    #[test]
    fn a_block_keeps_its_lines_and_an_unread_language_is_one_colour() {
        let text = block("a: 1\n# b\n", fence_language("yaml title=x"));
        assert_eq!(named(&text), "⟨key|a⟩: ⟨num|1⟩\n⟨dim|# b⟩\n");
        assert_eq!(
            named(&block("ls -l", fence_language("bash"))),
            "⟨key|ls -l⟩"
        );
        assert_eq!(fence_language("kusto"), Some(LanguageId::Kql));
        assert_eq!(fence_language("yml"), Some(LanguageId::TideYaml));
        assert_eq!(fence_language(""), None);
    }

    #[test]
    fn a_configurations_toml_is_highlighted_line_by_line() {
        let toml = "# top\n[tenants.setup] # s\nurl = \"a # b\" # c\n  n = 3\non = true\nx = [\n";
        assert_eq!(
            named(&block(toml, fence_language("toml"))),
            "⟨dim|# top⟩\n⟨kw|[tenants.setup]⟩ # s\n⟨key|url⟩ = ⟨str|\"a # b\"⟩ ⟨dim|# c⟩\n  \
             ⟨key|n⟩ = ⟨num|3⟩\n⟨key|on⟩ = ⟨num|true⟩\n⟨key|x⟩ = [\n"
        );
    }

    /// A comment after a value starts where it is written, however many blanks come before.
    #[test]
    fn a_comment_after_a_value_starts_where_it_is_written() {
        assert_eq!(
            named(&block(
                "k = 1   # note\nm = \"v\"     # c\n",
                fence_language("toml")
            )),
            "⟨key|k⟩ = ⟨num|1⟩   ⟨dim|# note⟩\n⟨key|m⟩ = ⟨str|\"v\"⟩     ⟨dim|# c⟩\n"
        );
    }

    #[test]
    fn every_engine_reference_with_a_language_gives_its_findings_one() {
        for (prefix, name, _) in crate::render::codeframe::ENGINE_REFERENCES {
            assert!(
                finding_language(&format!("{prefix}x")).is_some(),
                "{prefix} ({name}) has no language to highlight its messages in"
            );
        }
        assert_eq!(finding_language("vocab_unknown"), None);
        assert_eq!(finding_language("yaml_parse"), None);
        assert_eq!(finding_language("placeholder"), None);
    }

    #[test]
    fn a_snippet_too_long_to_quote_is_not_highlighted() {
        let command = |length: usize| format!("opentide {}", "a".repeat(length - 9));
        assert!(snippet_runs(&command(MAX_SNIPPET + 1), None).is_empty());
        assert_eq!(
            snippet_runs(&command(MAX_SNIPPET), None),
            [(0..MAX_SNIPPET, Style::new().bold())]
        );
    }
}
