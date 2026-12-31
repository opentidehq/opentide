//! Hover, completion and signature help, from the catalogs.

use crate::syntax::{SyntaxKind as K, lex};
use crate::{Catalog, CommandOption, FunctionRow, cim, declared};
use opentide_core::{
    CompletionItem, CompletionKind, ParameterInformation, SignatureHelp, SignatureInformation,
};

fn complete_item(
    label: impl Into<String>,
    kind: CompletionKind,
    detail: Option<String>,
    docs: Option<String>,
) -> CompletionItem {
    let mut item = CompletionItem::new(label, kind);
    if let Some(d) = detail {
        item = item.with_detail(d);
    }
    if let Some(d) = docs {
        item = item.with_docs(d);
    }
    item
}

fn last_command(open: &OpenAtEnd<'_>) -> Option<String> {
    let op = open
        .stage
        .trim_start()
        .split(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
        .next()?
        .to_ascii_lowercase();
    if op.is_empty() { None } else { Some(op) }
}

const AGGREGATE_COMMANDS: &[&str] = &[
    "stats",
    "eventstats",
    "streamstats",
    "tstats",
    "chart",
    "timechart",
    "mstats",
    "sistats",
    "sichart",
    "sitimechart",
];

fn aggregate_command(cmd: &str) -> bool {
    AGGREGATE_COMMANDS.contains(&cmd)
}

/// `bucket` is the Search Reference alias of `bin` and takes the same arguments.
fn argument_command(cmd: &str) -> &str {
    match cmd {
        "bucket" => "bin",
        _ => cmd,
    }
}

fn eval_command(cmd: &str) -> bool {
    matches!(cmd, "eval" | "where" | "fieldformat")
}

/// Whether the end of `open` is inside an argument of `cmd` that is an eval
/// expression: `head (...)`, `transaction startswith=eval(...)`,
/// `streamstats reset_before=(...)`.
fn in_expression_argument(open: &OpenAtEnd<'_>, cmd: &str) -> bool {
    if !matches!(cmd, "head" | "transaction" | "streamstats") {
        return false;
    }
    open.parens.iter().any(|&(paren, _)| {
        let Some(left) = open.before.get(..paren) else {
            return false;
        };
        let (left, word) = split_last_word(left.trim_end());
        match cmd {
            "head" => true,
            "transaction" => word.eq_ignore_ascii_case("eval"),
            _ => {
                word.is_empty()
                    && left.strip_suffix('=').is_some_and(|left| {
                        let (_, name) = split_last_word(left.trim_end());
                        name.eq_ignore_ascii_case("reset_before")
                            || name.eq_ignore_ascii_case("reset_after")
                    })
            }
        }
    })
}

/// `text` cut before the name it ends with (empty when it ends with none).
fn split_last_word(text: &str) -> (&str, &str) {
    let left = text.trim_end_matches(|c: char| c.is_ascii_alphanumeric() || c == '_');
    text.split_at(left.len())
}

fn field_command(cmd: &str) -> bool {
    matches!(
        cmd,
        "tstats" | "stats" | "where" | "table" | "fields" | "eval"
    )
}

fn option_is_clause(opt: &CommandOption) -> bool {
    let command = opt.command.to_ascii_lowercase();
    let name = opt.name.to_ascii_lowercase();
    // `map search="..."` and `spath output=field` are options; `datamodel ... search`
    // and `lookup ... output fields` are clauses.
    if matches!(
        (command.as_str(), name.as_str()),
        ("map", "search") | ("spath", "output")
    ) {
        return false;
    }
    matches!(
        name.as_str(),
        "from"
            | "where"
            | "by"
            | "sortby"
            | "over"
            | "output"
            | "outputnew"
            | "search"
            | "flat"
            | "acceleration_search"
            | "search_string"
            | "flat_string"
            | "acceleration_search_string"
            | "lookup"
            | "savedsearch"
            | "assignment"
    ) || (command == "from" && name == "datamodel")
}

fn option_fragment(opt: &CommandOption) -> String {
    if option_is_clause(opt) {
        format!("[{}]", opt.name)
    } else {
        format!("[{}=]", opt.name)
    }
}

fn assigned_option<'a>(before: &str, catalog: &'a Catalog, cmd: &str) -> Option<&'a CommandOption> {
    let left = before.trim_end().strip_suffix('=')?.trim_end();
    let name = left
        .rsplit(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
        .next()
        .unwrap_or("");
    if name.is_empty() {
        return None;
    }
    catalog
        .options_for(argument_command(cmd))
        .into_iter()
        .find(|o| o.name.eq_ignore_ascii_case(name) && !o.values.is_empty())
}

pub fn completions(source: &str, offset: usize) -> Vec<CompletionItem> {
    // An offset inside a character (a decoded escape) completes nothing.
    let Some(before) = source.get(..offset.min(source.len())) else {
        return Vec::new();
    };
    let catalog = Catalog::cached();
    let trimmed = before.trim_end();
    if trimmed.ends_with('`') && !trimmed.ends_with("```") {
        return catalog
            .macros
            .iter()
            .map(|m| {
                complete_item(
                    format!("`{}`", m.name.trim_matches('`')),
                    CompletionKind::Macro,
                    m.docs.clone(),
                    m.docs.clone(),
                )
            })
            .collect();
    }
    if trimmed.to_ascii_lowercase().ends_with("datamodel=") {
        return catalog
            .datamodels
            .iter()
            .map(|d| {
                complete_item(
                    d.name.clone(),
                    CompletionKind::Type,
                    d.docs.clone(),
                    d.docs.clone(),
                )
            })
            .collect();
    }
    if let Some(values) = cim::expected_values(source, before) {
        return values
            .iter()
            .map(|v| {
                complete_item(
                    v.clone(),
                    CompletionKind::Enum,
                    Some("CIM expected value".into()),
                    None,
                )
            })
            .collect();
    }
    if before.trim_end().ends_with('|') || before.ends_with("| ") {
        return catalog
            .commands
            .iter()
            .map(|c| {
                complete_item(
                    c.name.clone(),
                    CompletionKind::Command,
                    c.docs.clone(),
                    c.docs.clone(),
                )
            })
            .collect();
    }
    let open = open_at_end(source, before.len());
    if let Some(cmd) = last_command(&open)
        && let Some(items) = command_completions(source, &open, catalog, &cmd)
    {
        return items;
    }
    let mut seen = std::collections::BTreeSet::new();
    catalog
        .functions
        .iter()
        .filter(|f| seen.insert(f.name.to_ascii_lowercase()))
        .map(function_item)
        .collect()
}

fn function_item(f: &FunctionRow) -> CompletionItem {
    complete_item(
        f.name.clone(),
        CompletionKind::Function,
        f.signature.clone().or(f.docs.clone()),
        f.docs.clone(),
    )
}

/// The completions after a command's name: its option values, or its
/// options, functions, fields and macros. `None` falls through to the
/// catalog's functions.
fn command_completions(
    source: &str,
    open: &OpenAtEnd<'_>,
    catalog: &Catalog,
    cmd: &str,
) -> Option<Vec<CompletionItem>> {
    let before = open.before;
    if in_expression_argument(open, cmd) {
        let mut items = Vec::new();
        let mut seen = std::collections::BTreeSet::new();
        push_functions(&mut items, &mut seen, catalog, false);
        push_fields(&mut items, &mut seen, source, catalog);
        return Some(items);
    }
    if let Some(opt) = assigned_option(before, catalog, cmd) {
        return Some(
            opt.values
                .iter()
                .map(|v| {
                    complete_item(
                        v.clone(),
                        CompletionKind::Keyword,
                        Some(format!("{cmd} {}=", opt.name)),
                        opt.docs.clone(),
                    )
                })
                .collect(),
        );
    }
    let opts = catalog.options_for(argument_command(cmd));
    let wants_fields = field_command(cmd);
    let wants_agg = aggregate_command(cmd);
    let wants_eval = eval_command(cmd);
    if opts.is_empty() && !wants_fields && !wants_agg && !wants_eval {
        return None;
    }
    let mut items = Vec::new();
    let mut seen = std::collections::BTreeSet::new();
    for opt in &opts {
        if seen.insert(opt.name.to_ascii_lowercase()) {
            items.push(complete_item(
                opt.name.clone(),
                CompletionKind::Keyword,
                opt.docs.clone(),
                opt.citation.clone(),
            ));
        }
    }
    if wants_agg {
        push_functions(&mut items, &mut seen, catalog, true);
    } else if wants_eval {
        push_functions(&mut items, &mut seen, catalog, false);
    }
    if wants_fields {
        push_fields(&mut items, &mut seen, source, catalog);
    }
    if cmd == "tstats" {
        for m in &catalog.macros {
            let label = format!("`{}`", m.name.trim_matches('`'));
            if seen.insert(label.to_ascii_lowercase()) {
                items.push(complete_item(
                    label,
                    CompletionKind::Macro,
                    m.docs.clone(),
                    m.docs.clone(),
                ));
            }
        }
    }
    if items.is_empty() { None } else { Some(items) }
}

/// Adds the aggregate (or, with `aggregate` false, the non-aggregate) functions.
fn push_functions(
    items: &mut Vec<CompletionItem>,
    seen: &mut std::collections::BTreeSet<String>,
    catalog: &Catalog,
    aggregate: bool,
) {
    for f in catalog
        .functions
        .iter()
        .filter(|f| (f.kind.as_deref() == Some("aggregate")) == aggregate)
    {
        if seen.insert(f.name.to_ascii_lowercase()) {
            items.push(function_item(f));
        }
    }
}

/// Adds the declared fields, the active data model's fields and the catalog's fields.
fn push_fields(
    items: &mut Vec<CompletionItem>,
    seen: &mut std::collections::BTreeSet<String>,
    source: &str,
    catalog: &Catalog,
) {
    for (dataset, column) in declared::declared_fields(source, catalog) {
        if seen.insert(column.name.to_ascii_lowercase()) {
            let detail = format!(
                "{dataset} ({})",
                column.type_name.as_deref().unwrap_or("field")
            );
            items.push(complete_item(
                column.name,
                CompletionKind::Column,
                Some(detail),
                column.description,
            ));
        }
    }
    if let Some(dm) = catalog.active_datamodel(source) {
        for (prefixed, f) in cim::visible_fields(dm) {
            if seen.insert(prefixed.to_ascii_lowercase()) {
                items.push(complete_item(
                    prefixed,
                    CompletionKind::Column,
                    Some(format!("{} field", dm.name)),
                    catalog.field(f).and_then(|row| row.docs.clone()),
                ));
            }
            if seen.insert(f.to_ascii_lowercase()) {
                items.push(complete_item(
                    f,
                    CompletionKind::Column,
                    Some(format!("{} field", dm.name)),
                    catalog.field(f).and_then(|row| row.docs.clone()),
                ));
            }
        }
    }
    for field in &catalog.fields {
        if seen.insert(field.name.to_ascii_lowercase()) {
            items.push(complete_item(
                field.name.clone(),
                CompletionKind::Column,
                Some(field.kind.clone().unwrap_or_else(|| "field".into())),
                field.docs.clone(),
            ));
        }
    }
}

pub(crate) fn spl_word_at(source: &str, offset: usize) -> Option<String> {
    let bytes = source.as_bytes();
    if bytes.is_empty() {
        return None;
    }
    let mut i = offset.min(bytes.len().saturating_sub(1));
    while i > 0 && (bytes[i].is_ascii_alphanumeric() || matches!(bytes[i], b'_' | b'.' | b'`')) {
        i -= 1;
    }
    if !(bytes[i].is_ascii_alphanumeric() || matches!(bytes[i], b'_' | b'`')) {
        i += 1;
    }
    let mut j = offset.min(bytes.len());
    while j < bytes.len()
        && (bytes[j].is_ascii_alphanumeric() || matches!(bytes[j], b'_' | b'.' | b'`'))
    {
        j += 1;
    }
    if i >= j {
        None
    } else {
        #[expect(
            clippy::string_slice,
            reason = "with `i < j`, `i..j` is a run of ASCII name bytes: char boundaries"
        )]
        let word = &source[i..j];
        Some(word.to_string())
    }
}

/// Hover at byte `offset` of `source` (an LSP host converts the editor's
/// UTF-16 position once, with `opentide_core::position_to_offset`).
pub fn hover(source: &str, offset: usize) -> Option<String> {
    let offset = offset.min(source.len());
    // An offset inside a character (a decoded escape) has nothing to show.
    if !source.is_char_boundary(offset) {
        return None;
    }
    let catalog = Catalog::cached();
    let word = spl_word_at(source, offset)?;
    let macro_name = word.trim_matches('`');
    if let Some(m) = catalog.macro_named(macro_name) {
        let mut md = format!(
            "**`{}`** (search macro)\n\n{}",
            m.name,
            m.docs.clone().unwrap_or_default()
        );
        if let Some(s) = &m.signature {
            md.push_str(&format!("\n\n`{s}`"));
        }
        return Some(md);
    }
    let open = open_at_end(source, offset);
    let cmd = last_command(&open);
    if let Some(cmd) = &cmd
        && !in_expression_argument(&open, cmd)
        && let Some(opt) = catalog
            .options_for(argument_command(cmd))
            .into_iter()
            .find(|o| o.name.eq_ignore_ascii_case(&word))
    {
        return Some(option_markdown(opt));
    }
    if let Some(c) = catalog.command(&word) {
        let source_label = c.app.as_deref().unwrap_or("searchbnf");
        let citation = c
            .citation
            .as_deref()
            .map(|c| format!("\n\n[{source_label}]({c})"))
            .unwrap_or_default();
        let kind = match &c.app {
            Some(app) => format!("{}, {app} app", c.kind),
            None => c.kind.clone(),
        };
        return Some(format!(
            "**{}** ({kind})\n\n{}{citation}",
            c.name,
            c.docs.clone().unwrap_or_default()
        ));
    }
    let aggregate = cmd.as_deref().is_some_and(aggregate_command);
    if let Some(f) = catalog.function_in_context(&word, aggregate) {
        return Some(function_markdown(f));
    }
    if let Some(d) = catalog.datamodel(&word) {
        return Some(format!(
            "**{}** CIM data model (prefix `{}`)\n\n{}",
            d.name,
            d.prefix,
            d.docs.clone().unwrap_or_default()
        ));
    }
    if let Some((dataset, column)) = declared::declared_fields(source, catalog)
        .into_iter()
        .find(|(_, c)| c.name == word)
    {
        let mut md = format!(
            "**{}** field (`{}`), declared in visibility.toml on `{dataset}`",
            column.name,
            column.type_name.as_deref().unwrap_or("field")
        );
        if let Some(description) = &column.description {
            md.push_str(&format!("\n\n{description}"));
        }
        return Some(md);
    }
    if let Some(field) = catalog.field(&word) {
        let models = field.models.join(", ");
        let mut md = format!(
            "**{}** field ({})\n\n{}",
            field.name,
            field.kind.as_deref().unwrap_or("cim"),
            field.docs.clone().unwrap_or_default()
        );
        if !models.is_empty() {
            md.push_str(&format!("\n\nModels: {models}"));
        }
        return Some(md);
    }
    None
}

fn function_markdown(f: &FunctionRow) -> String {
    let kind = f.kind.clone().unwrap_or_else(|| "function".into());
    let mut md = format!(
        "**{}** ({})\n\n{}",
        f.name,
        kind,
        f.docs.clone().unwrap_or_default()
    );
    if let Some(s) = &f.signature {
        md.push_str(&format!("\n\n`{s}`"));
    }
    if let Some(c) = &f.citation {
        md.push_str(&format!("\n\n[Search Reference]({c})"));
    }
    md
}

fn option_markdown(opt: &CommandOption) -> String {
    let mut md = format!(
        "**{}** (`{}` argument)\n\n{}",
        opt.name,
        opt.command,
        opt.docs.clone().unwrap_or_default()
    );
    if !opt.values.is_empty() {
        md.push_str(&format!("\n\nValues: {}", opt.values.join(", ")));
    }
    if let Some(c) = &opt.citation {
        md.push_str(&format!("\n\n[Search Reference]({c})"));
    }
    md
}

pub fn signature_help(source: &str, offset: usize) -> Option<SignatureHelp> {
    // An offset inside a character (a decoded escape) has nothing to show.
    let before = source.get(..offset.min(source.len()))?;
    let catalog = Catalog::cached();
    let open = open_at_end(source, before.len());
    let cmd = last_command(&open);
    if let Some((name, active)) = call_of(&open) {
        let same_as_command = cmd.as_ref().is_some_and(|c| c.eq_ignore_ascii_case(&name));
        if !same_as_command {
            let aggregate = cmd.as_ref().is_some_and(|c| aggregate_command(c));
            if let Some(f) = catalog.function_in_context(&name, aggregate)
                && let Some(help) = function_signature(f, active)
            {
                return Some(help);
            }
        }
        if let Some(m) = catalog.macro_named(&name) {
            let label = m
                .signature
                .clone()
                .unwrap_or_else(|| format!("`{}`", m.name));
            return Some(signature_from_label(label, m.docs.clone(), active));
        }
    }
    command_signature(catalog, &cmd?, &open)
}

fn function_signature(f: &FunctionRow, active: u32) -> Option<SignatureHelp> {
    let label = f.signature.clone()?;
    if !label.contains('(') {
        return None;
    }
    Some(signature_from_label(label, f.docs.clone(), active))
}

#[expect(
    clippy::cast_possible_truncation,
    reason = "a signature has a handful of parameters, far below u32::MAX"
)]
fn signature_from_label(
    label: String,
    documentation: Option<String>,
    active: u32,
) -> SignatureHelp {
    let parameters = parameters_from_signature(&label);
    let active = if parameters.is_empty() {
        0
    } else {
        active.min(parameters.len().saturating_sub(1) as u32)
    };
    SignatureHelp {
        signatures: vec![SignatureInformation {
            label,
            documentation,
            parameters,
        }],
        active_signature: 0,
        active_parameter: active,
    }
}

fn command_signature(catalog: &Catalog, cmd: &str, open: &OpenAtEnd<'_>) -> Option<SignatureHelp> {
    let opts = catalog.options_for(argument_command(cmd));
    if opts.is_empty() {
        return None;
    }
    let label = format!(
        "{cmd} {}",
        opts.iter()
            .map(|opt| option_fragment(opt))
            .collect::<Vec<_>>()
            .join(" ")
    );
    let parameters = opts
        .iter()
        .map(|opt| ParameterInformation {
            label: opt.name.clone(),
            documentation: opt.docs.clone(),
        })
        .collect();
    let row = catalog.command(cmd);
    let mut documentation = row.and_then(|c| c.docs.clone());
    if let Some(citation) = row.and_then(|c| c.citation.clone()) {
        let line = format!("[Search Reference]({citation})");
        documentation = Some(match documentation {
            Some(docs) if !docs.is_empty() => format!("{docs}\n\n{line}"),
            _ => line,
        });
    }
    Some(SignatureHelp {
        signatures: vec![SignatureInformation {
            label,
            documentation,
            parameters,
        }],
        active_signature: 0,
        active_parameter: active_option(open.stage, &opts),
    })
}

#[expect(
    clippy::cast_possible_truncation,
    reason = "an index into one command's options, a handful"
)]
fn active_option(before: &str, opts: &[&CommandOption]) -> u32 {
    let lower = before.to_ascii_lowercase();
    let mut best: Option<(usize, u32)> = None;
    for (i, opt) in opts.iter().enumerate() {
        let needle = opt.name.to_ascii_lowercase();
        if let Some(pos) = rfind_word(&lower, &needle)
            && best.map(|(at, _)| pos >= at).unwrap_or(true)
        {
            best = Some((pos, i as u32));
        }
    }
    best.map(|(_, index)| index).unwrap_or(0)
}

fn rfind_word(haystack: &str, needle: &str) -> Option<usize> {
    let bytes = haystack.as_bytes();
    let needle = needle.as_bytes();
    if needle.is_empty() || needle.len() > bytes.len() {
        return None;
    }
    let mut i = bytes.len() - needle.len();
    loop {
        if &bytes[i..i + needle.len()] == needle {
            let before_ok = i == 0 || !bytes[i - 1].is_ascii_alphanumeric();
            let after = i + needle.len();
            let after_ok = after == bytes.len() || !bytes[after].is_ascii_alphanumeric();
            if before_ok && after_ok {
                return Some(i);
            }
        }
        if i == 0 {
            break;
        }
        i -= 1;
    }
    None
}

/// What is open at the end of a text: see [`open_at_end`].
struct OpenAtEnd<'a> {
    /// The text up to the end.
    before: &'a str,
    /// The stage the end is in, from after its `|` or `[`.
    stage: &'a str,
    /// The `(` of that stage the end is inside, outermost first: the byte of each, with
    /// the number of commas it has passed.
    parens: Vec<(usize, u32)>,
}

/// The parentheses and commas of the stages read so far.
#[derive(Default)]
struct Open {
    /// The stages the open `[`s interrupted, each with its open parentheses.
    outer: Vec<(usize, Vec<(usize, u32)>)>,
    stage: usize,
    parens: Vec<(usize, u32)>,
    /// Whether a `"` that never closes came before, in this stage.
    unclosed: bool,
}

impl Open {
    fn paren(&mut self, byte: u8, at: usize) {
        if self.unclosed {
            return;
        }
        match byte {
            b'(' => self.parens.push((at, 0)),
            b')' => {
                self.parens.pop();
            }
            b',' => {
                if let Some((_, commas)) = self.parens.last_mut() {
                    *commas += 1;
                }
            }
            _ => {}
        }
    }

    /// The parentheses and commas of `text`, which starts at `at`: the part before the
    /// end of a token that holds some (a macro's arguments, `now()`), its strings and
    /// what a backslash escapes apart.
    fn inside(&mut self, text: &str, at: usize) {
        let (mut quoted, mut escaped) = (false, false);
        for (i, b) in text.bytes().enumerate() {
            if escaped {
                escaped = false;
            } else if b == b'\\' {
                escaped = true;
            } else if b == b'"' {
                quoted = !quoted;
            } else if !quoted {
                self.paren(b, at + i);
            }
        }
    }
}

/// Whether the word at byte `at` of `source`, after blanks, is a command's name.
fn names_command(source: &str, at: usize) -> bool {
    let word = source.get(at..).unwrap_or_default().trim_start();
    let word = word
        .split(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
        .next()
        .unwrap_or_default();
    Catalog::cached().command(word).is_some()
}

/// The stage and the calls the end of `source[..end]` is inside, over the tokens of the
/// lexer, so a `|`, a bracket or a parenthesis is one where the parser reads one, not in a
/// string, a comment or a word that a backslash escapes it in (`a=\"`).
///
/// A pipe ends a stage, and a call does not span stages: a `(` left open before a `|`
/// (`in(ex=main | lookup `) is abandoned, not the call the next stage is in. A `[` opens a
/// subsearch, whose own stages the calls of the text before it are not part of; after its
/// `]` the text is in the outer stage again.
///
/// A `"` that never closes is most often the string the author is still typing, often a
/// regular expression: its brackets, parentheses, commas and pipes are text. The lexer
/// reads a pipe there all the same, so one with a command's name after it starts a stage.
fn open_at_end(source: &str, end: usize) -> OpenAtEnd<'_> {
    let before = source.get(..end).unwrap_or(source);
    let mut open = Open::default();
    for lexeme in lex(source) {
        let (from, to) = (
            usize::from(lexeme.range.start()),
            usize::from(lexeme.range.end()),
        );
        if from >= before.len() {
            break;
        }
        let kind = lexeme.kind;
        if open.unclosed && (kind == K::L_BRACKET.raw() || kind == K::R_BRACKET.raw()) {
        } else if kind == K::PIPE.raw() && (!open.unclosed || names_command(source, to)) {
            open.parens.clear();
            open.stage = to;
            open.unclosed = false;
        } else if kind == K::L_BRACKET.raw() {
            let parens = std::mem::take(&mut open.parens);
            open.outer.push((open.stage, parens));
            open.stage = to;
        } else if kind == K::R_BRACKET.raw() {
            if let Some((stage, parens)) = open.outer.pop() {
                (open.stage, open.parens) = (stage, parens);
            } else {
                open.parens = Vec::new();
            }
        } else if kind == K::L_PAREN.raw() {
            open.paren(b'(', from);
        } else if kind == K::R_PAREN.raw() {
            open.paren(b')', from);
        } else if kind == K::COMMA.raw() {
            open.paren(b',', from);
        } else if kind == K::ERROR_TOKEN.raw() && before.get(from..to) == Some("\"") {
            open.unclosed = true;
        } else if (to > before.len() && kind != K::STRING_TOKEN.raw() && kind != K::COMMENT.raw())
            || kind == K::CALL_WORD.raw()
        {
            // The end is inside a macro or a `name()`.
            let part = before.get(from..to.min(before.len())).unwrap_or_default();
            open.inside(part, from);
        }
    }
    OpenAtEnd {
        before,
        stage: before.get(open.stage..).unwrap_or(""),
        parens: open.parens,
    }
}

/// The call the end of `open` is inside (its innermost open `(`), with the number
/// of commas it has passed.
fn call_of(open: &OpenAtEnd<'_>) -> Option<(String, u32)> {
    let &(paren, commas) = open.parens.last()?;
    let bytes = open.before.as_bytes();
    let mut start = paren;
    while start > 0 {
        let c = bytes[start - 1];
        if c.is_ascii_alphanumeric() || c == b'_' || c == b'`' {
            start -= 1;
        } else {
            break;
        }
    }
    #[expect(
        clippy::string_slice,
        reason = "`start` and `paren` index ASCII bytes (name bytes or the `(`): char boundaries"
    )]
    let name = open.before[start..paren].trim_matches('`').to_string();
    if name.is_empty() {
        return None;
    }
    Some((name, commas))
}

/// [`call_of`] the end of `before`.
#[cfg(test)]
pub(crate) fn innermost_call(before: &str) -> Option<(String, u32)> {
    call_of(&open_at_end(before, before.len()))
}

pub(crate) fn parameters_from_signature(sig: &str) -> Vec<ParameterInformation> {
    let Some((head, rest)) = sig.split_once('(') else {
        return Vec::new();
    };
    // Up to the last `)`, which must come after the `(`.
    let inner = match rest.rsplit_once(')') {
        Some((inner, _)) => inner,
        None if head.contains(')') => return Vec::new(),
        None => rest,
    };
    if inner.is_empty() {
        return Vec::new();
    }
    let mut params = Vec::new();
    let mut depth = 0i32;
    let mut cur = String::new();
    for ch in inner.chars() {
        match ch {
            '(' => {
                depth += 1;
                cur.push(ch);
            }
            ')' => {
                depth -= 1;
                cur.push(ch);
            }
            ',' if depth == 0 => {
                push_param(&mut params, &cur);
                cur.clear();
            }
            _ => cur.push(ch),
        }
    }
    push_param(&mut params, &cur);
    params
}

fn push_param(out: &mut Vec<ParameterInformation>, raw: &str) {
    let label = raw.trim();
    if label.is_empty() {
        return;
    }
    out.push(ParameterInformation {
        label: label.to_string(),
        documentation: None,
    });
}
