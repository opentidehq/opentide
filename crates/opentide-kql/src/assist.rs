//! Hover, completion and signature help: what the editor asks of a KQL
//! query at an offset, read from the catalog of its dialect and workspace.

use crate::lexer::lex_kql;
use crate::syntax::SyntaxKind as K;
use crate::{
    Catalog, CatalogRef, ColumnRow, Dialect, OperatorOption, ParamRow, catalog, check, schema,
};
use opentide_core::{
    CompletionItem, CompletionKind, ParameterInformation, SignatureHelp, SignatureInformation,
};
use std::collections::{BTreeSet, HashMap};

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

fn last_operator(before: &str) -> Option<String> {
    first_word(before.rsplit('|').next()?)
}

/// The operator name `chunk` starts with, in lower case.
fn first_word(chunk: &str) -> Option<String> {
    let op = chunk
        .trim_start()
        .split(|c: char| !(c.is_ascii_alphanumeric() || c == '-'))
        .next()?
        .to_ascii_lowercase();
    if op.is_empty() { None } else { Some(op) }
}

/// A token before the cursor: its kind and where it starts and ends.
type Before = (K, usize, usize);

/// How many strings left open on a line of their own [`lexemes_before`] reads
/// past: each one reads the rest of the text again.
const OPEN_STRINGS: usize = 32;

/// The lexemes of `before`, the text up to the cursor. The lexer gives a
/// string left open the rest of the text; here one whose line ends before the
/// cursor holds that line only, so what is typed below it is still read. A
/// fenced string may span lines, and keeps the rest.
fn lexemes_before(before: &str) -> Vec<Before> {
    let mut out: Vec<Before> = Vec::new();
    let mut from = 0;
    for resumed in 0..=OPEN_STRINGS {
        let rest = before.get(from..).unwrap_or_default();
        let mut next = None;
        for lexeme in lex_kql(rest) {
            let (start, end) = (
                usize::from(lexeme.range.start()),
                usize::from(lexeme.range.end()),
            );
            let kind = K::from_raw(lexeme.kind);
            if kind == K::ERROR_TOKEN && resumed < OPEN_STRINGS {
                let text = rest.get(start..end).unwrap_or_default();
                let string = text.trim_start_matches(['h', 'H', '@']);
                if string.starts_with(['"', '\''])
                    && let Some(line) = text.find('\n')
                {
                    let cut = from + start + line;
                    out.push((kind, from + start, cut));
                    next = Some(cut);
                    break;
                }
            }
            out.push((kind, from + start, from + end));
        }
        match next {
            Some(at) => from = at,
            None => break,
        }
    }
    out
}

/// The step of a pipeline the cursor is in, read from the lexemes before it: a
/// `|` in a string, a comment or a closed bracket starts no step here.
struct Step<'a> {
    /// The query before the step's `|`; `None` for a statement's first step.
    input: Option<&'a str>,
    /// The step up to the cursor, from its first word.
    text: &'a str,
    /// The cursor is in a comment.
    in_comment: bool,
}

impl<'a> Step<'a> {
    fn at_end_of(before: &'a str) -> Self {
        /// Where a step starts: its `|`, if it has one, and its first word.
        #[derive(Clone, Copy, Default)]
        struct Start {
            pipe: Option<usize>,
            word: Option<usize>,
        }
        let lexemes = lexemes_before(before);
        // The step the text is in, and those of the brackets open around it. An
        // open bracket is in its step until a `|` in it; a closing bracket
        // that none opens closes nothing.
        let mut step = Start::default();
        let mut around: Vec<Start> = Vec::new();
        for &(kind, at, _) in &lexemes {
            match kind {
                K::WHITESPACE | K::COMMENT => continue,
                K::PIPE => {
                    step = Start {
                        pipe: Some(at),
                        word: None,
                    };
                    continue;
                }
                K::SEMICOLON => {
                    step = Start::default();
                    continue;
                }
                _ => {}
            }
            step.word.get_or_insert(at);
            match kind {
                K::L_PAREN | K::L_BRACKET | K::L_BRACE => around.push(step),
                K::R_PAREN | K::R_BRACKET | K::R_BRACE => step = around.pop().unwrap_or(step),
                _ => {}
            }
        }
        Self {
            input: step.pipe.and_then(|at| before.get(..at)),
            text: before
                .get(step.word.unwrap_or(before.len())..)
                .unwrap_or_default(),
            in_comment: lexemes.last().is_some_and(|l| l.0 == K::COMMENT),
        }
    }

    /// The cursor is where the step's operator goes: after the `|`, or in the
    /// word that follows it.
    fn names_operator(&self) -> bool {
        self.input.is_some()
            && !self.in_comment
            && self
                .text
                .chars()
                .all(|c| c.is_ascii_alphanumeric() || matches!(c, '-' | '_'))
    }
}

const COLUMN_OPERATORS: &[&str] = &[
    "where",
    "filter",
    "project",
    "project-away",
    "project-keep",
    "project-reorder",
    "extend",
    "summarize",
    "distinct",
    "sort",
    "order",
    "top",
    "parse",
];

pub fn completions(source: &str, offset: usize, profile: Dialect) -> Vec<CompletionItem> {
    // An offset inside a character (a decoded escape) completes nothing.
    let Some(before) = source.get(..offset.min(source.len())) else {
        return Vec::new();
    };
    let workspace = Catalog::for_workspace(profile, source);
    let catalog = &*workspace;
    let step = Step::at_end_of(before);
    if step.names_operator() {
        return catalog
            .operators
            .iter()
            .map(|o| {
                complete_item(
                    o.name.clone(),
                    CompletionKind::Operator,
                    o.docs.clone(),
                    o.docs.clone(),
                )
            })
            .collect();
    }
    let trimmed = before.trim_end();
    let lower = trimmed.to_ascii_lowercase();
    if lower.ends_with("evaluate") && before.ends_with(' ') || lower.ends_with("| evaluate") {
        return catalog
            .plugins
            .iter()
            .map(|p| {
                complete_item(
                    p.name.clone(),
                    CompletionKind::Plugin,
                    p.docs.clone(),
                    p.docs.clone(),
                )
            })
            .collect();
    }
    if let Some(items) = option_value_completions(catalog, before) {
        return items;
    }
    if let Some(items) = column_completions(catalog, source, &step) {
        return items;
    }
    let mut items: Vec<CompletionItem> = catalog
        .functions
        .iter()
        .filter(|f| f.deprecated.is_none())
        .map(|f| {
            complete_item(
                f.name.clone(),
                CompletionKind::Function,
                f.docs.clone().or(f.signature.clone()),
                f.docs.clone(),
            )
        })
        .collect();
    items.extend(catalog.tables.iter().map(|t| {
        complete_item(
            t.name.clone(),
            CompletionKind::Table,
            t.docs.clone(),
            t.docs.clone(),
        )
    }));
    items.extend(
        catalog
            .scalar_operators
            .iter()
            .filter(|o| o.deprecated.is_none())
            .map(|o| {
                complete_item(
                    o.name.clone(),
                    CompletionKind::Operator,
                    o.docs.clone(),
                    o.docs.clone(),
                )
            }),
    );
    items.extend(catalog.plugins.iter().map(|p| {
        complete_item(
            p.name.clone(),
            CompletionKind::Plugin,
            p.docs.clone(),
            p.docs.clone(),
        )
    }));
    items.extend(catalog.types.iter().map(|t| {
        complete_item(
            t.clone(),
            CompletionKind::Type,
            Some("KQL scalar type".into()),
            None,
        )
    }));
    if let Some(op) = last_operator(before) {
        let opts = catalog.options_for(&op);
        if !opts.is_empty() && text_after_operator(before, &op).trim().is_empty() {
            items.extend(prefix_option_items(&op, &opts));
        }
    }
    items
}

/// The values of an option the cursor is completing (`kind=` and the
/// like), or `None` when it completes none.
fn option_value_completions(catalog: &Catalog, before: &str) -> Option<Vec<CompletionItem>> {
    if let Some(OpenCall {
        name: call,
        commas: index,
        ..
    }) = innermost_call(before)
    {
        let named = before.trim_end().to_ascii_lowercase();
        if let Some(opt) = catalog.options.iter().find(|opt| {
            opt.operator.eq_ignore_ascii_case(call)
                && !opt.values.is_empty()
                && named.ends_with(&format!("{}=", opt.name.to_ascii_lowercase()))
        }) {
            return Some(
                opt.values
                    .iter()
                    .map(|value| {
                        complete_item(
                            value.clone(),
                            CompletionKind::Keyword,
                            Some(format!("{call} {}", opt.name)),
                            opt.docs.clone(),
                        )
                    })
                    .collect(),
            );
        }
        let argument_options: Vec<&OperatorOption> = catalog
            .options
            .iter()
            .filter(|o| {
                o.operator.eq_ignore_ascii_case(call)
                    && o.parameter_index == Some(index)
                    && !o.values.is_empty()
            })
            .collect();
        if !argument_options.is_empty() {
            return Some(
                argument_options
                    .iter()
                    .flat_map(|opt| {
                        opt.values.iter().map(|value| {
                            complete_item(
                                value.clone(),
                                CompletionKind::Keyword,
                                Some(format!("{call} {}", opt.name)),
                                opt.docs.clone(),
                            )
                        })
                    })
                    .collect(),
            );
        }
    }
    if let Some(op) = last_operator(before) {
        let opts = catalog.options_for(&op);
        if !opts.is_empty() {
            let after = text_after_operator(before, &op);
            if let Some(opt) = trailing_equals_option(after, &opts) {
                return Some(
                    opt.values
                        .iter()
                        .map(|value| {
                            complete_item(
                                value.clone(),
                                CompletionKind::Keyword,
                                Some(format!("{op} {}", opt.name)),
                                opt.docs.clone(),
                            )
                        })
                        .collect(),
                );
            }
        }
    }
    None
}

/// The columns offered after a column operator, or `None` when the cursor
/// is not after one or no column is known: the ones the steps before it leave
/// (#4394). Where nothing says what the source holds (a table the catalog does
/// not know), the ones of [`source_columns`] come with them.
fn column_completions(
    catalog: &Catalog,
    source: &str,
    step: &Step<'_>,
) -> Option<Vec<CompletionItem>> {
    let op = first_word(step.text)?;
    if !COLUMN_OPERATORS.iter().any(|n| *n == op) {
        return None;
    }
    let schema = step
        .input
        .and_then(|input| check::schema_after(input, catalog));
    let mut items = Vec::new();
    let mut seen = BTreeSet::new();
    if let Some(schema) = &schema {
        let mut rows = HashMap::new();
        for column in schema.columns.iter() {
            if seen.insert(column.name.as_str()) {
                items.push(column_item(catalog, column, &mut rows));
            }
        }
    }
    if schema.as_ref().is_none_or(schema::Schema::source_unknown) {
        for col in source_columns(catalog, source) {
            let removed = schema.as_ref().is_some_and(|s| s.was_removed(&col.name));
            if !removed && seen.insert(&col.name) {
                items.push(row_item(col));
            }
        }
    }
    if items.is_empty() {
        return None;
    }
    let opts = catalog.options_for(&op);
    let after = step.text.get(op.len()..).unwrap_or_default();
    if !opts.is_empty() && after.trim().is_empty() {
        items.extend(prefix_option_items(&op, &opts));
    }
    Some(items)
}

/// The columns of the tables `source` names; with none named, the
/// hand-written ones, not the whole reference.
fn source_columns<'a>(catalog: &'a Catalog, source: &str) -> Vec<&'a ColumnRow> {
    let mentioned = catalog.mentioned_tables(source);
    if mentioned.is_empty() {
        catalog
            .columns
            .iter()
            .filter(|c| c.hand_written())
            .collect()
    } else {
        mentioned
            .iter()
            .flat_map(|t| catalog.columns_for_table(&t.name))
            .collect()
    }
}

/// The catalog's rows of a table, by column name.
type TableRows<'a> = HashMap<&'a str, &'a ColumnRow>;

/// The item of a column the pipeline holds: the catalog's row for one its
/// table still has as it was, else its type and where it comes from. `tables`
/// keeps the rows of each table read.
fn column_item<'a>(
    catalog: &'a Catalog,
    column: &schema::Column,
    tables: &mut HashMap<String, TableRows<'a>>,
) -> CompletionItem {
    let from = match (&column.made_by, &column.origin) {
        (Some(by), _) => Some(by.keyword().to_owned()),
        (None, Some(schema::Origin::Table(table) | schema::Origin::Generated(table))) => {
            let rows = tables.entry(table.to_string()).or_insert_with(|| {
                let mut rows = TableRows::new();
                for row in catalog.columns_for_table(table) {
                    rows.entry(&*row.name).or_insert(row);
                }
                rows
            });
            if let Some(row) = rows.get(column.name.as_str()) {
                return row_item(row);
            }
            Some(table.to_string())
        }
        (None, Some(schema::Origin::Asim { schema, .. })) => Some(format!("ASIM {schema}")),
        (None, None) => None,
    };
    let type_name = column.type_name.as_deref().unwrap_or("column");
    let detail = match from {
        Some(from) => format!("{from} ({type_name})"),
        None => type_name.to_owned(),
    };
    complete_item(
        column.name.clone(),
        CompletionKind::Column,
        Some(detail),
        None,
    )
}

fn row_item(col: &ColumnRow) -> CompletionItem {
    let detail = format!(
        "{} ({})",
        col.table,
        col.type_name.as_deref().unwrap_or("column")
    );
    complete_item(
        col.name.to_string(),
        CompletionKind::Column,
        Some(detail),
        col.docs.as_deref().map(str::to_owned),
    )
}

pub(crate) fn text_after_operator<'a>(before: &'a str, op: &str) -> &'a str {
    let chunk = before.rsplit('|').next().unwrap_or(before);
    let lower = chunk.to_ascii_lowercase();
    let op_l = op.to_ascii_lowercase();
    if let Some(idx) = lower.find(&op_l) {
        let end = idx + op_l.len();
        let next = lower.as_bytes().get(end).copied();
        let boundary = match next {
            None => true,
            Some(b) if b.is_ascii_alphanumeric() || b == b'-' || b == b'_' => false,
            Some(_) => true,
        };
        if boundary {
            // `lower` is `chunk` with only ASCII letters changed: the same
            // byte offsets and char boundaries.
            let rest = chunk.get(end..);
            debug_assert!(rest.is_some(), "{end} in {chunk:?}");
            return rest.unwrap_or_default();
        }
    }
    ""
}

fn trailing_equals_option<'a>(
    after: &str,
    options: &[&'a OperatorOption],
) -> Option<&'a OperatorOption> {
    let lower = after.trim_start().to_ascii_lowercase();
    options
        .iter()
        .copied()
        .filter(|opt| !opt.values.is_empty())
        .filter(|opt| {
            let key = format!("{}=", opt.name.to_ascii_lowercase());
            lower.ends_with(&key)
        })
        .max_by_key(|opt| opt.name.len())
}

fn prefix_option_items(op: &str, options: &[&OperatorOption]) -> Vec<CompletionItem> {
    let mut items = Vec::new();
    for opt in options {
        match opt.place.as_deref() {
            Some("value") => {
                for value in &opt.values {
                    items.push(complete_item(
                        value.clone(),
                        CompletionKind::Keyword,
                        Some(format!("{op} {}", opt.name)),
                        opt.docs.clone(),
                    ));
                }
            }
            // `render`'s `with (…)` properties are offered nowhere else.
            Some("with") => {}
            Some("token" | "alongside") => {
                items.push(complete_item(
                    opt.name.clone(),
                    CompletionKind::Keyword,
                    opt.docs.clone(),
                    opt.docs.clone(),
                ));
            }
            _ => {
                let label = if opt.name.ends_with('=') {
                    opt.name.clone()
                } else {
                    format!("{}=", opt.name)
                };
                items.push(complete_item(
                    label,
                    CompletionKind::Keyword,
                    opt.docs.clone(),
                    opt.docs.clone(),
                ));
            }
        }
    }
    items
}

/// Hover at byte `offset` of `source` (an LSP host converts the editor's
/// UTF-16 position once, with `opentide_core::position_to_offset`).
pub fn hover(source: &str, offset: usize, profile: Dialect) -> Option<String> {
    let offset = offset.min(source.len());
    // An offset inside a character (a decoded escape) has nothing to show.
    if !source.is_char_boundary(offset) {
        return None;
    }
    let workspace = Catalog::for_workspace(profile, source);
    let catalog = &*workspace;
    let word = word_at(source, offset)?;
    if let Some(md) = column_hover(source, offset, &workspace) {
        return Some(md);
    }
    if let Some(parser) = catalog.asim_parser(&word) {
        return Some(asim_hover(parser));
    }
    catalog_hover(catalog, source, &word)
}

/// The hover of a catalog entry named `word`: operator, function, table,
/// plugin, type, join kind or column.
fn catalog_hover(catalog: &Catalog, source: &str, word: &str) -> Option<String> {
    if let Some(op) = catalog.operator(word) {
        let mut md = format!(
            "**{}** (tabular operator)\n\n{}",
            op.name,
            op.docs.clone().unwrap_or_default()
        );
        if let Some(c) = &op.citation {
            md.push_str(&format!("\n\n[Microsoft Learn]({c})"));
        }
        return Some(md);
    }
    if let Some(op) = catalog
        .scalar_operators
        .iter()
        .find(|o| o.name.eq_ignore_ascii_case(word))
    {
        let mut md = format!(
            "**{}** (scalar operator)\n\n{}",
            op.name,
            op.docs.clone().unwrap_or_default()
        );
        if let Some(c) = &op.citation {
            md.push_str(&format!("\n\n[Microsoft Learn]({c})"));
        }
        return Some(md);
    }
    if let Some(f) = catalog.function(word) {
        let mut md = format!(
            "**{}** {}\n\n{}",
            f.name,
            f.signature.clone().unwrap_or_default(),
            f.docs.clone().unwrap_or_default()
        );
        if let Some(c) = &f.citation {
            md.push_str(&format!("\n\n[Microsoft Learn]({c})"));
        }
        return Some(md);
    }
    table_or_other_hover(catalog, source, word)
}

/// The hover of a table, plugin, type, join kind or column named `word`.
fn table_or_other_hover(catalog: &Catalog, source: &str, word: &str) -> Option<String> {
    if let Some(t) = catalog.table(word) {
        let cols = catalog.columns_for_table(&t.name);
        let mut md = format!(
            "**{}** table\n\n{}",
            t.name,
            t.docs.clone().unwrap_or_default()
        );
        if !cols.is_empty() {
            md.push_str("\n\n**Columns**\n");
            for col in cols.iter().take(24) {
                md.push_str(&format!(
                    "\n- `{}` _{}_ — {}",
                    col.name,
                    col.type_name.as_deref().unwrap_or("column"),
                    col.docs.as_deref().unwrap_or("")
                ));
            }
            if cols.len() > 24 {
                md.push_str(&format!("\n- … {} more", cols.len() - 24));
            }
        }
        if t.declared {
            md.push_str("\n\nColumns declared in visibility.toml.");
        }
        if let Some(c) = &t.citation {
            md.push_str(&format!("\n\n[Microsoft Learn]({c})"));
        }
        return Some(md);
    }
    if let Some(p) = catalog.plugin(word) {
        let mut md = format!(
            "**{}** (evaluate plugin)\n\n{}",
            p.name,
            p.docs.clone().unwrap_or_default()
        );
        if let Some(c) = &p.citation {
            md.push_str(&format!("\n\n[Microsoft Learn]({c})"));
        }
        if let Some(w) = &p.warning {
            md.push_str(&format!("\n\nWarning: `{w}`"));
        }
        return Some(md);
    }
    if catalog.types.iter().any(|t| t.eq_ignore_ascii_case(word)) {
        return Some(format!("**{word}** (KQL scalar type)"));
    }
    if catalog.is_join_kind(word) {
        return Some(format!(
            "**{word}** (`join kind=`)\n\nJoin flavor. See [join operator](https://learn.microsoft.com/kusto/query/join-operator)."
        ));
    }
    if let Some(col) = catalog.resolve_column(source, word) {
        let mut md = format!(
            "**{}** column on `{}` (`{}`)\n\n{}",
            col.name,
            col.table,
            col.type_name.as_deref().unwrap_or("column"),
            col.docs.clone().unwrap_or_default()
        );
        if col.declared {
            md.push_str("\n\nDeclared in visibility.toml.");
        }
        if let Some(c) = &col.citation {
            md.push_str(&format!("\n\n[Microsoft Learn]({c})"));
        }
        return Some(md);
    }
    None
}

#[expect(
    clippy::cast_possible_truncation,
    reason = "a signature has a handful of parameters, far below u32::MAX"
)]
pub fn signature_help(source: &str, offset: usize, profile: Dialect) -> Option<SignatureHelp> {
    // An offset inside a character (a decoded escape) has nothing to show.
    let before = source.get(..offset.min(source.len()))?;
    let workspace = Catalog::for_workspace(profile, source);
    let catalog = &*workspace;
    if let Some(call) = innermost_call(before)
        && let Some(mut help) = signature_for_name(catalog, call.name, call.commas)
    {
        // `f(a=1, b=` is on parameter `b`, wherever it is in the list.
        if let Some((arg, _)) = call.argument.split_once('=') {
            let arg = arg.trim();
            if let Some(index) = help.signatures.first().and_then(|s| {
                s.parameters
                    .iter()
                    .position(|p| p.label.split(':').next().map(str::trim) == Some(arg))
            }) {
                help.active_parameter = index as u32;
            }
        }
        return Some(help);
    }
    let step = Step::at_end_of(before);
    if let Some(op_name) = first_word(step.text)
        && let Some(op) = catalog.operator(&op_name)
        && let Some(sig) = op.signature.clone()
    {
        let params = parameter_list(&op.parameters, &sig);
        let active = active_operator_parameter(step.text, &params);
        return Some(SignatureHelp {
            signatures: vec![SignatureInformation {
                label: sig,
                documentation: op.docs.clone(),
                parameters: params,
            }],
            active_signature: 0,
            active_parameter: active,
        });
    }
    None
}

/// Hover for a column the query reads or defines: its name and type as the
/// pipeline has them at that point, and where it comes from.
fn column_hover(source: &str, offset: usize, catalog: &CatalogRef) -> Option<String> {
    let analysis = check::columns(source, catalog);
    let column = analysis.column_at(offset)?;
    let type_name = column.type_name.as_deref().unwrap_or("unknown type");
    let mut md = format!("**{}** column (`{type_name}`)", column.name);
    match (&column.renamed_from, &column.made_by) {
        (Some(old), Some(by)) => {
            md.push_str(&format!("\n\nRenamed from `{old}` by `{}`.", by.keyword()));
        }
        (None, Some(by)) => md.push_str(&format!("\n\nMade by `{}`.", by.keyword())),
        (_, None) => match &column.origin {
            Some(schema::Origin::Asim { schema, class }) => {
                md.push_str(&format!("\n\n{class} field of the ASIM `{schema}` schema."));
                let values = catalog::asim().values(schema, &column.name);
                if !values.is_empty() {
                    let list: Vec<String> = values.iter().map(|v| format!("`{v}`")).collect();
                    md.push_str(&format!("\n\nValues: {}.", list.join(", ")));
                }
                if let Some(c) = catalog::asim().citation(schema) {
                    md.push_str(&format!("\n\n[ASIM {schema} schema]({c})"));
                }
            }
            origin => {
                // The origin table's own row: a column of `union A, B` or of
                // the right side of a `join` is described from its table.
                let row = match origin {
                    Some(schema::Origin::Table(table) | schema::Origin::Generated(table)) => {
                        catalog
                            .columns_for_table(table)
                            .into_iter()
                            .find(|c| *c.table == **table && *c.name == *column.name)
                    }
                    _ => None,
                }
                .or_else(|| catalog.resolve_column(source, &column.name));
                if let Some(row) = row {
                    md.push_str(&format!("\n\nOn `{}`.", row.table));
                    if let Some(docs) = &row.docs {
                        md.push_str(&format!(" {docs}"));
                    }
                    if row.declared {
                        md.push_str("\n\nDeclared in visibility.toml.");
                    }
                    if let Some(c) = &row.citation {
                        md.push_str(&format!("\n\n[Microsoft Learn]({c})"));
                    }
                }
            }
        },
    }
    Some(md)
}

fn asim_signature(parser: &catalog::AsimParser) -> String {
    let params: Vec<String> = parser
        .params
        .iter()
        .map(|p| match &p.default {
            Some(d) => format!("{}: {} = {d}", p.name, p.type_name),
            None => format!("{}: {}", p.name, p.type_name),
        })
        .collect();
    format!("{}({})", parser.name, params.join(", "))
}

fn asim_hover(parser: &catalog::AsimParser) -> String {
    let asim = catalog::asim();
    let kind = if parser.unifying {
        "unifying ASIM parser"
    } else {
        "ASIM parser"
    };
    let mut md = format!(
        "**{}** ({kind}, {} schema)\n\n`{}`",
        parser.name,
        parser.schema,
        asim_signature(parser)
    );
    if let Some(columns) = asim.schemas.get(&parser.schema).map(|s| s.columns.len()) {
        md.push_str(&format!(
            "\n\nReturns rows in the ASIM {} schema ({columns} columns).",
            parser.schema
        ));
    }
    if let Some(c) = asim.citation(&parser.schema) {
        md.push_str(&format!("\n\n[ASIM {} schema]({c})", parser.schema));
    }
    md
}

#[expect(
    clippy::cast_possible_truncation,
    reason = "a signature has a handful of parameters, far below u32::MAX"
)]
fn signature_for_name(catalog: &Catalog, name: &str, active: u32) -> Option<SignatureHelp> {
    if let Some(parser) = catalog.asim_parser(name) {
        let parameters: Vec<ParameterInformation> = parser
            .params
            .iter()
            .map(|p| ParameterInformation {
                label: match &p.default {
                    Some(d) => format!("{}: {} = {d}", p.name, p.type_name),
                    None => format!("{}: {}", p.name, p.type_name),
                },
                documentation: Some(format!(
                    "Filters the rows the parser returns ({}).",
                    p.type_name
                )),
            })
            .collect();
        let active = active.min(parameters.len().saturating_sub(1) as u32);
        return Some(SignatureHelp {
            signatures: vec![SignatureInformation {
                label: asim_signature(parser),
                documentation: Some(format!(
                    "ASIM parser for the {} schema. Pass filters by name: `{}(starttime=ago(1d))`.",
                    parser.schema, parser.name
                )),
                parameters,
            }],
            active_signature: 0,
            active_parameter: active,
        });
    }
    if let Some(f) = catalog.function(name) {
        let sig = f.signature.clone().unwrap_or_else(|| format!("{name}(…)"));
        let params = parameter_list(&f.parameters, &sig);
        let active = active.min(params.len().saturating_sub(1) as u32);
        return Some(SignatureHelp {
            signatures: vec![SignatureInformation {
                label: sig,
                documentation: f.docs.clone(),
                parameters: params,
            }],
            active_signature: 0,
            active_parameter: active,
        });
    }
    if let Some(plugin) = catalog.plugin(name) {
        let sig = plugin.signature.clone()?;
        let params = parameter_list(&plugin.parameters, &sig);
        let active = active.min(params.len().saturating_sub(1) as u32);
        return Some(SignatureHelp {
            signatures: vec![SignatureInformation {
                label: sig,
                documentation: plugin.docs.clone(),
                parameters: params,
            }],
            active_signature: 0,
            active_parameter: active,
        });
    }
    None
}

fn parameter_list(params: &[ParamRow], signature: &str) -> Vec<ParameterInformation> {
    if !params.is_empty() {
        return params
            .iter()
            .map(|param| ParameterInformation {
                label: param.name.clone(),
                documentation: param.docs.clone(),
            })
            .collect();
    }
    parameters_from_signature(signature)
}

/// Whether `step`, in lower case, is a `join` past its own `where`, outside
/// every parenthesis (`join (T | where x) where P`).
fn says_join_where(step: &str) -> bool {
    let mut depth = 0_usize;
    let outside: String = step
        .chars()
        .filter(|c| {
            match c {
                '(' => depth += 1,
                ')' => depth = depth.saturating_sub(1),
                _ => {}
            }
            depth == 0
        })
        .collect();
    outside.trim_start().starts_with("join") && outside.replace(')', " ").contains(" where ")
}

#[expect(
    clippy::cast_possible_truncation,
    reason = "a signature has a handful of parameters, far below u32::MAX"
)]
fn active_operator_parameter(before: &str, params: &[ParameterInformation]) -> u32 {
    let lower = before.to_ascii_lowercase();
    if (lower.contains(" on ") || says_join_where(&lower))
        && let Some(index) = params.iter().position(|param| {
            let label = param.label.to_ascii_lowercase();
            label.contains("condition") || label.contains("attribute") || label == "on"
        })
    {
        return index as u32;
    }
    if lower.contains("kind=")
        && let Some(index) = params.iter().position(|param| {
            let label = param.label.to_ascii_lowercase();
            label.contains("kind") || label.contains("flavor")
        })
    {
        return index as u32;
    }
    0
}

/// The call the cursor is in, at the end of the text before it.
#[derive(Debug, PartialEq, Eq)]
pub(crate) struct OpenCall<'a> {
    pub(crate) name: &'a str,
    /// The commas of its own list before the cursor.
    pub(crate) commas: u32,
    /// The argument the cursor is in, up to the cursor.
    argument: &'a str,
}

/// The innermost call still open at the end of `before`, read from its
/// lexemes: a parenthesis or a comma in a string or a comment is text (#4635).
pub(crate) fn innermost_call(before: &str) -> Option<OpenCall<'_>> {
    // Each open parenthesis: where it is, its commas, where its last argument starts.
    let mut open: Vec<(usize, u32, usize)> = Vec::new();
    for (kind, start, end) in lexemes_before(before) {
        match kind {
            K::L_PAREN => open.push((start, 0, end)),
            K::R_PAREN => {
                open.pop();
            }
            K::COMMA => {
                if let Some((_, commas, argument)) = open.last_mut() {
                    *commas += 1;
                    *argument = end;
                }
            }
            _ => {}
        }
    }
    let (paren, commas, argument) = open.pop()?;
    let head = before.get(..paren)?;
    let start = opentide_core::word_start(head, |c| {
        c.is_ascii_alphanumeric() || matches!(c, '_' | '-')
    });
    let name = head.get(start..).filter(|name| !name.is_empty())?;
    Some(OpenCall {
        name,
        commas,
        argument: before.get(argument..)?,
    })
}

pub(crate) fn parameters_from_signature(sig: &str) -> Vec<ParameterInformation> {
    let (head, rest) = sig.split_once('(').unwrap_or(("", sig));
    // Up to the last `)`, which must come after the `(`.
    let inner = match rest.rsplit_once(')') {
        Some((inner, _)) => inner,
        None if head.contains(')') => return Vec::new(),
        None => rest,
    };
    inner
        .split(',')
        .map(|p| p.trim())
        .filter(|p| !p.is_empty() && *p != "…")
        .map(|p| ParameterInformation {
            label: p.to_string(),
            documentation: None,
        })
        .collect()
}

pub(crate) fn word_at(source: &str, offset: usize) -> Option<String> {
    let bytes = source.as_bytes();
    if bytes.is_empty() {
        return None;
    }
    let mut i = offset.min(bytes.len().saturating_sub(1));
    while i > 0 && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_' || bytes[i] == b'-') {
        i -= 1;
    }
    if bytes[i] == b'!' {
        // keep `!has` / `!in` as a single operator token
    } else if !(bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
        i += 1;
    }
    let start = i;
    let mut j = offset.min(bytes.len());
    while j < bytes.len()
        && (bytes[j].is_ascii_alphanumeric()
            || bytes[j] == b'_'
            || bytes[j] == b'-'
            || bytes[j] == b'~')
    {
        j += 1;
    }
    if start >= j {
        None
    } else {
        // `start` is at a `!` or a name byte that follows a byte no name
        // holds, and `j` ends a run of ASCII name bytes: char boundaries.
        let word = source.get(start..j);
        debug_assert!(word.is_some(), "{start}..{j} in {} bytes", source.len());
        word.map(str::to_string)
    }
}

#[cfg(test)]
mod tests {
    use super::says_join_where;

    /// The `where` of a join's own, not one of its right side.
    #[test]
    fn a_join_says_where_outside_its_parentheses() {
        for (step, says) in [
            ("join t where ", true),
            ("join kind=inner (t | where x == 1) where p", true),
            ("join (t | where x == 1) on p", false),
            ("join (t | where x", false),
            ("join t on x", false),
            ("lookup t where p", false),
        ] {
            assert_eq!(says_join_where(step), says, "{step}");
        }
    }
}
