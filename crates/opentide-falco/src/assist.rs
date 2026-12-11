//! Hover and completion on a Falco condition and on an output template, and
//! the tree's reading of the byte a hover is on.

use crate::catalog::Lookup;
use crate::cst::parse_memo;
use crate::syntax::{SyntaxKind as K, SyntaxNode, SyntaxToken};
use crate::{Catalog, Context, FALCO_DOCS, Field, MODIFIABLE, compile, cut, expr};
use opentide_core::CompletionItem;
use opentide_core::sysdig::{Definition, DefinitionKind};
use rowan::{NodeOrToken, TextSize};

// ---------------------------------------------------------------------------
// Hover and completion

const KEYWORDS: &[(&str, &str)] = &[
    ("and", "Both checks must match. Binds tighter than `or`."),
    ("or", "Either check matches."),
    (
        "not",
        "Negates the check that follows. Binds tighter than `and`.",
    ),
    (
        "in",
        "The field equals one of the values in the list: `proc.name in (bash, sh)`. A bare item that names a list is expanded.",
    ),
    (
        "intersects",
        "A multi-valued field shares at least one value with the list.",
    ),
    (
        "pmatch",
        "Path prefix match: the field is one of the paths in the list, or below one of them.",
    ),
    ("exists", "The field has a value for this event."),
    ("=", "Equal. `==` is the same operator."),
    ("==", "Equal. `=` is the same operator."),
    ("!=", "Not equal."),
    ("<", "Less than (numeric fields)."),
    ("<=", "Less than or equal (numeric fields)."),
    (">", "Greater than (numeric fields)."),
    (">=", "Greater than or equal (numeric fields)."),
    (
        "contains",
        "The string field contains the value (case-sensitive).",
    ),
    (
        "icontains",
        "The string field contains the value, ignoring case.",
    ),
    (
        "bcontains",
        "The binary buffer contains the bytes, given as hex (`bcontains 48656c6c6f`).",
    ),
    ("startswith", "The string field starts with the value."),
    (
        "bstartswith",
        "The binary buffer starts with the bytes, given as hex.",
    ),
    ("endswith", "The string field ends with the value."),
    (
        "glob",
        "The string field matches a glob pattern (`*`, `?`, `[...]`).",
    ),
    ("iglob", "Glob match, ignoring case."),
    (
        "regex",
        "The string field matches a regular expression (RE2).",
    ),
    ("tolower", "The field's value in lower case."),
    ("toupper", "The field's value in upper case."),
    ("b64", "The field's value, base64-decoded."),
    ("basename", "The last path element of the field's value."),
    (
        "len",
        "The length of the field's value, or the number of values of a list field.",
    ),
    (
        "join",
        "Joins a list into one string: `join(\",\", proc.aname)`. Needs libsinsp 0.24.0 or later.",
    ),
    (
        "concat",
        "Concatenates strings: `concat(proc.name, \"-\", proc.pname)`. Needs libsinsp 0.24.0 or later.",
    ),
    (
        "getopt",
        "Parses command-line options: `getopt(proc.args, \"nt:\")[t]` is the value of `-t`. Needs libsinsp 0.25.0 or later.",
    ),
    (
        "oneof",
        "Modifier: exactly one value of the list satisfies the operator: `proc.name = oneof (a, b)`. Needs libsinsp 0.25.0 or later.",
    ),
    (
        "anyof",
        "Modifier: at least one value of the list satisfies the operator: `fd.name startswith anyof (/etc, /usr)`. Needs libsinsp 0.25.0 or later.",
    ),
    (
        "allof",
        "Modifier: every value of the list satisfies the operator: `proc.cmdline contains allof (-e, -c)`. Needs libsinsp 0.25.0 or later.",
    ),
    (
        "val",
        "The value of another field, compared with this one: `proc.pname = val(proc.name)`.",
    ),
];

/// Hover at byte `offset` of `text` (a host converts the editor's UTF-16
/// position once, with `opentide_core::position_to_offset`).
pub fn hover(text: &str, offset: usize, ctx: &Context) -> Option<String> {
    let offset = offset.min(text.len());
    // An offset inside a character (a decoded escape) has nothing to show.
    if !text.is_char_boundary(offset) {
        return None;
    }
    let (kind, word) = hover_target(text, offset)?;
    let word = word.as_str();
    let catalog = Catalog::cached();
    match kind {
        "field_name" => field_hover(word, ctx),
        "identifier" | "bare_string" => {
            if let Some(condition) = ctx.macros.get(word) {
                return Some(format!(
                    "**`{word}`** (macro, this block)\n\n{}",
                    fenced(condition)
                ));
            }
            if let Some(items) = ctx.lists.get(word) {
                return Some(format!(
                    "**`{word}`** (list, this block)\n\n`{}`",
                    items.join(", ")
                ));
            }
            // The workspace's `sysdig-falco.toml` entries come before the
            // snapshot (sysdig-1.1 1.13).
            if kind == "identifier"
                && let Some(shown) = workspace_hover(word, DefinitionKind::Macro, ctx)
            {
                return Some(shown);
            }
            if let Some(shown) = workspace_hover(word, DefinitionKind::List, ctx) {
                return Some(shown);
            }
            if ctx.snapshotted() {
                // With a snapshot, the tenants' definitions, never the
                // bundled defaults (sysdig-1.1 1.7).
                if kind == "identifier"
                    && let Some(shown) = tenant_hover(word, "macro", ctx)
                {
                    return Some(shown);
                }
                if let Some(shown) = tenant_hover(word, "list", ctx) {
                    return Some(shown);
                }
                return catalog
                    .event(word)
                    .map(|kind| format!("**`{word}`** (Falco {kind} event)"));
            }
            if kind == "identifier"
                && let Some(m) = catalog.macros.get(word)
            {
                return Some(format!(
                    "**`{word}`** (macro, Falco default rules)\n\n{}\n\nDefined in `{}`.{}",
                    fenced(&m.condition),
                    m.origin,
                    also_defined(&m.also)
                ));
            }
            if let Some(l) = catalog.lists.get(word) {
                return Some(format!(
                    "**`{word}`** (list, Falco default rules)\n\n`{}`\n\nDefined in `{}`.{}",
                    l.items.join(", "),
                    l.origin,
                    also_defined(&l.also)
                ));
            }
            catalog
                .event(word)
                .map(|kind| format!("**`{word}`** (Falco {kind} event)"))
        }
        _ => KEYWORDS
            .iter()
            .find(|(k, _)| *k == word)
            .map(|(k, d)| keyword_hover(k, d, text, offset, ctx)),
    }
}

/// A keyword's hover. In a Sysdig block an operator modifier says Sysdig
/// refuses it on every source, with `falco_modifier_unsupported`'s advice for
/// the operator it modifies, in place of the libsinsp release that added it.
fn keyword_hover(k: &str, doc: &str, text: &str, offset: usize, ctx: &Context) -> String {
    if ctx.sysdig && expr::MODIFIERS.contains(&k) {
        let what = doc.split(" Needs libsinsp").next().unwrap_or(doc);
        // The parser reads a modifier only after an operator that takes one.
        let refused = modifier_base(text, offset).map_or_else(
            || format!("Sysdig does not parse the `{k}` operator modifier and refuses the rule"),
            |base| compile::modifier_message(&base, k),
        );
        return format!(
            "**`{k}`** (Falco)\n\n{what}\n\n{refused}. Sysdig refuses every operator modifier, \
             on every source (`falco_modifier_unsupported`).\n\n[Falco docs]({FALCO_DOCS})"
        );
    }
    format!("**`{k}`** (Falco)\n\n{doc}\n\n[Falco docs]({FALCO_DOCS})")
}

/// The operator the modifier at byte `offset` modifies (`=` in `= anyof`).
fn modifier_base(text: &str, offset: usize) -> Option<String> {
    let parsed = parse_memo(text);
    let token = token_at(&parsed.0, TextSize::from(u32::try_from(offset).ok()?))?;
    let modifier = token.parent()?;
    if modifier.kind() != K::OperatorModifier {
        return None;
    }
    let op = modifier.prev_sibling()?;
    let base: String = op.text().to_string().split_whitespace().collect();
    Some(base)
}

/// `condition` in a Markdown code block of Falco, fenced with more
/// backticks than any run of them it holds, so a condition from a snapshot
/// cannot close the block early.
fn fenced(condition: &str) -> String {
    let longest = condition
        .split(|c| c != '`')
        .map(str::len)
        .max()
        .unwrap_or(0);
    let fence = "`".repeat(longest.max(2) + 1);
    format!("{fence}falco\n{condition}\n{fence}")
}

/// Hover of the tenant macro or list (`what`) `word`: each distinct
/// definition with the tenants whose snapshot gives it, then the tenants
/// whose snapshot lacks it. `None` when no tenant defines it.
fn tenant_hover(word: &str, what: &str, ctx: &Context) -> Option<String> {
    let shown = |definition: String| -> String {
        if what == "macro" {
            fenced(&definition)
        } else {
            format!("`{definition}`")
        }
    };
    let definitions: Vec<(String, Vec<&str>)> = if what == "macro" {
        ctx.tenant_macro(word)
            .into_iter()
            .map(|(condition, tenants)| (condition.to_owned(), tenants))
            .collect()
    } else {
        ctx.tenant_list(word)
            .into_iter()
            .map(|(items, tenants)| (items.join(", "), tenants))
            .collect()
    };
    let lacking = if what == "macro" {
        ctx.lacking_macro(word)
    } else {
        ctx.lacking_list(word)
    };
    let mut out = match definitions.as_slice() {
        [] => return None,
        [(definition, tenants)] => format!(
            "**`{word}`** ({what}, snapshot of {})\n\n{}",
            crate::tenants_shown(tenants),
            shown(definition.clone())
        ),
        _ => {
            let parts: Vec<String> = definitions
                .iter()
                .map(|(definition, tenants)| {
                    format!(
                        "In the snapshot of {}:\n\n{}",
                        crate::tenants_shown(tenants),
                        shown(definition.clone())
                    )
                })
                .collect();
            format!(
                "**`{word}`** ({what}, defined differently by the tenants)\n\n{}",
                parts.join("\n\n")
            )
        }
    };
    if !lacking.is_empty() {
        out.push_str(&format!(
            "\n\nNot in the snapshot of {}: Sysdig refuses the rule there.",
            crate::tenants_shown(&lacking)
        ));
    }
    Some(out)
}

/// A completion item's detail and documentation for the tenant macro or
/// list `name` that every snapshotted tenant defines, from `definitions`
/// ([`Context::tenant_macro`], [`Context::tenant_list`]).
fn tenant_item(
    name: &str,
    kind: &str,
    what: &str,
    definitions: &[(String, Vec<&str>)],
) -> CompletionItem {
    let mut item = CompletionItem::new(name.to_owned(), kind);
    match definitions {
        [(definition, tenants)] => {
            item.detail = Some(format!(
                "{what} (snapshot of {})",
                crate::tenants_shown(tenants)
            ));
            item.documentation = Some(definition.clone());
        }
        _ => {
            item.detail = Some(format!("{what} (defined differently by the tenants)"));
            let parts: Vec<String> = definitions
                .iter()
                .map(|(definition, tenants)| {
                    format!("{}: {definition}", crate::tenants_shown(tenants))
                })
                .collect();
            item.documentation = Some(parts.join("\n"));
        }
    }
    item
}

/// One piece of a name's text: a macro's condition or a list's items.
fn pieces(kind: DefinitionKind, condition: &str, items: &[String]) -> Vec<String> {
    match kind {
        DefinitionKind::Macro => vec![condition.to_owned()],
        DefinitionKind::List => items.to_vec(),
    }
}

/// The base's text on a tenant whose snapshot holds `name` but the file has
/// no base for it (sysdig-falco 1.0, Resolution): the base's own text, then
/// the snapshot's appends the tenant's state file does not record. With the
/// entries absent (an older snapshot), the joined text; the second value says
/// whether the file's own appends still follow it: they do, unless the state
/// records an append of the name (it is then in the joined text already).
fn snapshot_pieces(
    ctx: &Context,
    kind: DefinitionKind,
    name: &str,
    tenant: &str,
) -> Option<(Vec<String>, bool)> {
    let (_, names) = ctx.tenants.iter().find(|(t, _)| t == tenant)?;
    let entries = match kind {
        DefinitionKind::Macro => names.macro_entries.get(name),
        DefinitionKind::List => names.list_entries.get(name),
    };
    let recorded = |id: Option<i64>| {
        names.recorded.iter().any(|r| {
            r.kind == kind
                && r.name == name
                && id.is_none_or(|id| r.id == id)
                && (id.is_some() || r.append)
        })
    };
    if let Some(entries) = entries {
        let kept = entries
            .iter()
            .filter(|e| !e.append || !recorded(Some(e.id)))
            .flat_map(|e| pieces(kind, &e.condition, &e.items));
        return Some((kept.collect(), true));
    }
    let joined = match kind {
        DefinitionKind::Macro => names.macros.get(name).map(|c| pieces(kind, c, &[])),
        DefinitionKind::List => names.lists.get(name).cloned(),
    }?;
    Some((joined, !recorded(None)))
}

/// The text the entries of `name` for `tenant` (`None`: all of them) give
/// it, as Sysdig joins a name's entries: the base, then the appends, each in
/// file order (which deploy follows too); a macro's conditions joined with a
/// space, a list's items with `, `. A name the file only appends to has its
/// base from the tenant's snapshot ([`snapshot_pieces`]). Empty when no base
/// is for the tenant (an append alone defines nothing).
fn workspace_text(ctx: &Context, kind: DefinitionKind, name: &str, tenant: Option<&str>) -> String {
    let definitions: Vec<&Definition> = ctx
        .workspace_definitions(kind, name)
        .filter(|d| tenant.is_none_or(|t| d.deploys_to(t)))
        .collect();
    let mut parts: Vec<String> = definitions
        .iter()
        .filter(|d| !d.append)
        .flat_map(|d| pieces(kind, &d.condition, &d.items))
        .collect();
    let mut with_appends = true;
    if parts.is_empty() {
        let Some((snapshot, keep)) = tenant.and_then(|t| snapshot_pieces(ctx, kind, name, t))
        else {
            return String::new();
        };
        parts = snapshot;
        with_appends = keep;
    }
    if with_appends {
        parts.extend(
            definitions
                .iter()
                .filter(|d| d.append)
                .flat_map(|d| pieces(kind, &d.condition, &d.items)),
        );
    }
    match kind {
        DefinitionKind::Macro => parts.join(" "),
        DefinitionKind::List => parts.join(", "),
    }
}

/// The distinct texts of `name` over the tenants the rule reaches, each with
/// the tenants that have it, in the order the tenants are reached. One
/// variant with no tenants when the rule's tenants are not known.
fn workspace_variants<'a>(
    ctx: &'a Context,
    kind: DefinitionKind,
    name: &str,
) -> Vec<(Vec<&'a str>, String)> {
    let Some(reached) = ctx.reached() else {
        let text = workspace_text(ctx, kind, name, None);
        return if text.is_empty() {
            Vec::new()
        } else {
            vec![(Vec::new(), text)]
        };
    };
    let mut out: Vec<(Vec<&str>, String)> = Vec::new();
    for tenant in reached {
        let text = workspace_text(ctx, kind, name, Some(tenant));
        if text.is_empty() {
            continue;
        }
        match out.iter_mut().find(|(_, t)| *t == text) {
            Some((tenants, _)) => tenants.push(tenant),
            None => out.push((vec![tenant], text)),
        }
    }
    out
}

/// A variant's text as a hover shows it.
fn shown_text(kind: DefinitionKind, text: &str) -> String {
    match kind {
        DefinitionKind::Macro => format!("```falco\n{text}\n```"),
        DefinitionKind::List => format!("`{text}`"),
    }
}

/// Hover of the workspace macro or list `word` (sysdig-1.1 1.13): its text
/// (per tenant, when the tenants the rule reaches have different texts), the
/// file, and the tenants the rule reaches that it is not defined for. `None`
/// when the file has no entry of the name.
fn workspace_hover(word: &str, kind: DefinitionKind, ctx: &Context) -> Option<String> {
    let mut files: Vec<String> = Vec::new();
    for d in ctx.workspace_definitions(kind, word) {
        let file = format!("`{}`", d.path);
        if !files.contains(&file) {
            files.push(file);
        }
    }
    if files.is_empty() {
        return None;
    }
    let what = match kind {
        DefinitionKind::Macro => "macro",
        DefinitionKind::List => "list",
    };
    let variants = workspace_variants(ctx, kind, word);
    let body = match variants.as_slice() {
        [] => String::new(),
        [(_, text)] => shown_text(kind, text),
        many => many
            .iter()
            .map(|(tenants, text)| {
                format!(
                    "{}:\n{}",
                    crate::tenants_shown(tenants),
                    shown_text(kind, text)
                )
            })
            .collect::<Vec<_>>()
            .join("\n\n"),
    };
    let mut out = format!("**`{word}`** ({what}, workspace definition)\n\n");
    if !body.is_empty() {
        out.push_str(&body);
        out.push_str("\n\n");
    }
    out.push_str(&format!("Defined in {}.", files.join(", ")));
    let verdict = match kind {
        DefinitionKind::Macro => ctx.workspace_macro(word),
        DefinitionKind::List => ctx.workspace_list(word),
    };
    if let crate::WorkspaceName::NotDeployed(tenants) = verdict {
        out.push_str(&format!(
            "\n\nIt is not defined for {}: Sysdig has no `{word}` there.",
            crate::tenants_shown(&tenants)
        ));
    }
    Some(out)
}

/// The completion items of the workspace's definitions of `kind` that
/// deploy to the rule's tenants, without those the block defines, sorted.
fn workspace_items(ctx: &Context, kind: DefinitionKind) -> Vec<CompletionItem> {
    let names: std::collections::BTreeSet<&str> = ctx
        .definitions()
        .iter()
        .filter(|d| d.kind == kind)
        .map(|d| d.name.as_str())
        .filter(|name| match kind {
            DefinitionKind::Macro => {
                !ctx.macros.contains_key(*name)
                    && ctx.workspace_macro(name) == crate::WorkspaceName::Deployed
            }
            DefinitionKind::List => {
                !ctx.lists.contains_key(*name)
                    && ctx.workspace_list(name) == crate::WorkspaceName::Deployed
            }
        })
        .collect();
    let (kind_name, what) = match kind {
        DefinitionKind::Macro => ("macro", "macro"),
        DefinitionKind::List => ("variable", "list"),
    };
    names
        .into_iter()
        .map(|name| {
            let mut item = CompletionItem::new(name.to_owned(), kind_name);
            item.detail = Some(format!("{what} (workspace definition)"));
            let variants = workspace_variants(ctx, kind, name);
            item.documentation = Some(match variants.as_slice() {
                [(_, text)] => text.clone(),
                many => many
                    .iter()
                    .map(|(tenants, text)| format!("{}: {text}", crate::tenants_shown(tenants)))
                    .collect::<Vec<_>>()
                    .join("\n"),
            });
            item
        })
        .collect()
}

/// The workspace defines `name`: a definition that is no append has it
/// ([`Context::workspace_definitions`]), so the snapshot's and the defaults'
/// entries of the name are not offered. An append alone defines nothing.
fn in_workspace(ctx: &Context, kind: DefinitionKind, name: &str) -> bool {
    ctx.workspace_definitions(kind, name).any(|d| !d.append)
}

/// The names of the tenant macros (`lists` false) or lists that every
/// snapshotted tenant defines, sorted, without those the block defines.
fn tenant_names(ctx: &Context, lists: bool) -> std::collections::BTreeSet<&str> {
    ctx.tenants
        .iter()
        .flat_map(|(_, names)| {
            if lists {
                names.lists.keys().map(String::as_str).collect::<Vec<_>>()
            } else {
                names.macros.keys().map(String::as_str).collect()
            }
        })
        .filter(|name| {
            if lists {
                !ctx.lists.contains_key(*name)
                    && !in_workspace(ctx, DefinitionKind::List, name)
                    && ctx.lacking_list(name).is_empty()
            } else {
                !ctx.macros.contains_key(*name)
                    && !in_workspace(ctx, DefinitionKind::Macro, name)
                    && ctx.lacking_macro(name).is_empty()
            }
        })
        .collect()
}

/// The differing definitions later default rules files give a name, for hover.
fn also_defined(also: &[String]) -> String {
    if also.is_empty() {
        return String::new();
    }
    let lines: Vec<String> = also.iter().map(|a| format!("- `{a}`")).collect();
    format!(
        "\n\nDefined differently later (not loaded by default):\n{}",
        lines.join("\n")
    )
}

fn field_hover(name: &str, ctx: &Context) -> Option<String> {
    let catalog = Catalog::cached();
    // The catalogue key the field resolves against (`k8s_audit+sysdig` in a
    // Sysdig block); the block's own name for the source is shown.
    let key = ctx.field_source();
    let field = match catalog.lookup(name, &key) {
        Lookup::Known(f) | Lookup::OtherSource(f) => f,
        Lookup::Unknown => return None,
    };
    let catalog_ref: &Catalog = catalog;
    let sources = if crate::check::agent_only(field, ctx.sysdig) {
        "a Sysdig agent only (not Falco)".to_string()
    } else if catalog.sysdig.contains_key(key.as_ref()) && catalog.applies(field, &key) {
        // Sysdig's name for the source, which the block writes.
        ctx.source().to_string()
    } else if crate::check::serves_upstream(catalog_ref, &key, field) {
        format!(
            "{} (Sysdig does not serve it for `{}`)",
            crate::check::field_sources(field, false).join(", "),
            ctx.source()
        )
    } else if field.sources.iter().any(|s| s == "*") {
        "every source".to_string()
    } else {
        crate::check::field_sources(field, ctx.sysdig).join(", ")
    };
    Some(format!(
        "**`{}`** `{}`\n\n{}\n\nSource: {sources} ({})",
        field.name, field.field_type, field.description, field.class
    ))
}

fn is_word_char(c: char) -> bool {
    c.is_ascii_alphanumeric() || c == '_' || c == '.'
}

/// A token of the text before the word being completed.
#[derive(Debug, Clone, PartialEq)]
enum Tok {
    Word(String),
    Sym(String),
    Str,
    Open,
    Close,
    Comma,
}

/// What a `(` opened, for the paren stack.
#[derive(Debug, Clone, Copy, PartialEq)]
enum Paren {
    /// A value list after `in`, `intersects`, `pmatch`, or a modifier; the
    /// index of the field token it compares.
    List(Option<usize>),
    /// A transformer or `val()` call.
    Call,
    Group,
}

fn lex_head(head: &str) -> Vec<Tok> {
    let mut out = Vec::new();
    let chars: Vec<char> = head.chars().collect();
    let mut i = 0;
    while i < chars.len() {
        let c = chars[i];
        if c.is_whitespace() {
            i += 1;
        } else if c == '"' || c == '\'' {
            i += 1;
            while i < chars.len() && chars[i] != c {
                if chars[i] == '\\' {
                    i += 1;
                }
                i += 1;
            }
            i += 1;
            out.push(Tok::Str);
        } else if c == '(' {
            out.push(Tok::Open);
            i += 1;
        } else if c == ')' {
            out.push(Tok::Close);
            i += 1;
        } else if c == ',' {
            out.push(Tok::Comma);
            i += 1;
        } else if "=!<>".contains(c) {
            let mut s = c.to_string();
            if i + 1 < chars.len() && chars[i + 1] == '=' {
                s.push('=');
                i += 1;
            }
            out.push(Tok::Sym(s));
            i += 1;
        } else {
            // A word, with a field argument `[...]` kept on it.
            let mut s = String::new();
            while i < chars.len() && !chars[i].is_whitespace() && !"()\"',=!<>".contains(chars[i]) {
                if chars[i] == '[' {
                    while i < chars.len() && chars[i] != ']' {
                        s.push(chars[i]);
                        i += 1;
                    }
                }
                if i < chars.len() {
                    s.push(chars[i]);
                    i += 1;
                }
            }
            out.push(Tok::Word(s));
        }
    }
    out
}

fn is_field_word(w: &str) -> bool {
    w.contains('.') && w.chars().next().is_some_and(|c| c.is_ascii_alphabetic())
}

fn is_operator_word(w: &str) -> bool {
    expr::OPERATORS.contains(&w) && w.chars().all(|c| c.is_ascii_alphabetic())
}

/// The field a comparison at `op` (the operator token's index) is about.
fn field_before(toks: &[Tok], op: usize) -> Option<usize> {
    let mut i = op.checked_sub(1)?;
    if let Tok::Word(w) = &toks[i]
        && expr::MODIFIERS.contains(&w.as_str())
    {
        i = i.checked_sub(1)?;
        i = i.checked_sub(1)?;
    }
    match &toks[i] {
        Tok::Word(w) if is_field_word(w) => Some(i),
        _ => None,
    }
}

/// Where the cursor is, judged from the tokens before the word being typed.
#[derive(Debug, PartialEq)]
enum Spot {
    /// A check: fields, macros, `not`, transformers.
    Check,
    /// After a field (token index), or after a transformer call (`None`).
    Operator(Option<usize>),
    /// After a comparison operator: the field's enumerated values.
    Value(Option<usize>),
    /// Inside a value list: lists, and the field's enumerated values.
    List(Option<usize>),
    /// After a value or a complete check: `and`, `or`.
    Boolean,
    /// After a modifier: the value list's `(` comes next.
    Nothing,
}

fn spot(toks: &[Tok]) -> Spot {
    let mut stack: Vec<Paren> = Vec::new();
    for (i, t) in toks.iter().enumerate() {
        match t {
            Tok::Open => {
                let kind = match i.checked_sub(1).map(|p| &toks[p]) {
                    Some(Tok::Word(w))
                        if expr::LIST_OPERATORS.contains(&w.as_str())
                            || expr::MODIFIERS.contains(&w.as_str()) =>
                    {
                        Paren::List(field_before(toks, i - 1))
                    }
                    Some(Tok::Word(w))
                        if expr::TRANSFORMERS.contains(&w.as_str()) || w == "val" =>
                    {
                        Paren::Call
                    }
                    _ => Paren::Group,
                };
                stack.push(kind);
            }
            Tok::Close => {
                stack.pop();
            }
            _ => {}
        }
    }
    if let Some(Paren::List(field)) = stack.last() {
        return Spot::List(*field);
    }
    let Some(last) = toks.last() else {
        return Spot::Check;
    };
    let n = toks.len() - 1;
    match last {
        Tok::Open | Tok::Comma => Spot::Check,
        Tok::Word(w) if matches!(w.as_str(), "and" | "or" | "not") => Spot::Check,
        Tok::Word(w) if expr::MODIFIERS.contains(&w.as_str()) => Spot::Nothing,
        Tok::Word(w) if w == "exists" => Spot::Boolean,
        Tok::Word(w) if is_operator_word(w) => Spot::Value(field_before(toks, n)),
        Tok::Sym(_) => Spot::Value(field_before(toks, n)),
        Tok::Word(w) if is_field_word(w) => {
            // A field after an operator is a value (`val(...)` aside).
            match n.checked_sub(1).map(|p| &toks[p]) {
                Some(Tok::Sym(_)) => Spot::Boolean,
                Some(Tok::Word(p)) if is_operator_word(p) => Spot::Boolean,
                _ => Spot::Operator(Some(n)),
            }
        }
        Tok::Close => {
            // `)` that closed a transformer call takes an operator; a group or
            // value list closes a check.
            let mut depth = 0usize;
            let mut open = None;
            for j in (0..n).rev() {
                match toks[j] {
                    Tok::Close => depth += 1,
                    Tok::Open if depth == 0 => {
                        open = Some(j);
                        break;
                    }
                    Tok::Open => depth -= 1,
                    _ => {}
                }
            }
            let callee = open.and_then(|o| o.checked_sub(1)).map(|p| &toks[p]);
            match callee {
                Some(Tok::Word(w)) if expr::TRANSFORMERS.contains(&w.as_str()) => {
                    // The call is a value when an operator came before it.
                    let before = open.and_then(|o| o.checked_sub(2)).map(|p| &toks[p]);
                    match before {
                        Some(Tok::Sym(_)) => Spot::Boolean,
                        Some(Tok::Word(p)) if is_operator_word(p) => Spot::Boolean,
                        _ => Spot::Operator(None),
                    }
                }
                _ => Spot::Boolean,
            }
        }
        _ => Spot::Boolean,
    }
}

fn field_item(field: &Field) -> CompletionItem {
    let mut item = CompletionItem::new(field.name.clone(), "property");
    item.detail = Some(field.field_type.clone());
    item.documentation = Some(field.description.clone());
    item
}

/// The comparison operators a field's type accepts, with their modified forms
/// (libsinsp's `flt_is_comparable`). `modifiers` false leaves the modified
/// forms (`= anyof`, `startswith oneof`) out: a Sysdig block refuses every one
/// of them (`falco_modifier_unsupported`).
fn operator_items(field: Option<&Field>, modifiers: bool) -> Vec<CompletionItem> {
    let mut items = Vec::new();
    let doc = |op: &str| {
        KEYWORDS
            .iter()
            .find(|(k, _)| *k == op)
            .map(|(_, d)| (*d).to_string())
    };
    for op in expr::OPERATORS {
        let ok = field.is_none_or(|f| compile::comparable(op, &f.field_type, f.list).is_ok());
        if !ok {
            continue;
        }
        let mut item = CompletionItem::new(*op, "operator");
        item.documentation = doc(op);
        items.push(item);
    }
    if !modifiers {
        return items;
    }
    for op in expr::OPERATORS {
        for m in expr::MODIFIERS {
            let full = format!("{op} {m}");
            if !MODIFIABLE.contains(op) {
                continue;
            }
            if field.is_some_and(|f| compile::comparable(&full, &f.field_type, f.list).is_err()) {
                continue;
            }
            let mut item = CompletionItem::new(full, "operator");
            item.documentation = doc(m);
            items.push(item);
        }
    }
    items
}

/// The values a field takes, where it is enumerated: `evt.type` event names
/// (syscall source) and the fields libsinsp extracts a fixed set for.
fn value_items(field: Option<&Field>, ctx: &Context) -> Vec<CompletionItem> {
    let catalog = Catalog::cached();
    let Some(field) = field else {
        return Vec::new();
    };
    if field.name == "evt.type" && ctx.source() == "syscall" {
        return catalog
            .events()
            .map(|e| CompletionItem::new(e, "constant"))
            .collect();
    }
    field
        .values
        .iter()
        .map(|v| CompletionItem::new(v.clone(), "constant"))
        .collect()
}

fn resolve_field<'c>(toks: &[Tok], at: Option<usize>, ctx: &Context) -> Option<&'c Field> {
    let Tok::Word(w) = &toks[at?] else {
        return None;
    };
    let name = w.split('[').next().unwrap_or(w);
    match Catalog::cached().lookup(name, &ctx.field_source()) {
        Lookup::Known(f) => Some(f),
        _ => None,
    }
}

/// Completion in a condition: what the cursor's position takes, filtered by the
/// word already typed (a dotted prefix, `proc.ex`, included).
pub fn completions(text: &str, offset: usize, ctx: &Context) -> Vec<CompletionItem> {
    // An offset inside a character (a decoded escape) completes nothing.
    let Some(before) = text.get(..offset.min(text.len())) else {
        return Vec::new();
    };
    let prefix_start = before
        .char_indices()
        .rev()
        .take_while(|(_, c)| is_word_char(*c))
        .last()
        .map(|(i, _)| i)
        .unwrap_or(before.len());
    // `prefix_start` comes from `char_indices`.
    let (head, prefix) = (
        cut(before, 0, prefix_start),
        cut(before, prefix_start, before.len()),
    );
    let catalog = Catalog::cached();
    let toks = lex_head(head);
    let mut items = Vec::new();
    match spot(&toks) {
        Spot::Check => {
            let key = ctx.field_source();
            items.extend(catalog.fields_for(&key).map(field_item));
            for (name, condition) in &ctx.macros {
                let mut item = CompletionItem::new(name.clone(), "macro");
                item.detail = Some("macro (this block)".into());
                item.documentation = Some(condition.clone());
                items.push(item);
            }
            items.extend(workspace_items(ctx, DefinitionKind::Macro));
            for name in tenant_names(ctx, false) {
                let definitions: Vec<(String, Vec<&str>)> = ctx
                    .tenant_macro(name)
                    .into_iter()
                    .map(|(condition, tenants)| (condition.to_owned(), tenants))
                    .collect();
                items.push(tenant_item(name, "macro", "macro", &definitions));
            }
            for (name, m) in &catalog.macros {
                // With a snapshot, the bundled defaults are not offered.
                if ctx.macros.contains_key(name)
                    || ctx.snapshotted()
                    || in_workspace(ctx, DefinitionKind::Macro, name)
                {
                    continue;
                }
                let mut item = CompletionItem::new(name.clone(), "macro");
                item.detail = Some("macro (Falco default rules)".into());
                item.documentation = Some(m.condition.clone());
                items.push(item);
            }
            for kw in ["not"].iter().chain(expr::TRANSFORMERS.iter()) {
                items.push(CompletionItem::new(*kw, "keyword"));
            }
        }
        Spot::Operator(at) => {
            let field = resolve_field(&toks, at, ctx);
            items.extend(operator_items(field, !ctx.sysdig));
        }
        Spot::Value(at) => {
            let field = resolve_field(&toks, at, ctx);
            items.extend(value_items(field, ctx));
        }
        Spot::List(at) => {
            for name in ctx.lists.keys() {
                let mut item = CompletionItem::new(name.clone(), "variable");
                item.detail = Some("list (this block)".into());
                items.push(item);
            }
            items.extend(workspace_items(ctx, DefinitionKind::List));
            for name in tenant_names(ctx, true) {
                let definitions: Vec<(String, Vec<&str>)> = ctx
                    .tenant_list(name)
                    .into_iter()
                    .map(|(items, tenants)| (items.join(", "), tenants))
                    .collect();
                items.push(tenant_item(name, "variable", "list", &definitions));
            }
            for (name, l) in &catalog.lists {
                if ctx.lists.contains_key(name)
                    || ctx.snapshotted()
                    || in_workspace(ctx, DefinitionKind::List, name)
                {
                    continue;
                }
                let mut item = CompletionItem::new(name.clone(), "variable");
                item.detail = Some("list (Falco default rules)".into());
                item.documentation = Some(l.items.join(", "));
                items.push(item);
            }
            let field = resolve_field(&toks, at, ctx);
            items.extend(value_items(field, ctx));
        }
        Spot::Boolean => {
            for kw in ["and", "or"] {
                items.push(CompletionItem::new(kw, "keyword"));
            }
        }
        Spot::Nothing => {}
    }
    items.retain(|i| i.label.starts_with(prefix));
    items
}

/// Completion in an output template: fields after `%` (or `%(`), filtered by
/// the word already typed; nothing elsewhere.
pub fn output_completions(text: &str, offset: usize, ctx: &Context) -> Vec<CompletionItem> {
    // An offset inside a character (a decoded escape) completes nothing.
    let Some(before) = text.get(..offset.min(text.len())) else {
        return Vec::new();
    };
    let prefix_start = before
        .char_indices()
        .rev()
        .take_while(|(_, c)| is_word_char(*c))
        .last()
        .map(|(i, _)| i)
        .unwrap_or(before.len());
    // `prefix_start` comes from `char_indices`.
    let (head, prefix) = (
        cut(before, 0, prefix_start),
        cut(before, prefix_start, before.len()),
    );
    if !(head.ends_with('%') || head.ends_with("%(")) {
        return Vec::new();
    }
    let key = ctx.field_source();
    Catalog::cached()
        .fields_for(&key)
        .filter(|f| !f.filter_only && f.name.starts_with(prefix))
        .map(field_item)
        .collect()
}

/// The token that holds the byte at `offset`, as rowan's
/// `token_at_offset(offset).right_biased()` finds it (a child whose range ends
/// at `offset` is skipped, as tree-sitter's `descendant_for_byte_range` does),
/// but in a loop: rowan descends by recursion, two frames per tree level, and
/// a tree may be [`opentide_parse::MAX_TREE_DEPTH`] levels deep.
pub(crate) fn token_at(root: &SyntaxNode, offset: TextSize) -> Option<SyntaxToken> {
    let mut node = root.clone();
    loop {
        let child = node.children_with_tokens().find(|c| {
            let r = c.text_range();
            r.start() <= offset && offset < r.end()
        })?;
        match child {
            NodeOrToken::Token(token) => return Some(token),
            NodeOrToken::Node(inner) => node = inner,
        }
    }
}

/// What hover reads at byte `offset` of `source`: the kind of the smallest
/// piece of the tree that holds the byte there (`field_name`, `identifier`,
/// `bare_string`, or `other`) and its text. A bare string, an operator, an
/// operator modifier and a field argument's value are one piece, as they were
/// one token of the tree-sitter grammar; whitespace, and the end of the text,
/// give the node around them.
#[must_use]
pub fn hover_target(source: &str, offset: usize) -> Option<(&'static str, String)> {
    let parsed = parse_memo(source);
    let root = &parsed.0;
    let Ok(at) = u32::try_from(offset) else {
        return None;
    };
    // Tree-sitter's root starts after the leading whitespace, and is what
    // holds the end of the text and whitespace outside every other node.
    let whole = || {
        let blank = [' ', '\t', '\r', '\n', '\x0c', '\x08'];
        Some(("other", source.trim_start_matches(blank).to_owned()))
    };
    if offset >= source.len() {
        return whole();
    }
    let token = token_at(root, TextSize::from(at))?;
    let parent = token.parent()?;
    if token.kind() == K::Whitespace {
        if parent.parent().is_none() {
            return whole();
        }
        return Some(("other", parent.text().to_string()));
    }
    Some(match parent.kind() {
        K::BareString => ("bare_string", parent.text().to_string()),
        K::OperatorModifier
        | K::ArgumentValue
        | K::ComparisonOperator
        | K::UnaryOperator
        | K::ListOperator => ("other", parent.text().to_string()),
        _ => (
            match token.kind() {
                K::FieldName => "field_name",
                K::Identifier => "identifier",
                _ => "other",
            },
            token.text().to_owned(),
        ),
    })
}
