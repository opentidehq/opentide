//! Hover, completion and signature help for CQL, from the catalogs.

use crate::ast;
use crate::catalog::{Catalog, Event, Field, Function, Parameter};
use crate::check::{call_name, name_text, unquote};
use crate::syntax::{SyntaxKind as K, SyntaxNode};
use crate::text;
use opentide_core::{
    CompletionItem, CompletionKind, ParameterInformation, SignatureHelp, SignatureInformation,
};
use opentide_parse::ast::AstNode;

/// Hover at byte `offset` of `source` (an LSP host converts the editor's
/// UTF-16 position once, with `opentide_core::position_to_offset`).
pub fn hover(source: &str, offset: usize) -> Option<String> {
    let offset = offset.min(source.len());
    let (root, _) = crate::parser::parse(source);
    let catalog = Catalog::cached();
    let node = leaf_at(&root, offset)?;
    let parent = node.parent();
    let is = |child: Option<SyntaxNode>| child.as_ref() == Some(&node);
    if let Some(p) = &parent {
        // A function name's parent is always its call (`cql.ungram`).
        if ast::FunctionName::can_cast(node.kind()) {
            return catalog.function(text(&node, source)).map(function_hover);
        }
        if let Some(argument) = ast::NamedArgument::cast(p.clone())
            && is(argument.name().map(|n| n.syntax().clone()))
        {
            let call = p
                .parent()
                .and_then(|list| list.parent())
                .and_then(ast::FunctionCall::cast)?;
            let function = catalog.function(call_name(&call, source))?;
            let parameter = function.parameter(name_text(&node, source))?;
            return Some(parameter_hover(function, parameter));
        }
        if let Some(filter) = ast::FieldFilter::cast(p.clone())
            && is(filter.value().map(|v| v.syntax().clone()))
        {
            let field = filter
                .field()
                .map_or("", |f| unquote(text(f.syntax(), source)));
            if (field == "#event_simpleName" || field == "event_simpleName")
                && let Some(e) = catalog.event(unquote(text(&node, source)))
            {
                return Some(event_hover(e));
            }
        }
    }
    if ast::Field::can_cast(node.kind()) {
        return catalog.field(unquote(text(&node, source))).map(field_hover);
    }
    None
}

/// The one-token node (a name, a literal) under byte `offset`, the token starting there
/// when two touch: what tree-sitter's smallest node at an offset was for the hover's
/// purposes. A punctuation token, a keyword, trivia or the end of the text is none.
fn leaf_at(root: &SyntaxNode, offset: usize) -> Option<SyntaxNode> {
    let at = rowan::TextSize::try_from(offset).ok()?;
    let token = root.token_at_offset(at).right_biased()?;
    if !token.text_range().contains(at) {
        return None;
    }
    let node = token.parent()?;
    // A wrapper holds its one token and nothing else.
    (node.text_range() == token.text_range() && node.kind() != K::ERROR).then_some(node)
}

fn function_hover(f: &Function) -> String {
    let mut out = format!("```cql\n{}\n```\n\n{}", f.signature(), f.docs);
    let mut facts = Vec::new();
    if f.aggregate {
        facts.push("Aggregate function.".to_string());
    }
    if f.removed {
        let mut s = "Removed from CQL".to_string();
        if let Some(r) = &f.replacement {
            s.push_str(&format!("; use `{r}()`"));
        }
        facts.push(s + ".");
    } else if f.deprecated {
        facts.push(format!(
            "Deprecated. {}",
            f.deprecated_note.as_deref().unwrap_or("")
        ));
    }
    if f.experimental {
        facts.push("Experimental.".to_string());
    }
    if f.logscale == Some(false) {
        facts.push("Next-Gen SIEM only.".to_string());
    }
    if let Some(since) = &f.since {
        facts.push(format!("Since LogScale {since}."));
    }
    if !facts.is_empty() {
        out.push_str("\n\n");
        out.push_str(facts.join(" ").trim());
    }
    out.push_str(&format!("\n\n[CrowdStrike docs]({})", f.citation));
    out
}

fn parameter_detail(p: &Parameter) -> String {
    let mut parts = vec![format!("_{}_", p.ty)];
    if p.required {
        parts.push("required".into());
    }
    if p.unnamed {
        parts.push("name may be omitted".into());
    }
    if let Some(d) = &p.default {
        parts.push(format!("default `{d}`"));
    }
    if !p.values.is_empty() {
        let values = p
            .values
            .iter()
            .map(|v| format!("`{v}`"))
            .collect::<Vec<_>>()
            .join(", ");
        parts.push(if p.values_open {
            format!("{values} or a number")
        } else {
            format!("one of {values}")
        });
    }
    match (p.min, p.max) {
        (Some(min), Some(max)) => parts.push(format!("{min}..{max}")),
        (Some(min), None) => parts.push(format!("at least {min}")),
        (None, Some(max)) => parts.push(format!("at most {max}")),
        (None, None) => {}
    }
    if p.deprecated {
        parts.push("deprecated".into());
    }
    parts.join(", ")
}

fn parameter_hover(f: &Function, p: &Parameter) -> String {
    format!(
        "`{}` of `{}()`: {}\n\n[CrowdStrike docs]({})",
        p.name,
        f.name,
        parameter_detail(p),
        f.citation
    )
}

fn layer_name(layer: &str) -> &str {
    match layer {
        "logscale" => "LogScale built-in",
        "falcon" => "Falcon",
        "cps" => "CrowdStrike Parsing Standard (ECS-based)",
        other => other,
    }
}

fn field_hover(f: &Field) -> String {
    let mut out = format!("`{}`: _{}_, {}", f.name, f.ty, layer_name(&f.layer));
    if let Some(docs) = &f.docs {
        out.push_str(&format!("\n\n{docs}"));
    }
    if !f.values.is_empty() {
        out.push_str(&format!("\n\nValues: {}", f.values.join(", ")));
    }
    out
}

fn event_hover(e: &Event) -> String {
    let mut out = format!("`{}`: Falcon sensor event", e.name);
    if !e.platforms.is_empty() {
        out.push_str(&format!(" ({})", e.platforms.join(", ")));
    }
    if !e.fields.is_empty() {
        let shown: Vec<&str> = e.fields.iter().take(24).map(String::as_str).collect();
        let more = if e.fields.len() > shown.len() {
            ", …"
        } else {
            ""
        };
        out.push_str(&format!("\n\nSeen with: {}{more}", shown.join(", ")));
    }
    out
}

/// A character of a function, parameter, field or tag name being typed.
fn word_char(c: char) -> bool {
    c.is_alphanumeric() || matches!(c, '_' | ':' | '#' | '@' | '.')
}

/// The innermost call left open before the cursor: its name, and the code
/// characters of its argument list so far (`code_chars`).
fn open_call(before: &str) -> Option<(String, Vec<(usize, char)>)> {
    let (code, open) = code_chars(before);
    if open {
        return None;
    }
    let mut stack: Vec<usize> = Vec::new();
    for (k, &(_, c)) in code.iter().enumerate() {
        match c {
            '(' => stack.push(k),
            ')' => {
                stack.pop();
            }
            _ => {}
        }
    }
    let k = *stack.last()?;
    let open = code[k].0;
    // `open` is a `(` (a token's), and the word before it starts on a char.
    let head = crate::cut(before, 0, open);
    let name_start =
        opentide_core::word_start(head, |c| c.is_ascii_alphanumeric() || c == '_' || c == ':');
    let name = crate::cut(head, name_start, head.len());
    (!name.is_empty()).then(|| (name.to_string(), code[k + 1..].to_vec()))
}

/// The characters of `text` outside strings, regexes' patterns and comments,
/// with their byte offsets, and whether the text ends inside a string, a
/// regex or a comment. They are read off the lexer's tokens, so they
/// end where the parser's do (#3181): the lexer says what is a comment, a
/// string or a regex (`https://x` is no comment; a `"` in a regex opens no
/// string).
fn code_chars(text: &str) -> (Vec<(usize, char)>, bool) {
    let mut out = Vec::new();
    for lexeme in crate::lexer::lex(text) {
        let range = std::ops::Range::<usize>::from(lexeme.range);
        let token = crate::cut(text, range.start, range.end);
        match kind_of(&lexeme) {
            // A line comment ends before its line break, so one that ends at the end of the
            // text holds the cursor.
            K::LINE_COMMENT if range.end == text.len() => return (out, true),
            K::LINE_COMMENT | K::BLOCK_COMMENT | K::STRING_TOKEN | K::REGEX_PATTERN_TOKEN => {}
            // No `"` closes after it: the text ends inside a string.
            K::ERROR_TOKEN if token.starts_with('"') => return (out, true),
            _ => out.extend(token.char_indices().map(|(i, c)| (range.start + i, c))),
        }
    }
    (out, ends_open(text))
}

/// The kind of a lexeme of the CQL lexer.
fn kind_of(lexeme: &opentide_parse::Lexeme) -> K {
    <crate::syntax::Lang as rowan::Language>::kind_from_raw(lexeme.kind)
}

/// Whether `text` ends inside a regex or a block comment the lexer would read
/// if it were closed: the lexer itself says, on the text with the closer
/// added (a `/` that ends a regex's pattern, a `*/` that ends a comment
/// started before it). Unclosed, the lexer reads a block comment's `/*` as
/// operators, so `code_chars` alone sees code; an unclosed regex is a
/// pattern token that runs to the end, which `code_chars` skips, so this
/// matters for a regex only inside an enclosing call (a subquery's regex in a
/// call's argument, `join(query={x=/a, `). A block comment is the last token only if it
/// started inside `text`: the closer holds no `/*`.
fn ends_open(text: &str) -> bool {
    let closed = |closer: &str| crate::lexer::lex(&format!("{text}{closer}"));
    let regex = closed("/");
    let regex_open = matches!(
        regex.as_slice(),
        [.., pattern, slash]
            if kind_of(pattern) == K::REGEX_PATTERN_TOKEN
                && kind_of(slash) == K::SLASH
                && usize::from(slash.range.start()) == text.len()
    );
    regex_open
        || crate::lexer::lex(&format!("{text}*/"))
            .last()
            .is_some_and(|last| kind_of(last) == K::BLOCK_COMMENT)
}

/// Split argument text at top-level commas, comments left out.
fn top_level_arguments(args: &[(usize, char)]) -> Vec<String> {
    let mut parts = vec![String::new()];
    let mut depth = 0i32;
    for &(_, c) in args {
        match c {
            '(' | '[' | '{' => depth += 1,
            ')' | ']' | '}' => depth -= 1,
            ',' if depth == 0 => {
                parts.push(String::new());
                continue;
            }
            _ => {}
        }
        if let Some(last) = parts.last_mut() {
            last.push(c);
        }
    }
    parts
}

/// `name` of a `name=value` argument (not `==`), if the argument has one.
fn argument_name(arg: &str) -> Option<&str> {
    let arg = arg.trim_start();
    let end = arg.find(|c: char| !(c.is_alphanumeric() || c == '_'))?;
    let (name, rest) = arg.split_at_checked(end)?;
    let rest = rest.trim_start();
    (!name.is_empty() && rest.starts_with('=') && !rest.starts_with("==")).then_some(name)
}

/// Signature help at byte `offset` of `source`.
#[expect(
    clippy::cast_possible_truncation,
    reason = "the active parameter indexes a catalogued function's parameters, a few dozen at most; LSP positions are u32"
)]
pub fn signature_help(source: &str, offset: usize) -> Option<SignatureHelp> {
    let before = source.get(..offset.min(source.len()))?;
    let (name, args) = open_call(before)?;
    let function = Catalog::cached().function(&name)?;
    if function.removed {
        return None;
    }
    let shown: Vec<&Parameter> = function
        .parameters
        .iter()
        .filter(|p| !p.deprecated)
        .collect();
    let parameters: Vec<ParameterInformation> = shown
        .iter()
        .map(|p| ParameterInformation {
            label: p.name.clone(),
            documentation: Some(parameter_detail(p)),
        })
        .collect();
    let current = top_level_arguments(&args).pop().unwrap_or_default();
    let active = match argument_name(&current) {
        Some(n) => shown.iter().position(|p| p.answers_to(n)),
        None => shown.iter().position(|p| p.unnamed),
    }
    .unwrap_or(0) as u32;
    Some(SignatureHelp {
        signatures: vec![SignatureInformation {
            label: function.signature(),
            documentation: Some(format!(
                "{}\n\n[CrowdStrike docs]({})",
                function.docs, function.citation
            )),
            parameters,
        }],
        active_signature: 0,
        active_parameter: active,
    })
}

fn function_items(catalog: &Catalog) -> impl Iterator<Item = CompletionItem> + '_ {
    catalog
        .functions
        .iter()
        .filter(|f| !f.removed && !f.unavailable && f.in_queries())
        .map(|f| {
            let mut item = CompletionItem::new(f.name.clone(), CompletionKind::Function);
            item.detail = Some(f.signature());
            item.documentation = Some(f.docs.clone());
            item
        })
}

fn field_items(catalog: &Catalog) -> impl Iterator<Item = CompletionItem> + '_ {
    catalog
        .fields
        .iter()
        .filter(|f| f.kind != "namespace")
        .map(|f| {
            let mut item = CompletionItem::new(f.name.clone(), CompletionKind::Property);
            item.detail = Some(format!("{} ({})", f.ty, layer_name(&f.layer)));
            item.documentation.clone_from(&f.docs);
            item
        })
}

fn event_items(catalog: &Catalog) -> Vec<CompletionItem> {
    let mut events: Vec<&Event> = catalog.events.iter().collect();
    events.sort_by(|a, b| b.mentions.cmp(&a.mentions).then(a.name.cmp(&b.name)));
    events
        .into_iter()
        .map(|e| {
            let mut item = CompletionItem::new(e.name.clone(), CompletionKind::Enum);
            item.detail = Some("Falcon event".into());
            item
        })
        .collect()
}

/// The name before an `=` or `!=` (`lhs` ends before it), unquoted.
fn name_before(lhs: &str) -> &str {
    let lhs = lhs.trim_end();
    // `word_start` starts on a char.
    let start = opentide_core::word_start(lhs, |c| word_char(c) || c == '"');
    unquote(crate::cut(lhs, start, lhs.len()))
}

/// Whether a parameter's value is a function call or a subquery, where function names are
/// completed.
fn takes_functions(p: &Parameter) -> bool {
    p.query || p.ty.contains("function")
}

/// Completion at byte `offset` of `source`.
pub fn completions(source: &str, offset: usize) -> Vec<CompletionItem> {
    let Some(before) = source.get(..offset.min(source.len())) else {
        return Vec::new();
    };
    let catalog = Catalog::cached();
    let word_start = opentide_core::word_start(before, word_char);
    let head = crate::cut(before, 0, word_start).trim_end();

    // `#event_simpleName!=`: events, as after `=`.
    if let Some(lhs) = head.strip_suffix("!=") {
        let name = name_before(lhs);
        if name == "#event_simpleName" || name == "event_simpleName" {
            return event_items(catalog);
        }
    }
    // `field=` / `param=`: values.
    if let Some(lhs) = head
        .strip_suffix('=')
        .filter(|h| !h.ends_with(['!', '<', '>', '=', ':']))
    {
        let name = name_before(lhs);
        if name == "#event_simpleName" || name == "event_simpleName" {
            return event_items(catalog);
        }
        if let Some((call, args)) = open_call(before) {
            let current = top_level_arguments(&args).pop().unwrap_or_default();
            if let (Some(f), Some(arg)) = (catalog.function(&call), argument_name(&current))
                && let Some(p) = f.parameter(arg)
            {
                if !p.values.is_empty() {
                    return p
                        .values
                        .iter()
                        .map(|v| CompletionItem::new(v.clone(), CompletionKind::Enum))
                        .collect();
                }
                if takes_functions(p) {
                    return function_items(catalog).collect();
                }
                if p.ty == "boolean" {
                    return ["true", "false"]
                        .into_iter()
                        .map(|v| CompletionItem::new(v, CompletionKind::Constant))
                        .collect();
                }
            }
        }
        if let Some(field) = catalog.field(name) {
            return field
                .values
                .iter()
                .map(|v| CompletionItem::new(v.clone(), CompletionKind::Enum))
                .collect();
        }
        return Vec::new();
    }

    // Right after `(` or `,` of a known call: the parameters not given yet.
    if (head.ends_with('(') || head.ends_with(','))
        && let Some((call, args)) = open_call(before)
        && let Some(f) = catalog.function(&call)
    {
        let arguments = top_level_arguments(&args);
        let mut given: Vec<&str> = arguments.iter().filter_map(|a| argument_name(a)).collect();
        // A finished argument without a name binds the omittable parameter.
        let finished = &arguments[..arguments.len().saturating_sub(1)];
        if finished
            .iter()
            .any(|a| argument_name(a).is_none() && !a.trim().is_empty())
            && let Some(p) = f.unnamed_parameter()
        {
            given.push(p.name.as_str());
        }
        let mut items: Vec<CompletionItem> = f
            .parameters
            .iter()
            .filter(|p| !p.deprecated && !given.iter().any(|g| p.answers_to(g)))
            .map(|p| {
                let mut item = CompletionItem::new(p.name.clone(), CompletionKind::Property);
                item.detail = Some(parameter_detail(p));
                item
            })
            .collect();
        items.extend(field_items(catalog));
        return items;
    }

    // A step or a filter: functions, tags and fields.
    let mut items: Vec<CompletionItem> = function_items(catalog).collect();
    items.extend(field_items(catalog));
    items
}

#[cfg(test)]
mod tests {
    use super::*;

    fn chars_of(text: &str) -> (String, bool) {
        let (code, open) = code_chars(text);
        (code.into_iter().map(|(_, c)| c).collect(), open)
    }

    /// An error token that is no string's start (a stray `'`, a backtick) is code; one that
    /// starts with a `"` is a string no `"` closes, and the cursor is inside it.
    #[test]
    fn a_stray_character_is_code_and_an_unclosed_string_holds_the_cursor() {
        assert_eq!(chars_of("a 'b"), ("a 'b".to_owned(), false));
        assert_eq!(chars_of("a `b c"), ("a `b c".to_owned(), false));
        assert_eq!(chars_of("a \u{1} b"), ("a \u{1} b".to_owned(), false));
        assert_eq!(chars_of("a \"b"), ("a ".to_owned(), true));
        assert_eq!(chars_of("a 'x' \"b"), ("a 'x' ".to_owned(), true));
    }

    #[test]
    fn the_text_ends_open_only_inside_a_regex_or_a_block_comment() {
        // Inside a block comment, and (with a pattern the closing `/` would end) a regex.
        assert!(ends_open("a /* b"));
        assert!(ends_open("a /*"));
        assert!(ends_open("a / b"));
        // Closed or never opened. A last token that starts inside the text but is no block comment
        // (a line comment, a string's stray quote) is not one.
        assert!(!ends_open("a /* b */"));
        assert!(!ends_open("a b"));
        assert!(!ends_open("(a // b"));
        assert!(!ends_open("a \"b"));
        assert!(!ends_open(""));
    }

    fn parameter(name: &str) -> Parameter {
        Parameter {
            name: name.to_owned(),
            ty: "string".to_owned(),
            required: false,
            unnamed: false,
            multi: false,
            query: false,
            default: None,
            values: Vec::new(),
            values_open: false,
            deprecated_values: Vec::new(),
            min: None,
            max: None,
            aliases: Vec::new(),
            deprecated: false,
            deprecated_since: None,
        }
    }

    fn function(name: &str) -> Function {
        Function {
            name: name.to_owned(),
            aliases: Vec::new(),
            category: Vec::new(),
            kind: Vec::new(),
            aggregate: false,
            signature: None,
            docs: "Docs.".to_owned(),
            citation: "https://x".to_owned(),
            contexts: Vec::new(),
            incompatible: Vec::new(),
            since: None,
            deprecated: false,
            deprecated_note: None,
            removed: false,
            removed_in: None,
            replacement: None,
            experimental: false,
            feature_flag: None,
            ngsiem: false,
            logscale: None,
            unavailable: false,
            parameters: Vec::new(),
        }
    }

    fn field(name: &str) -> Field {
        Field {
            name: name.to_owned(),
            layer: "falcon".to_owned(),
            kind: "field".to_owned(),
            ty: "string".to_owned(),
            scope: None,
            docs: None,
            ecs: false,
            values: Vec::new(),
            sources: Vec::new(),
        }
    }

    fn event(name: &str) -> Event {
        Event {
            name: name.to_owned(),
            category: None,
            platforms: Vec::new(),
            fields: Vec::new(),
            sources: Vec::new(),
            mentions: 0,
        }
    }

    fn names(items: impl IntoIterator<Item = CompletionItem>) -> Vec<String> {
        items.into_iter().map(|item| item.label).collect()
    }

    fn strings(items: &[&str]) -> Vec<String> {
        items.iter().map(|s| (*s).to_owned()).collect()
    }

    const DOCS: &str = "\n\n[CrowdStrike docs](https://x)";

    #[test]
    fn a_function_hover_shows_the_signature_the_docs_and_each_fact_once() {
        let head = "```cql\nf()\n```\n\nDocs.";
        assert_eq!(function_hover(&function("f")), format!("{head}{DOCS}"));
        let mut f = function("f");
        f.aggregate = true;
        assert_eq!(
            function_hover(&f),
            format!("{head}\n\nAggregate function.{DOCS}")
        );
        let mut f = function("f");
        f.removed = true;
        f.deprecated = true;
        f.deprecated_note = Some("old".to_owned());
        assert_eq!(
            function_hover(&f),
            format!("{head}\n\nRemoved from CQL.{DOCS}")
        );
        f.replacement = Some("g".to_owned());
        assert_eq!(
            function_hover(&f),
            format!("{head}\n\nRemoved from CQL; use `g()`.{DOCS}")
        );
        f.removed = false;
        assert_eq!(
            function_hover(&f),
            format!("{head}\n\nDeprecated. old{DOCS}")
        );
        f.deprecated_note = None;
        assert_eq!(function_hover(&f), format!("{head}\n\nDeprecated.{DOCS}"));
        let mut f = function("f");
        f.experimental = true;
        f.since = Some("1.2".to_owned());
        f.logscale = Some(false);
        assert_eq!(
            function_hover(&f),
            format!("{head}\n\nExperimental. Next-Gen SIEM only. Since LogScale 1.2.{DOCS}")
        );
        for logscale in [Some(true), None] {
            f.logscale = logscale;
            assert!(!function_hover(&f).contains("Next-Gen"), "{logscale:?}");
        }
    }

    #[test]
    fn a_parameter_detail_lists_what_the_catalog_says_in_order() {
        assert_eq!(parameter_detail(&parameter("p")), "_string_");
        let mut p = parameter("p");
        p.ty = "integer".to_owned();
        p.required = true;
        p.unnamed = true;
        p.default = Some("5".to_owned());
        p.values = strings(&["a", "b"]);
        p.min = Some(1);
        p.max = Some(9);
        p.deprecated = true;
        assert_eq!(
            parameter_detail(&p),
            "_integer_, required, name may be omitted, default `5`, one of `a`, `b`, 1..9, deprecated"
        );
        p.values_open = true;
        p.max = None;
        p.deprecated = false;
        assert_eq!(
            parameter_detail(&p),
            "_integer_, required, name may be omitted, default `5`, `a`, `b` or a number, at least 1"
        );
        p.min = None;
        p.max = Some(9);
        assert!(parameter_detail(&p).ends_with(", at most 9"));
        assert_eq!(
            parameter_hover(&function("f"), &parameter("p")),
            format!("`p` of `f()`: _string_{DOCS}")
        );
    }

    #[test]
    fn a_layer_is_named_for_the_reader() {
        assert_eq!(layer_name("logscale"), "LogScale built-in");
        assert_eq!(layer_name("falcon"), "Falcon");
        assert_eq!(
            layer_name("cps"),
            "CrowdStrike Parsing Standard (ECS-based)"
        );
        assert_eq!(layer_name("other"), "other");
    }

    #[test]
    fn a_field_hover_has_its_docs_and_values_only_when_it_has_them() {
        let mut f = field("f");
        assert_eq!(field_hover(&f), "`f`: _string_, Falcon");
        f.docs = Some("D".to_owned());
        f.values = strings(&["a", "b"]);
        assert_eq!(
            field_hover(&f),
            "`f`: _string_, Falcon\n\nD\n\nValues: a, b"
        );
    }

    #[test]
    fn an_event_hover_names_its_platforms_and_at_most_24_fields() {
        let mut e = event("E");
        assert_eq!(event_hover(&e), "`E`: Falcon sensor event");
        e.platforms = strings(&["Win", "Mac"]);
        assert_eq!(event_hover(&e), "`E`: Falcon sensor event (Win, Mac)");
        for (count, more) in [(1, false), (24, false), (25, true), (30, true)] {
            e.fields = (0..count).map(|i| format!("f{i}")).collect();
            let shown: Vec<String> = (0..count.min(24)).map(|i| format!("f{i}")).collect();
            let tail = if more { ", …" } else { "" };
            assert_eq!(
                event_hover(&e),
                format!(
                    "`E`: Falcon sensor event (Win, Mac)\n\nSeen with: {}{tail}",
                    shown.join(", ")
                ),
                "{count}"
            );
        }
    }

    #[test]
    fn a_name_is_hovered_for_what_it_is_and_a_value_is_not_a_name() {
        let q = "#event_simpleName=ProcessRollup2 | groupBy(field=ImageFileName, function=count())";
        let at = |needle: &str, plus: usize| hover(q, q.find(needle).unwrap() + plus);
        let parameter = at("field=Image", 0).unwrap();
        assert!(
            parameter.starts_with("`field` of `groupBy()`:"),
            "{parameter}"
        );
        // The value of a named argument is no parameter name.
        assert_eq!(at("ImageFileName", 0), None);
        assert!(at("groupBy", 2).unwrap().starts_with("```cql\ngroupBy("));
        // A punctuation token holds no hover.
        assert_eq!(at("(field", 0), None);
        // The event of `#event_simpleName=` and of `event_simpleName=`; any other tag's value is not.
        assert!(
            at("ProcessRollup2", 3)
                .unwrap()
                .starts_with("`ProcessRollup2`: Falcon sensor event")
        );
        let bare = "event_simpleName=ProcessRollup2";
        assert!(
            hover(bare, 20)
                .unwrap()
                .starts_with("`ProcessRollup2`: Falcon")
        );
        assert_eq!(hover("ComputerName=ProcessRollup2", 20), None);
    }

    #[test]
    fn the_leaf_at_an_offset_is_a_one_token_node_and_never_an_error() {
        let text = "#event_simpleName=x | f(a) 'q";
        let (root, _) = crate::parser::parse(text);
        let at = |needle: &str| leaf_at(&root, text.find(needle).unwrap());
        assert_eq!(at("#event").map(|n| n.kind()), Some(K::TAG));
        // `(`'s parent holds more than the token.
        assert_eq!(at("(a)"), None);
        // An error node that holds just its token.
        assert_eq!(at("'q"), None);
    }

    #[test]
    fn a_function_name_may_hold_colons_and_underscores() {
        assert_eq!(call("ioc:lookup(").as_deref(), Some("ioc:lookup"));
        assert_eq!(call("x | my_fn(").as_deref(), Some("my_fn"));
        assert_eq!(call("a:b_c9(").as_deref(), Some("a:b_c9"));
        assert_eq!(call("x | a-b(").as_deref(), Some("b"));
    }

    #[test]
    fn arguments_split_at_the_commas_outside_every_kind_of_bracket() {
        let chars = |s: &str| -> Vec<(usize, char)> { s.char_indices().collect() };
        for (text, parts) in [
            ("a,b", vec!["a", "b"]),
            ("a,(b,c),d", vec!["a", "(b,c)", "d"]),
            ("(b),c", vec!["(b)", "c"]),
            ("[b,c],d", vec!["[b,c]", "d"]),
            ("{b,c},d", vec!["{b,c}", "d"]),
            ("f(g(1,2)),3", vec!["f(g(1,2))", "3"]),
            ("", vec![""]),
        ] {
            assert_eq!(top_level_arguments(&chars(text)), parts, "{text}");
        }
    }

    #[test]
    fn an_argument_has_a_name_when_one_equals_sign_follows_it() {
        assert_eq!(argument_name("x=1"), Some("x"));
        assert_eq!(argument_name("  as_1 = 2"), Some("as_1"));
        assert_eq!(argument_name("x==1"), None);
        assert_eq!(argument_name("x"), None);
        assert_eq!(argument_name("x:1"), None);
        assert_eq!(argument_name("=1"), None);
        assert_eq!(argument_name(""), None);
    }

    /// A function is for queries when its contexts list `query` or list
    /// nothing; one for parsers or stored events alone is not.
    #[test]
    fn a_function_is_for_queries_when_its_contexts_say_so_or_say_nothing() {
        let mut f = function("f");
        assert!(f.in_queries());
        for (contexts, in_queries) in [
            (&["query"][..], true),
            (&["parser", "query"][..], true),
            (&["parser"][..], false),
            (&["stored-event", "live-query"][..], false),
        ] {
            f.contexts = contexts.iter().map(|c| (*c).to_owned()).collect();
            assert_eq!(f.in_queries(), in_queries, "{contexts:?}");
        }
    }

    #[test]
    fn the_function_items_leave_out_what_a_query_cannot_use() {
        let catalog = Catalog::cached();
        let items = function_items(catalog).collect::<Vec<_>>();
        let listed = names(items.iter().cloned());
        let (removed, unavailable, parser_only) = (
            catalog.functions.iter().find(|f| f.removed),
            catalog
                .functions
                .iter()
                .find(|f| f.unavailable && !f.removed),
            catalog.functions.iter().find(|f| !f.in_queries()),
        );
        for (what, f) in [("removed", removed), ("unavailable", unavailable)] {
            if let Some(f) = f {
                assert!(!listed.contains(&f.name), "{what} {}", f.name);
            }
        }
        // A parser-only function stays out.
        if let Some(f) = parser_only {
            assert!(!listed.contains(&f.name), "parser-only {}", f.name);
        }
        let group = catalog.function("groupBy").unwrap();
        let item = items.iter().find(|i| i.label == "groupBy").unwrap();
        assert_eq!(item.detail.as_deref(), Some(group.signature().as_str()));
        assert_eq!(item.documentation.as_deref(), Some(group.docs.as_str()));
        assert_eq!(
            listed.len(),
            catalog
                .functions
                .iter()
                .filter(|f| !f.removed && !f.unavailable && f.in_queries())
                .count()
        );
    }

    #[test]
    fn the_field_items_are_the_fields_with_their_type_and_layer_and_no_namespace() {
        let catalog = Catalog::cached();
        let items = field_items(catalog).collect::<Vec<_>>();
        let listed = names(items.iter().cloned());
        assert!(!items.is_empty());
        let namespaces = catalog.fields.iter().filter(|f| f.kind == "namespace");
        for f in namespaces {
            assert!(!listed.contains(&f.name), "{}", f.name);
        }
        assert_eq!(
            listed.len(),
            catalog
                .fields
                .iter()
                .filter(|f| f.kind != "namespace")
                .count()
        );
        let tag = catalog.field("#event_simpleName").unwrap();
        let item = items.iter().find(|i| i.label == tag.name).unwrap();
        assert_eq!(
            item.detail.as_deref(),
            Some(format!("{} ({})", tag.ty, layer_name(&tag.layer)).as_str())
        );
    }

    #[test]
    fn a_name_before_an_operator_is_the_last_word_unquoted() {
        assert_eq!(name_before("| #event_simpleName "), "#event_simpleName");
        assert_eq!(
            name_before("x | \"#event_simpleName\""),
            "#event_simpleName"
        );
        assert_eq!(name_before("a.b"), "a.b");
        assert_eq!(name_before("f(x, y"), "y");
    }

    #[test]
    fn the_events_are_completed_after_either_event_tag_with_either_operator() {
        let events = names(event_items(Catalog::cached()));
        assert!(events.len() > 10);
        for source in [
            "#event_simpleName=",
            "event_simpleName=",
            "#event_simpleName!=",
            "event_simpleName!=",
            "x | \"#event_simpleName\"=Pro",
            "#event_simpleName =",
        ] {
            assert_eq!(names(completions(source, source.len())), events, "{source}");
        }
        // Any other name is not the event tag.
        let default =
            names(function_items(Catalog::cached()).chain(field_items(Catalog::cached())));
        for source in ["#repo!=", "ComputerName!=", "#repo>=", "x==", ""] {
            let got = names(completions(source, source.len()));
            assert_ne!(got, events, "{source}");
        }
        assert_eq!(names(completions("", 0)), default);
    }

    #[test]
    fn the_values_of_a_parameter_or_a_field_are_completed_after_its_equals_sign() {
        let catalog = Catalog::cached();
        let at = |source: &str| names(completions(source, source.len()));
        // An enumerated parameter, a function-valued one, a boolean one.
        let (f, p) = catalog
            .functions
            .iter()
            .filter(|f| !f.removed)
            .find_map(|f| {
                f.parameters
                    .iter()
                    .find(|p| !p.values.is_empty())
                    .map(|p| (f, p))
            })
            .unwrap();
        assert_eq!(at(&format!("{}({}=", f.name, p.name)), p.values);
        let (f, p) = catalog
            .functions
            .iter()
            .filter(|f| !f.removed)
            .find_map(|f| {
                f.parameters
                    .iter()
                    .find(|p| p.values.is_empty() && (p.query || p.ty.contains("function")))
                    .map(|p| (f, p))
            })
            .unwrap();
        assert_eq!(
            at(&format!("{}({}=", f.name, p.name)),
            names(function_items(catalog))
        );
        let (f, p) = catalog
            .functions
            .iter()
            .filter(|f| !f.removed)
            .find_map(|f| {
                f.parameters
                    .iter()
                    .find(|p| p.ty == "boolean" && p.values.is_empty() && !p.query)
                    .map(|p| (f, p))
            })
            .unwrap();
        assert_eq!(at(&format!("{}({}=", f.name, p.name)), ["true", "false"]);
        // A field with values, one without, and a name the catalog does not know.
        let valued = catalog
            .fields
            .iter()
            .find(|f| !f.values.is_empty())
            .unwrap();
        assert_eq!(at(&format!("{}=", valued.name)), valued.values);
        assert_eq!(at("zzz_unknown="), Vec::<String>::new());
        // An operator that is not `=` offers no values.
        assert_ne!(at("#repo=="), Vec::<String>::new());
    }

    #[test]
    fn a_parameter_takes_functions_for_a_subquery_or_a_function_type() {
        let mut p = parameter("p");
        assert!(!takes_functions(&p));
        p.ty = "integer".to_owned();
        assert!(!takes_functions(&p));
        p.query = true;
        assert!(takes_functions(&p));
        p.query = false;
        for ty in ["function", "array<function>"] {
            p.ty = ty.to_owned();
            assert!(takes_functions(&p), "{ty}");
        }
    }

    #[test]
    fn the_parameters_not_given_yet_are_offered_after_a_paren_or_a_comma() {
        let catalog = Catalog::cached();
        let group = catalog.function("groupBy").unwrap();
        let named = |source: &str| -> Vec<String> {
            let items = completions(source, source.len());
            let properties: Vec<&CompletionItem> = items
                .iter()
                .filter(|i| {
                    i.kind == CompletionKind::Property && group.parameter(&i.label).is_some()
                })
                .collect();
            properties.into_iter().map(|i| i.label.clone()).collect()
        };
        let all = vec!["field", "function", "limit"];
        assert_eq!(named("groupBy("), all);
        assert_eq!(named("groupBy(field=x, "), ["function", "limit"]);
        assert_eq!(named("groupBy(function=count(), "), ["field", "limit"]);
        // A finished argument with no name binds the omittable parameter, `field`.
        assert_eq!(named("groupBy(x, "), ["function", "limit"]);
        // A blank one binds nothing.
        assert_eq!(named("groupBy(, "), all);
        // Neither right after `(` nor after `,`: the steps and fields.
        assert_eq!(named("groupBy(x "), Vec::<String>::new());
        let items = completions("groupBy(", 8);
        let field = items.iter().find(|i| i.label == "field").unwrap();
        assert_eq!(
            field.detail.as_deref(),
            Some(parameter_detail(group.parameter("field").unwrap()).as_str())
        );
        // The fields follow the parameters.
        assert!(items.iter().any(|i| i.label == "#event_simpleName"));
    }

    fn call(before: &str) -> Option<String> {
        open_call(before).map(|(name, _)| name)
    }

    /// The open call is found on the lexer's tokens (#3181): a `"` in a regex
    /// opens no string, and a string, a regex or a block comment left open at
    /// the cursor holds it.
    #[test]
    fn the_open_call_is_read_as_the_lexer_reads_the_text() {
        let in_ = Some("in".to_owned());
        assert_eq!(call("x=/a\"/ | in(field=x, values=["), in_);
        assert_eq!(call("x=/a/ | in(field=x, values=["), in_);
        assert_eq!(call("in(field=\"a\\\"(\", values=["), in_);
        // Open at the cursor: no help.
        assert_eq!(call("in(field=x, values=[\"a, b"), None);
        assert_eq!(call("in(field=x, values=[\"a\n(b"), None);
        assert_eq!(call("x=/a, in(field=x, "), None);
        assert_eq!(call("in(field=x, /* values=(b"), None);
        // Inside a call, a subquery's regex and a block comment still open at the cursor: the
        // tokens alone show the call open there, only `ends_open` sees the cursor is not code.
        assert_eq!(call("join(query={x=/a, "), None);
        assert_eq!(call("in(field=x, /* values, "), None);
        // A line comment that runs to the cursor holds it; after its line break the call is
        // open again.
        assert_eq!(call("in(field=x, // c"), None);
        assert_eq!(call("in(field=x, //"), None);
        assert_eq!(call("in(field=x, // c\n"), in_);
        assert_eq!(call("in(field=x, // c\r\n"), in_);
        // Closed, a comment hides its commas and parentheses.
        let (name, args) = open_call("in(field=x, /* ,( */ values=[").unwrap();
        assert_eq!(name, "in");
        assert_eq!(top_level_arguments(&args).len(), 2);
    }

    /// One pass over the lexer's tokens: a long run of regexes, strings and
    /// calls is read in time linear in its length (a scan from each opener
    /// would not end in minutes at this size).
    #[test]
    fn the_open_call_is_found_in_linear_time() {
        let n = 50_000;
        let before = format!(
            "{}in(field=x, values=[{}",
            "x=/a\"/ | ".repeat(n),
            "\"a\\\"(\", f(1), ".repeat(n)
        );
        let (name, args) = open_call(&before).unwrap();
        assert_eq!(name, "in");
        assert_eq!(top_level_arguments(&args).len(), 2);
    }
}
