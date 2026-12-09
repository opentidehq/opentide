//! Hover, completion and signature help for CQL, from the catalogs.

use crate::ast;
use crate::catalog::{Catalog, Event, Field, Function, Parameter};
use crate::check::{call_name, name_text, unquote};
use crate::syntax::{SyntaxKind as K, SyntaxNode};
use crate::text;
use opentide_core::{CompletionItem, ParameterInformation, SignatureHelp, SignatureInformation};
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
        if ast::FunctionCall::can_cast(p.kind()) && ast::FunctionName::can_cast(node.kind()) {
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
            let mut item = CompletionItem::new(f.name.clone(), "function");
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
            let mut item = CompletionItem::new(f.name.clone(), "property");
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
            let mut item = CompletionItem::new(e.name.clone(), "enum");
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
                        .map(|v| CompletionItem::new(v.clone(), "enum"))
                        .collect();
                }
                if p.query || p.ty.contains("function") {
                    return function_items(catalog).collect();
                }
                if p.ty == "boolean" {
                    return ["true", "false"]
                        .into_iter()
                        .map(|v| CompletionItem::new(v, "constant"))
                        .collect();
                }
            }
        }
        if let Some(field) = catalog.field(name) {
            return field
                .values
                .iter()
                .map(|v| CompletionItem::new(v.clone(), "enum"))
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
                let mut item = CompletionItem::new(p.name.clone(), "property");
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
