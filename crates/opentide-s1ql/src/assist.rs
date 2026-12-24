//! Hover, completion and signature help for S1QL: the fields, the functions, the operators and
//! the `event.type` and `event.category` values of the catalogues, and the keywords; in a hunt
//! (profile `search`) the commands of a pipeline and the words of its stages too, and the
//! functions a rule body cannot call.
//!
//! An uncatalogued field that is an OCSF attribute path (SentinelOne AI SIEM keeps a normalised
//! event's OCSF attributes at the event root) gets the OCSF type on hover, and `<object>.` offers
//! the object's attributes, from `opentide-ocsf`, and a number compared with an OCSF enum attribute
//! (`severity_id = 4`) gets its caption on hover; a path under one of SentinelOne's own roots
//! keeps the catalogue's.
//!
//! Every function reads the lexer's tokens, not the tree: the text being typed is rarely a
//! query that parses, and a scan of the tokens does not recurse.
//!
//! Verus: out of scope (rule 2): hover, completion and signature help are read by a person

use crate::Context;
use crate::catalog::{Catalog, Function, FunctionKind};
use crate::check;
use crate::lexer::lex;
use crate::syntax::SyntaxKind as K;
use opentide_core::{
    CompletionItem, CompletionKind, ParameterInformation, SignatureHelp, SignatureInformation,
};

/// What the keywords that are no catalogue operator do.
pub const KEYWORDS: [(&str, &str); 6] = [
    (
        "and",
        "Both sides match. Juxtaposition is `and` too (`a = 1 b = 2`); `&&` is the same.",
    ),
    ("or", "Either side matches; `||` is the same."),
    (
        "not",
        "Negation, which binds to the field next to it, not to a comparison: write \
         `!(a contains 'x')`.",
    ),
    ("true", "The boolean true."),
    ("false", "The boolean false."),
    (
        "null",
        "No value: `field = null` is refused in a rule body, `field != null` is the same as \
         `field = *`.",
    ),
];

/// What `null` does in a hunt.
const NULL_IN_HUNT: &str = "No value: a value is compared with it in `let` and in an aggregate; in \
                            a filter before the first `limit`, `group` or `lookup`, write \
                            `!(field = *)`.";

/// The words of a pipeline's stages, each with the commands that read it and what it does.
const STAGE_WORDS: [(&str, &[&str], &str); 6] = [
    (
        "by",
        &["group", "top", "lookup"],
        "The keys: one row for each combination in `group` and `top`; in `lookup`, the table's \
         column and the value it is matched to.",
    ),
    (
        "from",
        &["parse", "lookup", "datasource"],
        "Where the values come from: a field in `parse`, a saved table in `lookup`.",
    ),
    (
        "on",
        &["join", "transpose"],
        "The keys: the columns the queries of a `join` share, or the rows `transpose` keeps.",
    ),
    (
        "where",
        &["group", "top"],
        "Ends an aggregate's argument: only the rows it holds for count (`sum(x where y = 1)`).",
    ),
    (
        "limit",
        &["transpose"],
        "The most columns `transpose` makes.",
    ),
    (
        "with_totals",
        &["transpose"],
        "Adds the totals of the rows.",
    ),
];

/// A token of the lexer: its kind, its text and where it starts.
type Tok<'a> = (K, &'a str, usize);

/// The tokens of `text` as the lexer reads them.
fn tokens(text: &str) -> Vec<Tok<'_>> {
    lex(text)
        .iter()
        .map(|l| {
            let kind = <crate::syntax::Lang as rowan::Language>::kind_from_raw(l.kind);
            let range = std::ops::Range::<usize>::from(l.range);
            let start = range.start;
            (kind, text.get(range).unwrap_or_default(), start)
        })
        .collect()
}

/// The token that holds byte `offset`, preferring the one that starts there.
fn token_at(tokens: &[Tok<'_>], offset: usize) -> Option<usize> {
    let k = tokens.partition_point(|&(_, text, start)| start + text.len() <= offset);
    tokens.get(k).map(|_| k)
}

/// The nearest token that is not trivia, before `k`.
fn previous_significant(tokens: &[Tok<'_>], k: usize) -> Option<usize> {
    (0..k).rev().find(|&i| !tokens[i].0.is_trivia())
}

/// Where a token stands in a hunt.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum At<'a> {
    /// A command: the first word after a `|`, or the words before `join`.
    Command,
    /// The body of the stage of this command, as it is written.
    Stage(&'a str),
    /// The initial filter of the query, a subquery or a branch.
    Initial,
}

/// Where the token `k` of a hunt stands: one pass over the tokens before it, with where each open
/// group stands on a stack, so a deep nest costs no more than a flat text.
fn stands<'a>(tokens: &[Tok<'a>], k: usize) -> At<'a> {
    let mut outer: Vec<At<'a>> = Vec::new();
    let mut at = At::Initial;
    // The token before, trivia aside.
    let mut before: Option<(K, &str)> = None;
    for &(kind, text, _) in &tokens[..k] {
        if kind.is_trivia() {
            continue;
        }
        match kind {
            K::PIPE => at = At::Command,
            K::IDENT if at == At::Command && !is_one_of(text, &JOIN_KINDS) => at = At::Stage(text),
            K::L_PAREN => {
                outer.push(at);
                if opens_query(before, at) {
                    at = At::Initial;
                }
            }
            K::R_PAREN => at = outer.pop().unwrap_or(at),
            _ => {}
        }
        before = Some((kind, text));
    }
    at
}

/// The words before `join`.
const JOIN_KINDS: [&str; 4] = ["sql", "inner", "left", "outer"];

/// The commands whose parentheses hold queries.
const BRANCHED: [&str; 2] = ["join", "union"];

fn is_one_of(word: &str, words: &[&str]) -> bool {
    words.iter().any(|w| w.eq_ignore_ascii_case(word))
}

/// Whether a `(` after the token `before`, where `at` says, opens a query: after `in`, or a branch
/// of `join` or `union` (after the command, a comma or `name =`).
fn opens_query(before: Option<(K, &str)>, at: At<'_>) -> bool {
    match before {
        Some((K::IN_KW, _)) => true,
        Some((K::IDENT | K::EQ | K::COMMA, _)) => {
            matches!(at, At::Stage(command) if is_one_of(command, &BRANCHED))
        }
        _ => false,
    }
}

/// The hover of a word of a hunt that is a command, or a word its stage reads.
fn stage_hover(tokens: &[Tok<'_>], k: usize) -> Option<String> {
    let word = tokens[k].1;
    match stands(tokens, k) {
        At::Command => {
            let command = Catalog::cached().command(word)?;
            Some(format!("**{}**: {}", command.name, command.summary))
        }
        At::Stage(command) => STAGE_WORDS
            .iter()
            .find(|(name, commands, _)| {
                name.eq_ignore_ascii_case(word) && is_one_of(command, commands)
            })
            .map(|(name, _, text)| format!("**{name}**: {text}")),
        At::Initial => None,
    }
}

/// The functions called `name` that a hunt (`search`) or a rule body can call, one for each kind the name has.
fn functions<'c>(catalog: &'c Catalog, name: &str, search: bool) -> Vec<&'c Function> {
    if search {
        catalog.functions_named(name).collect()
    } else {
        catalog.function(name).into_iter().collect()
    }
}

/// The hover of the token at byte `offset` of `source`, a rule body: a field, a function, an
/// operator or a shortcut of the catalogues, or a keyword.
#[must_use]
pub fn hover(source: &str, offset: usize) -> Option<String> {
    hover_with(source, offset, &Context::RULE)
}

/// [`hover`] of a body of `ctx`: in a hunt, of a command and of a stage's words too.
#[must_use]
pub fn hover_with(source: &str, offset: usize, ctx: &Context) -> Option<String> {
    let tokens = tokens(source);
    let k = token_at(&tokens, offset.min(source.len()))?;
    let (kind, text, _) = tokens[k];
    let catalog = Catalog::cached();
    match kind {
        K::IDENT => {
            // A command can touch a group (`filter(a = 1)`), and be a function's name too.
            let stage = if ctx.search {
                stage_hover(&tokens, k)
            } else {
                None
            };
            if stage.is_some() && stands(&tokens, k) == At::Command {
                return stage;
            }
            let call = tokens.get(k + 1).is_some_and(|&(kind, _, start)| {
                kind == K::L_PAREN && start == tokens[k].2 + text.len()
            });
            if call {
                let name = text.rsplit('.').next().unwrap_or(text);
                let all = functions(catalog, name, ctx.search);
                if !all.is_empty() {
                    let lines: Vec<String> = all
                        .iter()
                        .map(|function| {
                            format!(
                                "**{}**({}): {}",
                                function.name,
                                arguments(function.min_args, function.max_args),
                                function.summary
                            )
                        })
                        .collect();
                    return Some(lines.join("\n\n"));
                }
            }
            if stage.is_some() {
                return stage;
            }
            if call {
                return None;
            }
            let Some(field) = catalog.field(text) else {
                return ocsf_hover(text);
            };
            Some(format!(
                "**{}** ({})\n\n{}",
                field.name, field.ty, field.summary
            ))
        }
        K::SHORTCUT => {
            let shortcut = catalog.shortcut(text.trim_start_matches('#'))?;
            Some(format!(
                "**#{}**: {}\n\nA shortcut field is refused {} (`s1ql_shortcut_field`): \
                 name the fields.",
                shortcut.name,
                shortcut.summary,
                if ctx.search {
                    "after a `|`"
                } else {
                    "in a rule body"
                }
            ))
        }
        K::IN_KW | K::CONTAINS_KW | K::MATCHES_KW | K::STARTS_WITH_KW | K::ENDS_WITH_KW => {
            let name = text.split(':').next().unwrap_or(text).to_ascii_lowercase();
            let operator = catalog.operator(&name)?;
            let modifiers = if operator.modifiers.is_empty() {
                String::new()
            } else {
                let list: Vec<String> = operator
                    .modifiers
                    .iter()
                    .map(|m| format!("`:{m}`"))
                    .collect();
                format!("\n\nModifiers: {}.", list.join(", "))
            };
            Some(format!(
                "**{}**: {}{modifiers}",
                operator.name, operator.summary
            ))
        }
        K::AND_KW | K::OR_KW | K::NOT_KW | K::TRUE_KW | K::FALSE_KW | K::NULL_KW => {
            let word = text.to_ascii_lowercase();
            if ctx.search && word == "null" {
                return Some(format!("**null**: {NULL_IN_HUNT}"));
            }
            let (name, doc) = KEYWORDS.iter().find(|(name, _)| *name == word)?;
            Some(format!("**{name}**: {doc}"))
        }
        K::STRING | K::NUMBER => value_hover(&tokens, k),
        _ => None,
    }
}

/// The hover of an uncatalogued field that is an OCSF attribute path (`actor.user.name`,
/// `severity_id`): SentinelOne AI SIEM keeps a normalised event's OCSF attributes at the event
/// root. None for a path under one of SentinelOne's own roots (`src`, `event`, ...), which OCSF's
/// catalogue does not read.
fn ocsf_hover(path: &str) -> Option<String> {
    if check::under_catalogued_root(path) {
        return None;
    }
    let resolved = opentide_ocsf::resolve(path).ok()?;
    let mut text = format!(
        "**{path}** ({}): OCSF {} attribute, {}.",
        resolved.type_label(),
        opentide_ocsf::catalog().version(),
        resolved.attribute.caption
    );
    if resolved.free_form {
        text.push_str(" Free-form: any child is allowed.");
    }
    Some(text)
}

/// The completions after `<object>.` of an OCSF attribute path being typed (`actor.`,
/// `actor.us`): the attributes under the object, as whole paths. Empty when the word has no dot,
/// starts with a dot or one of SentinelOne's own roots, or its parent is no OCSF object.
fn ocsf_completions(word: &str) -> Vec<CompletionItem> {
    let Some((parent, _)) = word.rsplit_once('.') else {
        return Vec::new();
    };
    // An empty parent is a word that starts with the dot (`.`, `resources[*].`): no object, and
    // `children("")` is the event root.
    if parent.is_empty() || check::under_catalogued_root(parent) {
        return Vec::new();
    }
    opentide_ocsf::children(parent)
        .into_iter()
        .map(|attribute| {
            let path = format!("{parent}.{}", attribute.name);
            let resolved = opentide_ocsf::resolve(&path).ok();
            let kind = match resolved.as_ref().map(|r| r.kind) {
                Some(opentide_ocsf::ValueKind::Object(_)) => CompletionKind::Module,
                _ => CompletionKind::Property,
            };
            let label = resolved.map(|r| r.type_label()).unwrap_or_default();
            CompletionItem::new(path, kind).with_detail(format!("{} ({label})", attribute.caption))
        })
        .collect()
}

/// The hover of a literal compared with a field whose values are known: a string that is a value
/// of `event.type` or `event.category`, a number (quoted or not) of an OCSF enum attribute.
fn value_hover(tokens: &[Tok<'_>], k: usize) -> Option<String> {
    let field = compared_field(tokens, k)?;
    let (kind, text, _) = tokens[k];
    if field != "event.type" && field != "event.category" {
        return ocsf_value_hover(field, kind, text);
    }
    if kind != K::STRING {
        return None;
    }
    let inner = text.get(1..text.len().checked_sub(1)?)?;
    let catalog = Catalog::cached();
    catalog
        .values_of(field)
        .find(|v| v.value == inner)
        .map(|v| format!("**{}** (`{field}`): {}", v.value, v.summary))
}

/// The hover of the number `text` of the OCSF enum attribute `path`: `4` of `severity_id` is
/// `High`. At the event root the caption can depend on the event's class (`activity_id` 1 is
/// `Create`, `Logon`, ...): the captions are listed when they are few, else counted.
fn ocsf_value_hover(path: &str, kind: K, text: &str) -> Option<String> {
    let attribute = check::ocsf_enum(path)?;
    let number = if kind == K::NUMBER {
        text.replace('_', "")
    } else {
        let inner = check::decode(text.get(1..text.len().checked_sub(1)?)?);
        check::numeric(&inner)?;
        inner
    };
    let number = check::integer(&number)?;
    let captions: Vec<&str> = attribute
        .captions()
        .into_iter()
        .filter(|v| v.number() == Some(number))
        .map(|v| v.caption.as_str())
        .collect();
    let version = opentide_ocsf::catalog().version();
    let value = format!("a value of OCSF {version} `{path}`");
    match captions.as_slice() {
        [] => None,
        [caption] => Some(format!("**{number}** ({caption}): {value}.")),
        many if many.len() <= opentide_ocsf::LIST_LIMIT => Some(format!(
            "**{number}**: {value}, whose caption depends on the event's class: {}.",
            many.join(", ")
        )),
        many => Some(format!(
            "**{number}**: {value}, whose caption depends on the event's class ({} captions).",
            many.len()
        )),
    }
}

/// The field that the literal at token `k` is compared to: the literal is the right side of an
/// operator that takes values, alone or in parentheses, or a value of an `in` list, and the
/// field is the operator's left side. A number with a sign is no literal here (`-4` is not `4`),
/// and neither is a part of a sum (`4 - 1`).
fn compared_field<'a>(tokens: &[Tok<'a>], k: usize) -> Option<&'a str> {
    let mut i = previous_significant(tokens, k)?;
    let mut listed = false;
    // Back over the values before it, a sign before each or not, to the list's parenthesis.
    while tokens[i].0 == K::COMMA {
        listed = true;
        let value = previous_significant(tokens, i)?;
        if !matches!(
            tokens[value].0,
            K::STRING
                | K::RAW_STRING
                | K::TRIPLE_STRING
                | K::NUMBER
                | K::TRUE_KW
                | K::FALSE_KW
                | K::NULL_KW
        ) {
            return None;
        }
        i = previous_significant(tokens, value)?;
        if tokens[i].0 == K::MINUS {
            i = previous_significant(tokens, i)?;
        }
    }
    if listed && tokens[i].0 != K::L_PAREN {
        return None;
    }
    let mut opened = 0_usize;
    while tokens[i].0 == K::L_PAREN {
        opened += 1;
        i = previous_significant(tokens, i)?;
    }
    // What follows the literal and the parentheses it stands in: those of a group or a call around
    // the comparison are not the value's.
    let mut after = tokens
        .iter()
        .skip(k + 1)
        .map(|token| token.0)
        .filter(|kind| !kind.is_trivia())
        .peekable();
    while opened > 0 && after.next_if_eq(&K::R_PAREN).is_some() {
        opened -= 1;
    }
    match after.next() {
        Some(K::PLUS | K::MINUS | K::SLASH | K::PERCENT) => return None,
        // `* contains 'x'` is a term of its own.
        Some(K::STAR) if !matches!(after.next(), Some(K::CONTAINS_KW | K::MATCHES_KW)) => {
            return None;
        }
        _ => {}
    }
    let operator = tokens[i].0;
    let takes = if listed {
        operator == K::IN_KW
    } else {
        matches!(
            operator,
            K::EQ | K::EQ_EQ | K::BANG_EQ | K::IN_KW | K::EQ_ANYCASE
        )
    };
    if !takes {
        return None;
    }
    let field = previous_significant(tokens, i)?;
    let (kind, name, _) = tokens[field];
    (kind == K::IDENT).then_some(name)
}

/// A function's arguments, as a signature shows them.
fn arguments(min: i32, max: i32) -> String {
    parameters(min, max).join(", ")
}

/// The parameter labels of a function with `min` to `max` arguments (`-1` is variadic).
fn parameters(min: i32, max: i32) -> Vec<String> {
    let min = usize::try_from(min).unwrap_or(0);
    let shown = usize::try_from(max).unwrap_or(min.max(1));
    let mut out: Vec<String> = (1..=shown).map(|i| format!("arg{i}")).collect();
    if max < 0 {
        out.push("…".to_owned());
    }
    out
}

/// The token of the string the cursor at `offset` is inside, if it is: a closed string it is in
/// before its closing quote, or the quote of one that never closes (the lexer reads its quote as
/// an error token and what is typed after it as other tokens).
fn string_at(source: &str, toks: &[Tok<'_>], offset: usize) -> Option<usize> {
    let k = token_at(toks, offset.saturating_sub(1))?;
    let (kind, text, start) = toks[k];
    if kind == K::STRING && start < offset && offset < start + text.len() {
        return Some(k);
    }
    // The line's start, found once: a token starts on the cursor's line if it starts after it.
    let line = source.get(..offset)?.rfind('\n').map_or(0, |at| at + 1);
    (0..=k)
        .rev()
        .take_while(|&i| toks[i].2 >= line)
        .find(|&i| toks[i].0 == K::ERROR_TOKEN && matches!(toks[i].1, "'" | "\""))
}

/// The completions at byte `offset` of `source`: inside the string of a comparison with
/// `event.type` or `event.category`, the documented values; elsewhere, at the start of a word,
/// the fields, the functions, the operators and the keywords.
#[must_use]
pub fn completions(source: &str, offset: usize) -> Vec<CompletionItem> {
    completions_with(source, offset, &Context::RULE)
}

/// [`completions`] of a body of `ctx`: in a hunt, after a `|`, the commands; in a stage, its words
/// and the functions it can call too.
#[must_use]
pub fn completions_with(source: &str, offset: usize, ctx: &Context) -> Vec<CompletionItem> {
    let offset = offset.min(source.len());
    if !source.is_char_boundary(offset) {
        return Vec::new();
    }
    let catalog = Catalog::cached();
    let toks = tokens(source);
    // Inside a string: its values, or nothing (a string is text).
    if let Some(k) = string_at(source, &toks, offset) {
        return compared_field(&toks, k)
            .map(|field| {
                catalog
                    .values_of(field)
                    .map(|v| {
                        CompletionItem::new(v.value.clone(), CompletionKind::Enum)
                            .with_detail(v.summary.clone())
                    })
                    .collect()
            })
            .unwrap_or_default();
    }
    // Inside a comment: nothing.
    if token_at(&toks, offset.saturating_sub(1))
        .is_some_and(|k| toks[k].0 == K::COMMENT && toks[k].2 < offset)
    {
        return Vec::new();
    }
    // After `<ocsf object>.`: the object's attributes, of a path that is no SentinelOne root.
    let before = &source.as_bytes()[..offset];
    // The byte after the last one that is no path character is a character boundary: the bytes of
    // a multi-byte character are all above ASCII.
    let word_start = before
        .iter()
        .rposition(|b| !(b.is_ascii_alphanumeric() || matches!(b, b'_' | b'.')))
        .map_or(0, |at| at + 1);
    let ocsf = ocsf_completions(source.get(word_start..offset).unwrap_or_default());
    if !ocsf.is_empty() {
        return ocsf;
    }
    // The word being typed is no part of what says where it stands.
    let at = ctx.search.then(|| {
        let typed = toks.partition_point(|&(_, text, start)| start + text.len() < offset);
        let typed = typed.min(toks.len());
        let word = toks.get(typed).is_some_and(|&(kind, _, start)| {
            start < offset && !matches!(kind, K::PIPE | K::L_PAREN | K::R_PAREN)
        });
        stands(
            &toks,
            if word {
                typed
            } else {
                (typed + 1).min(toks.len())
            },
        )
    });
    if at == Some(At::Command) {
        // `where` is `filter` on one data source: hovered, not offered.
        return catalog
            .commands
            .iter()
            .filter(|c| c.name != "where")
            .map(|c| {
                CompletionItem::new(c.name.clone(), CompletionKind::Keyword)
                    .with_detail(c.summary.clone())
            })
            .collect();
    }
    let mut items: Vec<CompletionItem> = catalog
        .fields
        .iter()
        .map(|f| {
            CompletionItem::new(f.name.clone(), CompletionKind::Property).with_detail(f.ty.clone())
        })
        .collect();
    items.extend(function_items(catalog, at));
    items.extend(catalog.operators.iter().map(|o| {
        let mut item = CompletionItem::new(o.name.clone(), CompletionKind::Keyword)
            .with_detail(o.summary.clone());
        if !o.modifiers.is_empty() {
            let list: Vec<String> = o.modifiers.iter().map(|m| format!(":{m}")).collect();
            item = item.with_label_detail(list.join(" "));
        }
        item
    }));
    items.extend(KEYWORDS.iter().map(|(name, text)| {
        CompletionItem::new(*name, CompletionKind::Keyword).with_detail(*text)
    }));
    if let Some(At::Stage(command)) = at {
        items.extend(
            STAGE_WORDS
                .iter()
                .filter(|(_, commands, _)| is_one_of(command, commands))
                .map(|(name, _, text)| {
                    CompletionItem::new(*name, CompletionKind::Keyword).with_detail(*text)
                }),
        );
    }
    items
}

/// The functions that can be called where `at` says (`None` is a rule body), and `any` and `all`.
fn function_items(catalog: &Catalog, at: Option<At<'_>>) -> Vec<CompletionItem> {
    // A name can have a function of each kind: it is offered once, as the first of them.
    let mut offered = std::collections::HashSet::new();
    let functions = catalog
        .functions
        .iter()
        .filter(|f| callable(f.kind, at) && offered.insert(f.name.as_str()));
    let mut items: Vec<CompletionItem> = functions
        .map(|f| {
            CompletionItem::new(f.name.clone(), CompletionKind::Function).with_detail(format!(
                "{}({})",
                f.name,
                arguments(f.min_args, f.max_args)
            ))
        })
        .collect();
    // In a stage that aggregates, `any` is the catalogue's aggregate, offered above.
    items.extend(
        ["any", "all"]
            .into_iter()
            .filter(|name| !offered.contains(name))
            .map(|name| {
                CompletionItem::new(name, CompletionKind::Function)
                    .with_detail("any(field, …) = value")
            }),
    );
    items
}

/// Whether a function of `kind` can be called where `at` says; `None` is a rule body.
fn callable(kind: FunctionKind, at: Option<At<'_>>) -> bool {
    match kind {
        FunctionKind::Scalar => true,
        FunctionKind::Array => at.is_some(),
        FunctionKind::Window => matches!(at, Some(At::Stage(_))),
        FunctionKind::Aggregate => matches!(at, Some(At::Stage(command))
            if is_one_of(command, &["group", "top"])),
    }
}

/// The signature help at byte `offset` of `source`: the function whose argument list the cursor
/// is in, with the argument it is at.
#[must_use]
pub fn signature_help(source: &str, offset: usize) -> Option<SignatureHelp> {
    signature_help_with(source, offset, &Context::RULE)
}

/// [`signature_help`] of a body of `ctx`: in a hunt, a signature for each kind of the function.
#[must_use]
pub fn signature_help_with(source: &str, offset: usize, ctx: &Context) -> Option<SignatureHelp> {
    let offset = offset.min(source.len());
    let toks = tokens(source);
    // Open parentheses: the call they open, if any, and the commas since.
    let mut open: Vec<(Option<&str>, u32)> = Vec::new();
    for (i, &(kind, _, start)) in toks.iter().enumerate() {
        if start >= offset {
            break;
        }
        match kind {
            K::L_PAREN => {
                let name = i.checked_sub(1).and_then(|p| {
                    let (k, name, at) = toks[p];
                    (k == K::IDENT && at + name.len() == start).then_some(name)
                });
                open.push((name, 0));
            }
            K::R_PAREN => {
                open.pop();
            }
            K::COMMA => {
                if let Some(top) = open.last_mut() {
                    top.1 += 1;
                }
            }
            _ => {}
        }
    }
    let (name, commas) = open.iter().rev().find_map(|&(n, c)| n.map(|n| (n, c)))?;
    let name = name.rsplit('.').next().unwrap_or(name);
    let all = functions(Catalog::cached(), name, ctx.search);
    let first = all.first()?;
    let shown = parameters(first.min_args, first.max_args).len();
    let last = u32::try_from(shown.saturating_sub(1)).unwrap_or(0);
    Some(SignatureHelp {
        signatures: all.into_iter().map(signature).collect(),
        active_signature: 0,
        active_parameter: commas.min(last),
    })
}

fn signature(function: &Function) -> SignatureInformation {
    let params = parameters(function.min_args, function.max_args);
    SignatureInformation {
        label: format!("{}({})", function.name, params.join(", ")),
        documentation: Some(function.summary.clone()),
        parameters: params
            .into_iter()
            .map(|label| ParameterInformation {
                label,
                documentation: None,
            })
            .collect(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn hover_names_a_field_a_function_an_operator_and_a_shortcut() {
        let text = hover("src.process.name = 'x'", 3).expect("hover");
        assert!(text.starts_with("**src.process.name** (string)"), "{text}");
        assert!(hover("a.b.c.unknown = 1", 2).is_none());
        let text = hover("lower(a) = 'x'", 2).expect("hover");
        assert!(text.starts_with("**lower**(arg1)"), "{text}");
        let text = hover("a contains:matchcase 'x'", 5).expect("hover");
        assert!(text.starts_with("**contains**:"), "{text}");
        assert!(
            text.contains("`:matchcase`") && text.contains("`:anycase`"),
            "{text}"
        );
        let text = hover("#hash = 'x'", 1).expect("hover");
        assert!(
            text.starts_with("**#hash**:") && text.contains("s1ql_shortcut_field"),
            "{text}"
        );
        assert!(hover("#nothing = 'x'", 1).is_none());
    }

    #[test]
    fn hover_reads_a_method_by_its_last_segment() {
        let text = hover("a.substr(1) = 'x'", 3).expect("hover");
        assert!(text.starts_with("**substr**"), "{text}");
        // A name followed by a space is a field, not a call.
        assert!(hover("lower (a) = 'x'", 2).is_none());
    }

    #[test]
    fn hover_names_the_keywords_and_the_values() {
        assert!(hover("a = 1 AND b = 2", 6).is_some_and(|t| t.starts_with("**and**")));
        assert!(hover("a = 1 or b = 2", 6).is_some_and(|t| t.starts_with("**or**")));
        assert!(hover("NOT (a = 1)", 1).is_some_and(|t| t.starts_with("**not**")));
        assert!(hover("a = null", 6).is_some_and(|t| t.starts_with("**null**")));
        let text = hover("event.type = 'Process Creation'", 16).expect("hover");
        assert!(
            text.starts_with("**Process Creation** (`event.type`)"),
            "{text}"
        );
        assert!(hover("event.type in ('x', 'Process Creation')", 25).is_some());
        assert!(hover("other = 'Process Creation'", 12).is_none());
        assert!(hover("event.type = 'Nothing'", 15).is_none());
        assert!(hover("a = 1", 99).is_none());
        assert!(hover("", 0).is_none());
    }

    #[test]
    fn completion_lists_fields_functions_operators_and_keywords() {
        let items = completions("src.pro", 7);
        let has = |label: &str, kind: CompletionKind| {
            items.iter().any(|i| i.label == label && i.kind == kind)
        };
        assert!(has("src.process.name", CompletionKind::Property));
        assert!(has("lower", CompletionKind::Function));
        assert!(has("any", CompletionKind::Function));
        assert!(has("contains", CompletionKind::Keyword));
        assert!(has("and", CompletionKind::Keyword));
        let contains = items
            .iter()
            .find(|i| i.label == "contains")
            .expect("contains");
        assert_eq!(
            contains.label_detail.as_deref(),
            Some(":matchcase :anycase")
        );
        let and = items.iter().find(|i| i.label == "and").expect("and");
        assert!(and.label_detail.is_none());
    }

    #[test]
    fn completion_inside_a_comment_is_empty() {
        assert!(completions("a = 1 // src.pro", 16).is_empty());
        assert!(!completions("a = 1 // c\nsrc.pro", 18).is_empty());
    }

    #[test]
    fn completion_in_the_string_of_an_enum_field_lists_its_values() {
        let items = completions("event.type = 'Pro", 17);
        assert!(
            items
                .iter()
                .any(|i| i.label == "Process Creation" && i.kind == CompletionKind::Enum)
        );
        assert!(items.iter().all(|i| i.kind == CompletionKind::Enum));
        let items = completions("event.category in ('file', 'pr", 30);
        assert!(items.iter().any(|i| i.label == "process"));
        assert!(items.iter().all(|i| i.kind == CompletionKind::Enum));
        // Another field's string is text; a closed string is not being typed in.
        assert!(completions("a = 'x", 6).is_empty());
        assert!(
            !completions("event.type = 'Process Creation' ", 32)
                .iter()
                .all(|i| i.kind == CompletionKind::Enum)
        );
        // The values of `event.category` are not those of `event.type`.
        let types = completions("event.type = '", 14);
        let categories = completions("event.category = '", 18);
        assert!(types.iter().any(|i| i.label == "Process Creation"));
        assert!(!categories.iter().any(|i| i.label == "Process Creation"));
    }

    #[test]
    fn completion_inside_a_closed_string_lists_its_values() {
        // The cursor after `'Pro` of a closed string: its field's values.
        let items = completions("event.type = 'Process Creation'", 17);
        assert!(
            items
                .iter()
                .any(|i| i.label == "Process Creation" && i.kind == CompletionKind::Enum)
        );
        // A character the lexer refuses is no open quote: no values.
        let items = completions("event.type = @ ", 15);
        assert!(!items.iter().any(|i| i.kind == CompletionKind::Enum));
        // Inside a word that is not a string, and right after a closed string: no values.
        let items = completions("event.type = abc", 15);
        assert!(!items.iter().any(|i| i.kind == CompletionKind::Enum));
        let items = completions("event.type = 'Process Creation'", 31);
        assert!(!items.iter().any(|i| i.kind == CompletionKind::Enum));
        // At the very start of a string, before its quote: not inside it.
        let items = completions("'Process Creation' = event.type", 0);
        assert!(
            items
                .iter()
                .any(|i| i.label == "src.process.name" && i.kind == CompletionKind::Property)
        );
        assert!(!items.iter().any(|i| i.kind == CompletionKind::Enum));
        // A quote left open at the end of the line before is not this line's.
        let source = "a = '\nevent.type = ";
        assert!(
            completions(source, source.len())
                .iter()
                .any(|i| i.label == "src.process.name" && i.kind == CompletionKind::Property)
        );
    }

    #[test]
    fn signature_help_names_the_call_and_the_argument() {
        let help = signature_help("net_ipsubnet(a, ", 16).expect("help");
        assert_eq!(help.active_parameter, 1);
        let signature = &help.signatures[0];
        assert!(
            signature.label.starts_with("net_ipsubnet(arg1, arg2"),
            "{}",
            signature.label
        );
        assert_eq!(signature.parameters[0].label, "arg1");
        assert_eq!(
            signature_help("lower(", 6).expect("help").active_parameter,
            0
        );
        // The cursor past the last parameter stays on it.
        assert_eq!(
            signature_help("lower(a, b, c, ", 15)
                .expect("help")
                .active_parameter,
            0
        );
    }

    #[test]
    fn signature_help_skips_groups_and_closed_calls() {
        assert_eq!(
            signature_help("net_ipsubnet((a), ", 18)
                .expect("help")
                .active_parameter,
            1
        );
        assert_eq!(
            signature_help("net_ipsubnet(lower(a), ", 23)
                .expect("help")
                .active_parameter,
            1
        );
        let inner = signature_help("net_ipsubnet(lower(", 19).expect("help");
        assert!(inner.signatures[0].label.starts_with("lower("));
        assert!(signature_help("lower(a) = ", 11).is_none());
        assert!(signature_help("(a, ", 4).is_none());
        assert!(signature_help("unknown(", 8).is_none());
        assert!(signature_help("a = 1", 3).is_none());
    }

    #[test]
    fn variadic_functions_show_an_ellipsis() {
        assert_eq!(parameters(1, -1), ["arg1", "…"]);
        assert_eq!(parameters(2, 2), ["arg1", "arg2"]);
        assert_eq!(parameters(0, 0), Vec::<String>::new());
        assert_eq!(arguments(1, 1), "arg1");
    }

    #[test]
    fn hover_names_an_ocsf_attribute_path_that_is_no_sentinelone_field() {
        assert_eq!(
            hover("actor.user.name = 1", 3).as_deref(),
            Some("**actor.user.name** (string): OCSF 1.10.0 attribute, Name.")
        );
        assert_eq!(
            hover("severity_id = 5", 3).as_deref(),
            Some("**severity_id** (integer): OCSF 1.10.0 attribute, Severity ID.")
        );
        assert_eq!(
            hover("src_endpoint.ip = 1", 3).as_deref(),
            Some("**src_endpoint.ip** (string (ip_t)): OCSF 1.10.0 attribute, IP Address.")
        );
        assert_eq!(
            hover("unmapped.x.y = 1", 3).as_deref(),
            Some(
                "**unmapped.x.y** (json): OCSF 1.10.0 attribute, Unmapped Data. Free-form: any \
                 child is allowed."
            )
        );
        // A path OCSF lacks, and a name under SentinelOne's own roots, keep the catalogue's.
        assert!(hover("actor.usr.name = 1", 3).is_none());
        assert!(hover("src.process.nmae = 1", 3).is_none());
        assert!(hover("url.path = 1", 1).is_none());
        let text = hover("src.process.name = 1", 3).expect("hover");
        assert!(text.starts_with("**src.process.name** (string)"), "{text}");
        // `message` is both: the catalogue's reading wins.
        let text = hover("message = 'x'", 1).expect("hover");
        assert!(!text.contains("OCSF"), "{text}");
    }

    #[test]
    fn hover_names_a_number_of_an_ocsf_enum() {
        let high = "**4** (High): a value of OCSF 1.10.0 `severity_id`.";
        for (source, offset) in [
            ("severity_id = 4", 14),
            ("severity_id == 4.0", 15),
            ("severity_id != '4'", 16),
            ("severity_id in (5, 4)", 19),
            ("severity_id in:anycase ('5', '4')", 30),
            ("severity_id = 0_4", 15),
            // After a value of any kind in the list, one with a sign included.
            ("severity_id in (-1, 4)", 20),
            ("severity_id in (r'5', \"\"\"5\"\"\", 4)", 31),
            ("severity_id in (true, false, null, 4)", 35),
            ("severity_id = 4 * contains 'x'", 14),
            ("severity_id = 4 * matches 'x'", 14),
            // Arithmetic on the comparison, not on its value.
            ("(severity_id = 4) - 1 = 0", 15),
            ("(severity_id in (5, 4)) + 1 = 1", 20),
            ("count(severity_id = (4)) * 100 > 1", 21),
            ("severity_id = (4)", 15),
        ] {
            assert_eq!(hover(source, offset).as_deref(), Some(high), "{source}");
        }
        assert_eq!(
            hover("actor.user.type_id = 1", 21).as_deref(),
            Some("**1** (User): a value of OCSF 1.10.0 `actor.user.type_id`.")
        );
        // The caption of one number can depend on the event's class.
        assert_eq!(
            hover("activity_id = 14", 15).as_deref(),
            Some(
                "**14**: a value of OCSF 1.10.0 `activity_id`, whose caption depends on the \
                 event's class: Assign Privileges, Check Out, Open."
            )
        );
        let text = hover("activity_id = 1", 14).expect("hover");
        assert!(
            text.starts_with(
                "**1**: a value of OCSF 1.10.0 `activity_id`, whose caption depends on the \
                 event's class ("
            ) && text.ends_with(" captions)."),
            "{text}"
        );
        // No value of the enum, no number, no enum, no field, a SentinelOne root, an ordering.
        for (source, offset) in [
            ("severity_id = 7", 14),
            ("severity_id = 4.5", 15),
            ("severity_id = 'High'", 16),
            ("actor.user.name = 4", 18),
            ("unmapped.severity_id = 4", 23),
            ("src.severity_id = 4", 18),
            ("event.type = 4", 13),
            ("lower(severity_id) = 4", 21),
            ("severity_id < 4", 14),
            ("severity_id = -4", 15),
            ("severity_id in (5, -4)", 20),
            // No value of the comparison: a part of its right side, or an argument after it.
            ("severity_id = 5 - (4)", 19),
            ("severity_id = -(4)", 16),
            ("if(severity_id == 5 - 1, 4, 2)", 25),
            ("if(severity_id == 5, 4, 2)", 21),
            ("f(severity_id in 5, 4)", 20),
            ("severity_id = 4 - 1", 14),
            ("severity_id = (4) * 2", 15),
            ("severity_id = ((4) * 2)", 16),
            ("(severity_id = ((4)) / 2)", 17),
            ("4", 0),
        ] {
            assert_eq!(hover(source, offset), None, "{source}");
        }
    }

    #[test]
    fn completion_after_an_ocsf_object_offers_its_attributes_as_whole_paths() {
        let children = opentide_ocsf::children("actor");
        let items = completions("actor.", 6);
        assert_eq!(items.len(), children.len());
        for (item, attribute) in items.iter().zip(&children) {
            assert_eq!(item.label, format!("actor.{}", attribute.name));
        }
        let user = items
            .iter()
            .find(|i| i.label == "actor.user")
            .expect("user");
        assert_eq!(user.kind, CompletionKind::Module);
        assert_eq!(user.detail.as_deref(), Some("User (object (user))"));
        let name = completions("actor.user.", 11);
        let name = name
            .iter()
            .find(|i| i.label == "actor.user.name")
            .expect("name");
        assert_eq!(name.kind, CompletionKind::Property);
        assert_eq!(name.detail.as_deref(), Some("Name (string)"));
        // Partly typed, and inside a query.
        let typed = completions("a = 1 and actor.us", 18);
        assert_eq!(typed.len(), children.len());
        assert!(typed.iter().all(|i| i.label.starts_with("actor.")));
        // After a non-ASCII character the word still starts after it.
        assert_eq!(completions("é actor.", 9).len(), children.len());
    }

    #[test]
    fn completion_after_a_sentinelone_root_or_a_non_object_is_the_usual_list() {
        let usual = completions("", 0);
        assert!(usual.iter().any(|i| i.label == "src.process.name"));
        // A SentinelOne root, a scalar, a free-form attribute, a word with no dot, a path OCSF
        // lacks: no OCSF attributes, the same list as anywhere else.
        for source in [
            "src.",
            "url.",
            "severity_id.",
            "unmapped.",
            "act",
            "nothing.",
            "1.",
        ] {
            assert_eq!(completions(source, source.len()), usual, "{source:?}");
        }
        // A word that starts with the dot has no parent object: not the event root's attributes.
        for source in [".", "a = .", "resources[*].", "observables[*].na"] {
            assert_eq!(completions(source, source.len()), usual, "{source:?}");
        }
        // An underscore is part of an attribute's name.
        let endpoint = completions("src_endpoint.", 13);
        assert_eq!(
            endpoint.len(),
            opentide_ocsf::children("src_endpoint").len()
        );
        assert!(endpoint.iter().any(|i| i.label == "src_endpoint.ip"));
    }
}
