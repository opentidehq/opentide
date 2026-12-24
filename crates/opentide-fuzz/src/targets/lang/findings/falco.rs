//! Falco: the fields a condition names, and Falco's list expansion read off
//! its AST (#4167).
//!
//! - `fields`: `opentide_falco::fields` gives the texts of the analysis's
//!   `property` tokens (a field's name, the one capture a field takes), in
//!   source order, each once. A field list left empty, out of order or
//!   repeated is a wrong answer, on any text.
//! - `expansion`: for a list the condition names as a bare item of a list
//!   (`in (shells)`), `opentide_falco::debug_expansion` under a block list of
//!   that name with one item expands it (Falco replaces the name in the text,
//!   so the text changes), the parse of the expanded text, where it parses, has
//!   the item in a list, and the expansion read off the AST, where it is read,
//!   is that parse. An expansion that loses the block's lists answers `None` or
//!   the parse of a text without the item. (The expanded text need not parse: a
//!   default list with no items leaves a bare `in trusted_images` with nothing
//!   after `in`, as Falco's own expansion does.) An expansion read off the AST
//!   is of a text that parses. It is asked under an item of one bare word
//!   ([`BARE_ITEM`]) and under one that holds spaces ([`ITEM`]), a syntax error
//!   if it is written without its quotes.
//! - `ast`: an `and` or `or` of the AST has two operands or more: libsinsp's
//!   parser gives a lone operand back as it is.
//! - `order`: under two block lists that name each other, the condition's first
//!   and [`OTHER`], whose name sorts before any word, the expansion leaves
//!   [`OTHER`] (#4294): each list is read in block order, and an item names a
//!   list only when that list is loaded before it. Read in name order, the
//!   second would give the first's name back. Asked again with [`BARE_ITEM`]
//!   in the second too, it leaves both: a word is written without quotes, and
//!   [`OTHER`] in quotes would not be expanded after the first. (One item is
//!   asked as well as two: only it still parses where the name is a value.)

use opentide_analysis::HighlightToken;
use opentide_falco::expr::Expr;

use crate::known;

/// The one item of the block list the expansion is asked under: words no
/// default list and no condition of the corpora has, which Falco quotes.
const ITEM: &str = "opentide fuzz item";

/// The same as one bare word, which Falco writes and libsinsp reads back
/// without quotes.
const BARE_ITEM: &str = "opentide_fuzz_item";

/// The second block list of the `order` check: a name that sorts before every
/// name [`bare_list_name`] gives, which starts with a letter or `_`.
const OTHER: &str = "0_opentide_fuzz_list";

/// The checks of the module's header on `text` and its analysis's `tokens`.
pub fn exercise(text: &str, tokens: &[HighlightToken]) {
    if let Some(fault) = fields_fault(text, tokens, &opentide_falco::fields(text)) {
        known::fail("falco_fields", &format!("falco_fields: {fault}"));
    }
    if let Some(fault) = opentide_falco::debug_lower(text, true)
        .ok()
        .and_then(|ast| lone_operand(&ast))
    {
        known::fail(
            "falco_ast",
            &format!("falco_ast: {fault}: `{}`", text.escape_debug()),
        );
    }
    // Each expansion under a block list of the text's own name flattens every
    // default list again: a corpus file that big is a list of conditions the
    // sampled lines hold.
    if text.len() > super::extra_max_input(opentide_analysis::LanguageId::Falco) {
        return;
    }
    let Some(name) = bare_list_name(text) else {
        return;
    };
    let list = |name: &str, items: &[&str]| -> (String, Vec<String>) {
        (
            name.to_owned(),
            items.iter().map(|&item| item.to_owned()).collect(),
        )
    };
    for (check, items, lists) in [
        ("falco_expansion", vec![ITEM], vec![list(&name, &[ITEM])]),
        (
            "falco_expansion",
            vec![BARE_ITEM],
            vec![list(&name, &[BARE_ITEM])],
        ),
        (
            "falco_order",
            vec![OTHER],
            vec![list(&name, &[OTHER]), list(OTHER, &[&name])],
        ),
        (
            "falco_order",
            vec![OTHER, BARE_ITEM],
            vec![list(&name, &[OTHER]), list(OTHER, &[&name, BARE_ITEM])],
        ),
    ] {
        let answer = opentide_falco::debug_expansion(text, &lists);
        if let Some(fault) = items
            .iter()
            .find_map(|item| expansion_fault(&name, item, answer.as_ref()))
        {
            known::fail(
                check,
                &format!(
                    "{check}: `{}` with the block lists {lists:?}: {fault}",
                    text.escape_debug()
                ),
            );
        }
    }
}

/// The first `and` or `or` of `e` with fewer than two operands, if there is
/// one.
fn lone_operand(e: &Expr) -> Option<String> {
    match e {
        Expr::And(c, _) | Expr::Or(c, _) if c.len() < 2 => {
            Some(format!("an `and` or `or` of {} operands", c.len()))
        }
        Expr::And(c, _) | Expr::Or(c, _) => c.iter().find_map(lone_operand),
        Expr::Not(c, _) => lone_operand(c),
        _ => None,
    }
}

/// The texts of the `property` tokens of `tokens`, in source order, each
/// once: the fields of a condition, as `opentide_falco::fields` gives them.
fn property_texts(text: &str, tokens: &[HighlightToken]) -> Vec<String> {
    let mut out: Vec<String> = Vec::new();
    for token in tokens.iter().filter(|t| t.capture == "property") {
        let Some(word) = text.get(token.span.start..token.span.end) else {
            continue;
        };
        if !out.iter().any(|seen| seen == word) {
            out.push(word.to_owned());
        }
    }
    out
}

/// What `fields` says wrong of `text`, if it does.
fn fields_fault(text: &str, tokens: &[HighlightToken], fields: &[String]) -> Option<String> {
    let want = property_texts(text, tokens);
    (fields != want.as_slice()).then(|| {
        format!(
            "`{}` names the fields {want:?} (its property tokens), `fields` gives {fields:?}",
            text.escape_debug()
        )
    })
}

/// The bytes Falco's `resolve_list` takes for a name's ends: a name with
/// another byte beside it (a vertical tab, which libsinsp reads as a blank)
/// is not expanded.
const DELIMITERS: &[u8] = b" \t\n\r(),=";

/// Whether the span `start..end` of `text` has a delimiter (or an end of the
/// text) on each side, as `resolve_list` asks of a name it expands.
fn delimited(text: &str, start: usize, end: usize) -> bool {
    let bytes = text.as_bytes();
    let before = start.checked_sub(1).and_then(|at| bytes.get(at));
    let after = bytes.get(end);
    before.is_none_or(|b| DELIMITERS.contains(b)) && after.is_none_or(|b| DELIMITERS.contains(b))
}

/// The bare items of the lists of `e`, as the text has them: an item whose
/// text is its value, between delimiters, a name a list can take.
fn bare_items<'a>(e: &'a Expr, text: &str, out: &mut Vec<&'a str>) {
    match e {
        Expr::And(c, _) | Expr::Or(c, _) => c.iter().for_each(|c| bare_items(c, text, out)),
        Expr::Not(c, _) => bare_items(c, text, out),
        Expr::Binary { right, .. } => bare_items(right, text, out),
        Expr::List(values, _) => out.extend(
            values
                .iter()
                .filter(|(value, span)| {
                    text.get(span.start..span.end) == Some(value.as_str())
                        && delimited(text, span.start, span.end)
                })
                .map(|(value, _)| value.as_str()),
        ),
        _ => {}
    }
}

/// The first bare item of a list of `text`'s AST that a list can be named:
/// letters, digits and `_`, starting with a letter or `_`. `None` when the
/// text has [`ITEM`], [`BARE_ITEM`] or [`OTHER`] already: the parse would have it whatever the
/// expansion did.
fn bare_list_name(text: &str) -> Option<String> {
    if [ITEM, BARE_ITEM, OTHER]
        .iter()
        .any(|item| text.contains(item))
    {
        return None;
    }
    let ast = opentide_falco::debug_lower(text, true).ok()?;
    let mut items = Vec::new();
    bare_items(&ast, text, &mut items);
    items
        .into_iter()
        .find(|item| {
            let mut chars = item.chars();
            chars
                .next()
                .is_some_and(|c| c.is_ascii_alphabetic() || c == '_')
                && chars.all(|c| c.is_ascii_alphanumeric() || c == '_')
        })
        .map(str::to_owned)
}

/// Whether `e` has `item` among the items of a list.
fn has_item(e: &Expr, item: &str) -> bool {
    match e {
        Expr::And(c, _) | Expr::Or(c, _) | Expr::TransformerList(c, _) => {
            c.iter().any(|c| has_item(c, item))
        }
        Expr::Not(c, _) => has_item(c, item),
        Expr::Binary { left, right, .. } => has_item(left, item) || has_item(right, item),
        Expr::Unary { left, .. } => has_item(left, item),
        Expr::List(values, _) => values.iter().any(|(value, _)| value == item),
        _ => false,
    }
}

/// The answer of `debug_expansion`: the expansion read off the AST, and the
/// parse of the expanded text.
type Expansion = (Option<Expr>, Result<Expr, String>);

/// What the expansion of the list `name` to `item` says wrong, if it does.
fn expansion_fault(name: &str, item: &str, answer: Option<&Expansion>) -> Option<String> {
    let Some((in_place, parsed)) = answer else {
        return Some(format!("`{name}` is not expanded"));
    };
    // An expanded text that does not parse is Falco's answer too: nothing to
    // hold it to, and no reading of the AST to give.
    let parsed = match parsed {
        Ok(parsed) => parsed,
        Err(error) => {
            return in_place.as_ref().map(|in_place| {
                format!("read off the AST {in_place:?}, the expanded text does not parse: {error}")
            });
        }
    };
    if !has_item(parsed, item) {
        return Some(format!(
            "the expanded text has no `{item}` in a list: {parsed:?}"
        ));
    }
    match in_place {
        Some(in_place) if in_place != parsed => Some(format!(
            "read off the AST {in_place:?}, the parse of the expanded text {parsed:?}"
        )),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use opentide_core::{ByteSpan, Position, Range};

    fn token(start: usize, end: usize, capture: &str) -> HighlightToken {
        let at = |c: usize| Position {
            line: 0,
            character: u32::try_from(c).unwrap_or(0),
        };
        HighlightToken {
            span: ByteSpan::new(start, end),
            range: Range {
                start: at(start),
                end: at(end),
            },
            capture: capture.to_owned(),
            token_type: 0,
        }
    }

    fn names(names: &[&str]) -> Vec<String> {
        names.iter().map(|n| (*n).to_owned()).collect()
    }

    const TEXT: &str = "proc.name = a and fd.name = b or proc.name = c";

    fn tokens() -> Vec<HighlightToken> {
        vec![
            token(0, 9, "property"),
            token(10, 11, "operator"),
            token(18, 25, "property"),
            token(33, 42, "property"),
        ]
    }

    #[test]
    fn the_fields_are_the_property_tokens_in_order_once_each() {
        assert_eq!(property_texts(TEXT, &tokens()), ["proc.name", "fd.name"]);
        assert_eq!(
            fields_fault(TEXT, &tokens(), &names(&["proc.name", "fd.name"])),
            None
        );
    }

    #[test]
    fn fields_left_out_reordered_or_repeated_are_reported() {
        for wrong in [
            names(&[]),
            names(&["proc.name"]),
            names(&["fd.name", "proc.name"]),
            names(&["proc.name", "fd.name", "proc.name"]),
            names(&["proc.name", "fd.name", "evt.type"]),
        ] {
            let fault = fields_fault(TEXT, &tokens(), &wrong);
            assert!(
                fault
                    .as_deref()
                    .is_some_and(|f| f.contains("[\"proc.name\", \"fd.name\"]")),
                "{wrong:?}: {fault:?}"
            );
        }
    }

    #[test]
    fn the_engine_gives_the_fields_its_tokens_show() {
        let text = "proc.name in (shells) and fd.name = x and proc.name = y";
        let response = opentide_analysis::analyze(
            &opentide_analysis::MemoryWorkspace { files: Vec::new() },
            opentide_analysis::AnalyzeRequest {
                uri: "condition.falco".to_owned(),
                language: opentide_analysis::LanguageId::Falco,
                text: text.to_owned(),
            },
        );
        let fields = opentide_falco::fields(text);
        assert_eq!(fields, ["proc.name", "fd.name"]);
        assert_eq!(fields_fault(text, &response.tokens, &fields), None);
    }

    #[test]
    fn the_name_asked_is_the_first_bare_item_a_list_can_take() {
        assert_eq!(
            bare_list_name("proc.name in ('q x', 9a, shells, more)").as_deref(),
            Some("shells")
        );
        assert_eq!(
            bare_list_name("not (fd.name pmatch (\"quoted\", _tmp))").as_deref(),
            Some("_tmp")
        );
        assert_eq!(bare_list_name("proc.name = shells"), None);
        assert_eq!(bare_list_name("proc.name in (\"shells\")"), None);
        assert_eq!(bare_list_name(&format!("proc.name in (\"{ITEM}\")")), None);
        assert_eq!(bare_list_name(&format!("proc.name in ({BARE_ITEM})")), None);
        assert_eq!(bare_list_name("proc.name in ("), None);
        // Falco does not expand a name beside a vertical tab or a form feed.
        assert_eq!(bare_list_name("proc.name in (\x0bfoo)"), None);
        assert_eq!(
            bare_list_name(&format!("proc.name in (shells) or fd.name in (\"{ITEM}\")")),
            None
        );
    }

    #[test]
    fn a_name_is_expanded_only_between_resolve_lists_delimiters() {
        let text = "(a,b)\x0bc d=e";
        assert!(delimited(text, 1, 2), "`a` after `(`, before `,`");
        assert!(delimited(text, 3, 4), "`b` after `,`, before `)`");
        assert!(!delimited(text, 6, 7), "`c` after a vertical tab");
        assert!(delimited(text, 8, 9), "`d` after a space, before `=`");
        assert!(delimited(text, 10, 11), "`e` at the end");
        assert!(delimited("x", 0, 1), "the whole text");
        assert!(!delimited("xy", 0, 1), "`x` before a letter");
        assert!(!delimited("a\x0c", 0, 1), "`a` before a form feed");
    }

    #[test]
    fn a_block_list_is_expanded_into_its_item() {
        let text = "proc.name in (sh, shells) and evt.type = open";
        let name = bare_list_name(text).unwrap();
        assert_eq!(name, "sh");
        let answer = opentide_falco::debug_expansion(text, &[(name.clone(), vec![ITEM.into()])]);
        assert!(answer.as_ref().is_some_and(|(ast, _)| ast.is_some()));
        assert_eq!(expansion_fault(&name, ITEM, answer.as_ref()), None);
    }

    #[test]
    fn an_expansion_that_lost_the_block_list_is_reported() {
        let text = "proc.name in (shells) and evt.type = open";
        let parse = |t: &str| opentide_falco::debug_lower(t, true).map_err(|(m, _)| m);
        let right = parse(&format!("proc.name in (\"{ITEM}\") and evt.type = open"));
        let unexpanded = parse(text);
        assert_eq!(
            expansion_fault("shells", ITEM, None).as_deref(),
            Some("`shells` is not expanded")
        );
        // Expanded under the defaults alone: the name is still there.
        let fault = expansion_fault("shells", ITEM, Some(&(None, unexpanded.clone())));
        assert!(fault.is_some_and(|f| f.contains("has no `opentide fuzz item`")));
        // Falco's expansion of an empty default list leaves `in` with
        // nothing: no parse to hold the reading to.
        assert_eq!(
            expansion_fault("shells", ITEM, Some(&(None, Err("bad".into())))),
            None
        );
        // Read off the AST, of a text that does not parse.
        let fault = expansion_fault(
            "shells",
            ITEM,
            Some(&(right.clone().ok(), Err("bad".into()))),
        );
        assert!(fault.is_some_and(|f| f.ends_with("the expanded text does not parse: bad")));
        // Read off the AST otherwise than parsed.
        let fault = expansion_fault("shells", ITEM, Some(&(unexpanded.ok(), right.clone())));
        assert!(fault.is_some_and(|f| f.starts_with("read off the AST")));
        assert_eq!(
            expansion_fault("shells", ITEM, Some(&(right.clone().ok(), right.clone()))),
            None
        );
        assert_eq!(expansion_fault("shells", ITEM, Some(&(None, right))), None);
    }

    #[test]
    fn lists_that_name_each_other_expand_in_block_order() {
        let text = "proc.name in (shells) and evt.type = open";
        let list = |name: &str, items: &[&str]| -> (String, Vec<String>) {
            (
                name.to_owned(),
                items.iter().map(|&item| item.to_owned()).collect(),
            )
        };
        let first = list("shells", &[OTHER]);
        let second = list(OTHER, &["shells", BARE_ITEM]);
        let answer = opentide_falco::debug_expansion(text, &[first.clone(), second.clone()]);
        for item in [OTHER, BARE_ITEM] {
            assert_eq!(expansion_fault("shells", item, answer.as_ref()), None);
        }
        // The first list's item written in quotes: the second is not expanded.
        let quoted = opentide_falco::debug_lower(
            &format!("proc.name in (\"{OTHER}\") and evt.type = open"),
            true,
        )
        .map_err(|(message, _)| message);
        assert!(expansion_fault("shells", BARE_ITEM, Some(&(None, quoted))).is_some());
        // The other order gives the name back.
        let answer = opentide_falco::debug_expansion(text, &[second, first]);
        let fault = expansion_fault("shells", OTHER, answer.as_ref());
        assert!(
            fault
                .as_deref()
                .is_some_and(|f| f.starts_with(&format!("the expanded text has no `{OTHER}`"))),
            "{fault:?}"
        );
        assert_eq!(
            bare_list_name(&format!("proc.name in (shells, {OTHER})")),
            None
        );
    }
}
