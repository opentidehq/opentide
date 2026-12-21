//! Falco: the fields a condition names, and Falco's list expansion read off
//! its AST (#4167).
//!
//! - `fields`: `opentide_falco::fields` gives the texts of the analysis's
//!   `property` tokens (a field's name, the one capture a field takes), in
//!   source order, each once. A field list left empty, out of order or
//!   repeated is a wrong answer, on any text.
//! - `expansion`: for a list the condition names as a bare item of a list
//!   (`in (shells)`), `opentide_falco::debug_expansion` under a block list of
//!   that name, whose one item is [`ITEM`], expands it (Falco replaces the
//!   name in the text, so the text changes), the parse of the expanded text,
//!   where it parses, has the item in a list, and the expansion read off the
//!   AST, where it is read, is that parse. An expansion that loses the
//!   block's lists answers `None` or the parse of a text without the item.
//!   (The expanded text need not parse: a default list with no items leaves
//!   `in` with nothing after it, as Falco's own expansion does.)

use opentide_analysis::HighlightToken;
use opentide_falco::expr::Expr;

use crate::known;

/// The one item of the block list the expansion is asked under: a word no
/// default list and no condition of the corpora has.
const ITEM: &str = "opentide_fuzz_item";

/// The checks of the module's header on `text` and its analysis's `tokens`.
pub fn exercise(text: &str, tokens: &[HighlightToken]) {
    if let Some(fault) = fields_fault(text, tokens, &opentide_falco::fields(text)) {
        known::fail("falco_fields", &format!("falco_fields: {fault}"));
    }
    let Some(name) = bare_list_name(text) else {
        return;
    };
    let lists = [(name.clone(), vec![ITEM.to_owned()])];
    let answer = opentide_falco::debug_expansion(text, &lists);
    if let Some(fault) = expansion_fault(&name, answer.as_ref()) {
        known::fail(
            "falco_expansion",
            &format!(
                "falco_expansion: `{}` with the block list {name:?}: {fault}",
                text.escape_debug()
            ),
        );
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

/// The bare items of the lists of `e`, as the text has them: an item whose
/// text is its value, a name a list can take.
fn bare_items<'a>(e: &'a Expr, text: &str, out: &mut Vec<&'a str>) {
    match e {
        Expr::And(c, _) | Expr::Or(c, _) => c.iter().for_each(|c| bare_items(c, text, out)),
        Expr::Not(c, _) => bare_items(c, text, out),
        Expr::Binary { right, .. } => bare_items(right, text, out),
        Expr::List(values, _) => out.extend(
            values
                .iter()
                .filter(|(value, span)| text.get(span.start..span.end) == Some(value.as_str()))
                .map(|(value, _)| value.as_str()),
        ),
        _ => {}
    }
}

/// The first bare item of a list of `text`'s AST that a list can be named:
/// letters, digits and `_`, starting with a letter or `_`, and not [`ITEM`].
fn bare_list_name(text: &str) -> Option<String> {
    let ast = opentide_falco::debug_lower(text, true).ok()?;
    let mut items = Vec::new();
    bare_items(&ast, text, &mut items);
    items
        .into_iter()
        .find(|item| {
            let mut chars = item.chars();
            *item != ITEM
                && chars
                    .next()
                    .is_some_and(|c| c.is_ascii_alphabetic() || c == '_')
                && chars.all(|c| c.is_ascii_alphanumeric() || c == '_')
        })
        .map(str::to_owned)
}

/// Whether `e` has [`ITEM`] among the items of a list.
fn has_item(e: &Expr) -> bool {
    match e {
        Expr::And(c, _) | Expr::Or(c, _) | Expr::TransformerList(c, _) => c.iter().any(has_item),
        Expr::Not(c, _) => has_item(c),
        Expr::Binary { left, right, .. } => has_item(left) || has_item(right),
        Expr::Unary { left, .. } => has_item(left),
        Expr::List(values, _) => values.iter().any(|(value, _)| value == ITEM),
        _ => false,
    }
}

/// The answer of `debug_expansion`: the expansion read off the AST, and the
/// parse of the expanded text.
type Expansion = (Option<Expr>, Result<Expr, String>);

/// What the expansion of the list `name` to [`ITEM`] says wrong, if it does.
fn expansion_fault(name: &str, answer: Option<&Expansion>) -> Option<String> {
    let Some((in_place, parsed)) = answer else {
        return Some(format!("`{name}` is not expanded"));
    };
    // An expanded text that does not parse is Falco's answer too: nothing to
    // hold the AST's reading to.
    let Ok(parsed) = parsed else {
        return None;
    };
    if !has_item(parsed) {
        return Some(format!(
            "the expanded text has no `{ITEM}` in a list: {parsed:?}"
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
        assert_eq!(bare_list_name(&format!("proc.name in ({ITEM})")), None);
        assert_eq!(bare_list_name("proc.name in ("), None);
    }

    #[test]
    fn a_block_list_is_expanded_into_its_item() {
        let text = "proc.name in (sh, shells) and evt.type = open";
        let name = bare_list_name(text).unwrap();
        assert_eq!(name, "sh");
        let answer = opentide_falco::debug_expansion(text, &[(name.clone(), vec![ITEM.into()])]);
        assert!(answer.as_ref().is_some_and(|(ast, _)| ast.is_some()));
        assert_eq!(expansion_fault(&name, answer.as_ref()), None);
    }

    #[test]
    fn an_expansion_that_lost_the_block_list_is_reported() {
        let text = "proc.name in (shells) and evt.type = open";
        let parse = |t: &str| opentide_falco::debug_lower(t, true).map_err(|(m, _)| m);
        let right = parse(&format!("proc.name in ({ITEM}) and evt.type = open"));
        let unexpanded = parse(text);
        assert_eq!(
            expansion_fault("shells", None).as_deref(),
            Some("`shells` is not expanded")
        );
        // Expanded under the defaults alone: the name is still there.
        let fault = expansion_fault("shells", Some(&(None, unexpanded.clone())));
        assert!(fault.is_some_and(|f| f.contains("has no `opentide_fuzz_item`")));
        // Falco's expansion of an empty default list leaves `in` with
        // nothing: no parse to hold the reading to.
        assert_eq!(
            expansion_fault("shells", Some(&(None, Err("bad".into())))),
            None
        );
        // Read off the AST otherwise than parsed.
        let fault = expansion_fault("shells", Some(&(unexpanded.ok(), right.clone())));
        assert!(fault.is_some_and(|f| f.starts_with("read off the AST")));
        assert_eq!(
            expansion_fault("shells", Some(&(right.clone().ok(), right.clone()))),
            None
        );
        assert_eq!(expansion_fault("shells", Some(&(None, right))), None);
    }
}
