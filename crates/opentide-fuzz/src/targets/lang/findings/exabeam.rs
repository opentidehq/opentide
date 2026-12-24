//! Exabeam: what hover answers is tied to the text (#3604), and the tree and the
//! lexer's cuts to the keywords the text has (#4294).
//!
//! - `highlight`: the engine's `highlight` gives the tokens its analysis gives
//!   (`highlight_is_the_analysis_tokens`, `opentide-analysis`), on any text.
//! - `hover`: at the ends of the text and of each token (up to 32), an answer
//!   is one of hover's forms, and the forms that name a word name one the text
//!   has (any case): a keyword (`` `WHERE`: ``), a function's signature (ending
//!   `` · `RGX` ``), a quoted value's entry (`**name** (`subject`)`). A field's
//!   or a prefix's entry is a code block (` ```exabeam `), whose name may be
//!   the field an alias stands for, so only its form is held.
//! - `cuts`: where the lexer cuts a run of letters in two, a keyword ends
//!   (`ASCx` is `AS`, `C`, `x`): no other run is cut, and no piece of letters
//!   goes on past a keyword it starts with.
//! - `tree`: in the tree of a text that parses, no token is empty, and a
//!   clause's node starts with the keyword its kind names (`GroupByClause`
//!   with `GROUP-BY`).
//! - `advanced`: the checker says a query is in the advanced form as a search
//!   exactly where, as a correlation rule, it refuses it for that form.

use std::ops::Range;

use opentide_analysis::HighlightToken;
use opentide_core::codes;
use opentide_exabeam::{Profile, SyntaxKind, SyntaxNode};

use super::hover_offsets;
use crate::known;

/// The keywords the lexer cuts a run of letters after.
const KEYWORDS: [&str; 16] = [
    "FOREACH", "SELECT", "DISTINCT", "AS", "FROM", "WHERE", "GROUP-BY", "ORDER-BY", "ASC", "DESC",
    "LIMIT", "OR", "AND", "NOT", "IN", "TO",
];

/// The checks of the module's header on `text` and its analysis's `tokens`.
pub fn exercise(text: &str, tokens: &[HighlightToken]) {
    let Some(engine) = opentide_analysis::engines::engine(opentide_analysis::LanguageId::Exabeam)
    else {
        return;
    };
    let setting = opentide_highlight::Setting::default();
    let highlighted = engine.highlight(text);
    let analysed = engine.analyze(text).tokens;
    if highlighted != analysed {
        known::fail(
            "exabeam_highlight",
            &format!(
                "exabeam_highlight: highlight gives {} tokens and the analysis {} of `{}`",
                highlighted.len(),
                analysed.len(),
                text.escape_debug()
            ),
        );
        return;
    }
    if let Some(fault) = cuts_fault(text, &opentide_exabeam::debug_lex(text)) {
        known::fail(
            "exabeam_cuts",
            &format!("exabeam_cuts: {fault}: `{}`", text.escape_debug()),
        );
        return;
    }
    if let Some(fault) = opentide_exabeam::syntax_tree(text).and_then(|root| tree_fault(&root)) {
        known::fail(
            "exabeam_tree",
            &format!("exabeam_tree: {fault}: `{}`", text.escape_debug()),
        );
        return;
    }
    let refused = opentide_exabeam::check(text, Profile::Rule)
        .findings
        .iter()
        .any(|finding| finding.code == codes::EXABEAM_ADVANCED_IN_RULE);
    let advanced = opentide_exabeam::check(text, Profile::Search).advanced;
    if let Some(fault) = advanced_fault(advanced, refused) {
        known::fail(
            "exabeam_advanced",
            &format!("exabeam_advanced: {fault}: `{}`", text.escape_debug()),
        );
        return;
    }
    for offset in hover_offsets(text, tokens) {
        let answer = engine.hover(text, offset, &setting);
        if let Some(fault) = hover_fault(text, answer.as_deref()) {
            known::fail(
                "exabeam_hover",
                &format!(
                    "exabeam_hover: at byte {offset} of `{}`: {fault}",
                    text.escape_debug()
                ),
            );
            return;
        }
    }
}

/// What the two profiles say wrong of one query, if they do: whether a search
/// has the `advanced` form, and whether a rule is `refused` for it.
fn advanced_fault(advanced: bool, refused: bool) -> Option<&'static str> {
    match (advanced, refused) {
        (true, false) => Some("a search in the advanced form is no finding in a rule"),
        (false, true) => Some("a rule refused as advanced is not advanced as a search"),
        _ => None,
    }
}

/// What the lexer's `pieces` of `text` say wrong, if they do: a piece of letters
/// that goes on past a keyword it starts with, or two pieces of one run of
/// letters with no keyword ending where they part.
fn cuts_fault(text: &str, pieces: &[(String, Range<usize>)]) -> Option<String> {
    let uncut = pieces.iter().find_map(|(kind, at)| {
        let piece = text.as_bytes().get(at.clone())?;
        let keyword = KEYWORDS.iter().find(|keyword| {
            piece.len() > keyword.len()
                && piece[..keyword.len()].eq_ignore_ascii_case(keyword.as_bytes())
        })?;
        (kind == "Letters")
            .then(|| format!("letters at byte {} are not cut after `{keyword}`", at.start))
    });
    uncut.or_else(|| {
        pieces.windows(2).find_map(|pair| {
            let [(left, before), (right, after)] = pair else {
                return None;
            };
            if left != "Letters" || right != "Letters" {
                return None;
            }
            let read = &text.as_bytes()[..before.end];
            let keyword = KEYWORDS.iter().any(|keyword| {
                read.len()
                    .checked_sub(keyword.len())
                    .is_some_and(|from| read[from..].eq_ignore_ascii_case(keyword.as_bytes()))
            });
            (!keyword).then(|| {
                format!(
                    "letters are cut at byte {}, where no keyword ends",
                    after.start
                )
            })
        })
    })
}

/// The keyword a clause's node starts with, by the node's kind.
fn clause_keyword(kind: SyntaxKind) -> Option<&'static str> {
    Some(match kind {
        SyntaxKind::SelectClause => "SELECT",
        SyntaxKind::FromClause => "FROM",
        SyntaxKind::WhereClause => "WHERE",
        SyntaxKind::AsClause => "AS",
        SyntaxKind::GroupByClause => "GROUP-BY",
        SyntaxKind::OrderByClause => "ORDER-BY",
        SyntaxKind::LimitClause => "LIMIT",
        _ => return None,
    })
}

/// What the tree of a text that parses says wrong, if it does.
fn tree_fault(root: &SyntaxNode) -> Option<String> {
    root.descendants_with_tokens().find_map(|element| {
        if let Some(token) = element.as_token() {
            return token.text().is_empty().then(|| {
                format!(
                    "an empty `{:?}` token at byte {}",
                    token.kind(),
                    u32::from(token.text_range().start())
                )
            });
        }
        let node = element.as_node()?;
        let keyword = clause_keyword(node.kind())?;
        let first = node.first_token()?;
        (!first.text().eq_ignore_ascii_case(keyword)).then(|| {
            format!(
                "a `{:?}` starts with `{}`, not `{keyword}`",
                node.kind(),
                first.text()
            )
        })
    })
}

/// The word an answer is about, by its form; `None` for a code block, whose
/// name may be another's, and `Err` for an answer of no form hover writes.
fn named(answer: &str) -> Result<Option<&str>, ()> {
    if answer.starts_with("```exabeam\n") {
        // A function's signature names it at its end; a field's or a prefix's
        // block does not.
        return Ok(answer
            .rsplit_once(" · `")
            .and_then(|(_, name)| name.strip_suffix('`')));
    }
    if let Some(rest) = answer.strip_prefix("**") {
        let (word, kind) = rest.split_once("** (`").ok_or(())?;
        let kind = kind.split_once("`)").ok_or(())?.0;
        return ["activity_type", "subject", "outcome"]
            .contains(&kind)
            .then_some(Some(word))
            .ok_or(());
    }
    let rest = answer.strip_prefix('`').ok_or(())?;
    let (word, _) = rest.split_once("`: ").ok_or(())?;
    Ok(Some(word))
}

/// What an answer of hover says wrong, if it does.
fn hover_fault(text: &str, answer: Option<&str>) -> Option<String> {
    let answer = answer?;
    match named(answer) {
        Err(()) => Some(format!(
            "the answer `{}` is of no form hover writes",
            answer.escape_debug()
        )),
        Ok(Some(word)) if !text.to_lowercase().contains(&word.to_lowercase()) => {
            Some(format!("the text has no `{word}` to explain"))
        }
        Ok(_) => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The check fails on each kind of wrong answer and passes the right ones.
    #[test]
    fn hover_is_one_of_its_forms_about_a_word_the_text_has() {
        let text = "SELECT user WHERE subject:\"Email\" AND rgx(\"a\")";
        for answer in [
            "`SELECT`: Search only.",
            "```exabeam\nRGX(\"pattern\")\n```\n\nMatches.\n\n[Guide](x) · `RGX`",
            "```exabeam\nuser\n```\n_string_ · Exabeam Common Information Model\n\nThe user.",
            "**email** (`subject`)\n\nMail.",
        ] {
            assert_eq!(hover_fault(text, Some(answer)), None, "{answer:?}");
        }
        assert_eq!(hover_fault(text, None), None);
        for answer in [
            "xyzzy",
            "`LIMIT`: Search only.",
            "```exabeam\nWLD(\"p\")\n```\n\nMatches.\n\n[Guide](x) · `WLD`",
            "**web** (`subject`)",
            "**email** (`vendor`)",
            "**email",
        ] {
            assert!(hover_fault(text, Some(answer)).is_some(), "{answer:?}");
        }
    }

    /// The two profiles agree on the form of a filter and of a search, and each
    /// way to disagree is a fault.
    #[test]
    fn the_advanced_form_is_the_one_a_rule_refuses() {
        for (text, form) in [("vendor:\"a\"", false), ("SELECT user", true), ("", false)] {
            let advanced = opentide_exabeam::check(text, Profile::Search).advanced;
            assert_eq!(advanced, form, "{text:?}");
            exercise(text, &[]);
        }
        assert_eq!(advanced_fault(true, true), None);
        assert_eq!(advanced_fault(false, false), None);
        assert!(advanced_fault(true, false).is_some());
        assert!(advanced_fault(false, true).is_some());
    }

    /// A run of letters is cut where a keyword ends, in any case, one that
    /// starts in the run before (`GROUP-BY`) included, and nowhere else.
    #[test]
    fn a_run_of_letters_is_cut_only_after_a_keyword() {
        for text in ["ascx", "group-bya", "vendor", "a:b ORder c:d", "é😀as", ""] {
            assert_eq!(
                cuts_fault(text, &opentide_exabeam::debug_lex(text)),
                None,
                "{text:?}"
            );
        }
        let whole = [("Letters".to_owned(), 0..4)];
        assert_eq!(
            cuts_fault("orAb", &whole).as_deref(),
            Some("letters at byte 0 are not cut after `OR`")
        );
        assert_eq!(cuts_fault("abor", &whole), None);
        assert_eq!(cuts_fault("or", &[("Letters".to_owned(), 0..2)]), None);
        assert_eq!(cuts_fault("orAb", &[("Word".to_owned(), 0..4)]), None);
        let cut = |at: usize, kind: &str| [("Letters".to_owned(), 0..at), (kind.to_owned(), at..6)];
        assert_eq!(
            cuts_fault("vendor", &cut(2, "Letters")).as_deref(),
            Some("letters are cut at byte 2, where no keyword ends")
        );
        assert!(cuts_fault("vasndo", &cut(2, "Letters")).is_some());
        assert_eq!(cuts_fault("vasndo", &cut(3, "Letters")), None);
        assert_eq!(cuts_fault("vendor", &cut(2, "Digits")), None);
    }

    /// Every clause of a query's tree starts with its keyword; a node of
    /// another kind over the same text, and an empty token, are faults.
    #[test]
    fn a_clause_starts_with_the_keyword_of_its_kind() {
        let text = "SELECT count(*) AS n, user FROM events WHERE a:b AS t GROUP-BY user \
                    ORDER-BY n LIMIT 5 | foreach user [c:@user] limit 2";
        let root = opentide_exabeam::syntax_tree(text).expect("a query that parses");
        assert_eq!(tree_fault(&root), None);
        let clauses = root
            .descendants()
            .filter(|n| clause_keyword(n.kind()).is_some())
            .count();
        assert_eq!(clauses, 8, "{root:#?}");
        let raw = <opentide_exabeam::Lang as opentide_parse::rowan::Language>::kind_to_raw;
        let tree = |kind: SyntaxKind, tokens: &[(SyntaxKind, &str)]| {
            let mut builder = opentide_parse::rowan::GreenNodeBuilder::new();
            builder.start_node(raw(kind));
            for (kind, text) in tokens {
                builder.token(raw(*kind), text);
            }
            builder.finish_node();
            SyntaxNode::new_root(builder.finish())
        };
        let group = (SyntaxKind::Keyword, "GROUP-BY");
        assert_eq!(tree_fault(&tree(SyntaxKind::GroupByClause, &[group])), None);
        assert_eq!(
            tree_fault(&tree(SyntaxKind::LimitClause, &[group])).as_deref(),
            Some("a `LimitClause` starts with `GROUP-BY`, not `LIMIT`")
        );
        assert_eq!(
            tree_fault(&tree(
                SyntaxKind::GroupByClause,
                &[group, (SyntaxKind::Whitespace, "")]
            ))
            .as_deref(),
            Some("an empty `Whitespace` token at byte 8")
        );
    }

    /// The real hover passes: on a keyword, a field, a function and a value.
    #[test]
    fn the_real_hovers_pass() {
        let text = "SELECT user WHERE activity_type:\"app-login\" AND RGX(user, \"a\")";
        let tokens =
            opentide_analysis::highlight(opentide_analysis::LanguageId::Exabeam, text).tokens;
        assert!(
            opentide_exabeam::hover(text, 1).is_some_and(|a| a.starts_with("`SELECT`")),
            "hover on SELECT"
        );
        exercise(text, &tokens);
    }
}
