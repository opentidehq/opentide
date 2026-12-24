//! YARA (`yara`): the editing requests tied to each other, so a request that
//! answers nothing, or answers for the wrong places, fails the replay (#3602).
//!
//! The target's other checks hold each answer to the text alone (spans in it,
//! edits inside the spans they name), and a `rename` that edits nothing or a
//! `hover` that never answers passes them. These tie the requests together, at
//! each name the text writes, in the direction a working engine never breaks:
//!
//! - `yara_rename`: a rename the engine makes edits exactly the places
//!   `references` names, the definition included, each past its sigil (`$`,
//!   `#`, `@`, `!`), but for a wildcard (`$a*`), which a rename keeps; and each
//!   edit writes the new name. A rename that is refused says why (its message
//!   is what an editor shows).
//! - `yara_hover`: a name `definition` resolves (a string or a rule) has a
//!   hover, and the hover names it.
//!
//! And to what the text itself says, read from `yara-x-parser`'s tree (the
//! engine reads the text by other ways: its own scans, its own atom scores):
//!
//! - `yara_member`: a member of a module chain written `m.a[i].b`, with no
//!   blank in it, whose path the engine's catalogue has, hovers as that member
//!   (`m.a[i].b`), at each of its names.
//! - `yara_complete`: after the `$` of a string defined on a line of its own
//!   (`$name =`), completion offers `$name`: what a half-written condition
//!   completes from.
//! - `yara_slow`: a text string with two different ASCII letters side by side
//!   is never slow: libyara's atom quality gives each letter 18 and each byte
//!   seen once 2, so such a two-byte atom scores 40, over the warning's 38.
//! - `yara_parens`: a finding about a condition's expression never cuts a pair
//!   of its parentheses: one in parentheses is shown with them.
//! - `yara_eof`: a syntax error is never placed in the blanks and comments
//!   after the last token: the end of a text that stops too early is the end
//!   of its last token.
//! - `yara_symbol`: a string defined alone on its line has that line, trimmed,
//!   as its document symbol's detail.

use std::collections::HashMap;

use opentide_analysis::HighlightToken;
use opentide_core::{Diagnostic, LineIndex, Severity, codes};
use opentide_yara::assist::{self, Span, Symbol, SymbolKind};
use yara_x_parser::ast::dfs::{DFSEvent, DFSIter};
use yara_x_parser::ast::{AST, Expr, Ident, Pattern, WithSpan};
use yara_x_parser::cst::{CST, Event, SyntaxKind};

use crate::known;

/// How many names of a text the checks are asked at: the first ones, each a
/// parse of the text for every request.
const NAMES: usize = 24;

/// The new name a rename is asked for: a string identifier no file the targets
/// read defines.
const NEW_NAME: &str = "renamed_by_fuzz";

/// The checks of the module's header, at the first [`NAMES`] names of `text`
/// (the tokens that start with a letter, `_` or a sigil), and over its tree.
pub fn exercise(text: &str, diagnostics: &[Diagnostic], tokens: &[HighlightToken]) {
    if let Some((code, fault)) = tree_fault(text, diagnostics) {
        known::fail(code, &format!("{code}: {fault}: `{}`", text.escape_debug()));
        return;
    }
    for offset in name_offsets(text, tokens) {
        let renamed = assist::rename(text, offset, NEW_NAME);
        let fault = match &renamed {
            Ok(edits) => rename_fault(text, edits, &assist::references(text, offset, true)),
            Err(why) => refusal_fault(&why.to_string()),
        };
        if let Some(fault) = fault {
            known::fail(
                "yara_rename",
                &format!(
                    "yara_rename: at {offset}: {fault}: `{}`",
                    text.escape_debug()
                ),
            );
            return;
        }
        // A hover inside a character answers nothing, by design.
        let defined = text
            .is_char_boundary(offset)
            .then(|| assist::definition(text, offset))
            .flatten()
            .and_then(|(start, end)| text.get(start..end));
        if let Some(defined) = defined
            && let Some(fault) = hover_fault(defined, assist::hover(text, offset).as_deref())
        {
            known::fail(
                "yara_hover",
                &format!(
                    "yara_hover: at {offset}: {fault}: `{}`",
                    text.escape_debug()
                ),
            );
            return;
        }
    }
}

/// An offset inside each of the first [`NAMES`] tokens that may be a name: one
/// byte past its start, where a sigil's name or a word's second byte is (the
/// end of a one-byte word: still the word).
fn name_offsets(text: &str, tokens: &[HighlightToken]) -> Vec<usize> {
    tokens
        .iter()
        .filter(|t| {
            text.get(t.span.start..t.span.end)
                .and_then(|s| s.chars().next())
                .is_some_and(|c| {
                    c.is_ascii_alphabetic() || matches!(c, '_' | '$' | '#' | '@' | '!')
                })
        })
        .take(NAMES)
        .map(|t| t.span.start + 1)
        .collect()
}

/// What is wrong with a refused rename's message: it says nothing.
fn refusal_fault(message: &str) -> Option<String> {
    message
        .is_empty()
        .then(|| "a refused rename says nothing".to_owned())
}

/// What is wrong with the `edits` of a rename to [`NEW_NAME`], against the
/// `references` (definition included) of the name renamed.
fn rename_fault(text: &str, edits: &[(Span, String)], references: &[Span]) -> Option<String> {
    let mut want: Vec<Span> = references
        .iter()
        .filter(|&&(start, end)| !text.get(start..end).is_some_and(|s| s.ends_with('*')))
        .map(|&(start, end)| (start + 1, end))
        .collect();
    want.sort_unstable();
    let mut got: Vec<Span> = edits.iter().map(|(span, _)| *span).collect();
    got.sort_unstable();
    if got != want {
        return Some(format!(
            "the rename edits {got:?}, the references past their sigils are {want:?}"
        ));
    }
    edits
        .iter()
        .find(|(_, with)| with != NEW_NAME)
        .map(|(span, with)| format!("the edit at {span:?} writes {with:?}, not {NEW_NAME:?}"))
}

/// What is wrong with the `hover` of a name whose definition is the text
/// `defined` (`$a`, or a rule's name).
fn hover_fault(defined: &str, hover: Option<&str>) -> Option<String> {
    let name = defined.trim_start_matches(['$', '#', '@', '!']);
    if name.is_empty() {
        return None;
    }
    match hover {
        None => Some(format!("`{defined}` has a definition and no hover")),
        Some(hover) if !hover.contains(name) => Some(format!(
            "the hover of `{defined}` does not name it: {hover:?}"
        )),
        Some(_) => None,
    }
}

/// The first fault of the checks over the tree of `text`, with its code.
fn tree_fault(text: &str, diagnostics: &[Diagnostic]) -> Option<(&'static str, String)> {
    let lines = LineIndex::new(text);
    if let Some(fault) = eof_fault(text, &lines, diagnostics) {
        return Some(("yara_eof", fault));
    }
    let ast = AST::from(text);
    if let Some(fault) = symbol_fault(text, &assist::symbols(text), &definition_ends(&ast)) {
        return Some(("yara_symbol", fault));
    }
    let pairs = paren_pairs(text);
    let labels = |at: usize| -> Vec<String> {
        assist::completions(text, at)
            .into_iter()
            .map(|item| item.label)
            .collect()
    };
    for rule in ast.rules() {
        for pattern in rule.patterns.iter().flatten() {
            if let Some(fault) = slow_fault(&lines, pattern, diagnostics) {
                return Some(("yara_slow", fault));
            }
            if let Some(fault) =
                complete_fault(text, rule.identifier.span().start(), pattern, &labels)
            {
                return Some(("yara_complete", fault));
            }
        }
        // The tree's span of a condition leaves out parentheses around its
        // first operand: the condition is read from its keyword.
        let condition = rule.condition.span();
        let from = text
            .get(..condition.start())
            .and_then(|head| head.rfind("condition"))
            .unwrap_or(condition.start());
        if let Some(fault) = cut_fault(&lines, (from, condition.end()), &pairs, diagnostics) {
            return Some(("yara_parens", fault));
        }
        for event in DFSIter::new(&rule.condition) {
            if let DFSEvent::Enter(expr @ Expr::FieldAccess(_)) = event
                && let Some(fault) = member_fault(text, expr, &|at| assist::hover(text, at))
            {
                return Some(("yara_member", fault));
            }
        }
    }
    None
}

/// The line of `text` around `offset`, trimmed.
fn trimmed_line(text: &str, offset: usize) -> Option<&str> {
    let (before, after) = text.split_at_checked(offset)?;
    let start = before.rfind('\n').map_or(0, |at| at + 1);
    let end = after.find('\n').map_or(text.len(), |at| offset + at);
    text.get(start..end).map(str::trim)
}

/// Where each string definition of `ast` ends, by where it starts.
fn definition_ends(ast: &AST<'_>) -> HashMap<usize, usize> {
    ast.rules()
        .flat_map(|rule| rule.patterns.iter().flatten())
        .map(|p| (p.identifier().span().start(), p.span().end()))
        .collect()
}

/// One of the first [`NAMES`] strings of `symbols` whose detail is not its
/// definition as an outline shows it, trimmed: its line, when no other string
/// starts there, else its own part of it, up to where it ends (`ends`, by
/// where it starts).
fn symbol_fault(text: &str, symbols: &[Symbol], ends: &HashMap<usize, usize>) -> Option<String> {
    let strings: Vec<&Symbol> = symbols
        .iter()
        .filter(|s| s.kind == SymbolKind::String)
        .collect();
    let same_line = |a: &Symbol, b: Option<&&Symbol>| {
        b.is_some_and(|b| {
            text.get(a.span.0..b.span.0)
                .is_some_and(|between| !between.contains('\n'))
        })
    };
    for (i, string) in strings.iter().enumerate().take(NAMES) {
        let shared = same_line(string, strings.get(i + 1))
            || i.checked_sub(1)
                .and_then(|before| strings.get(before))
                .is_some_and(|before| same_line(before, Some(string)));
        let want = if shared {
            ends.get(&string.span.0)
                .and_then(|&end| text.get(string.span.0..end))
                .map(str::trim)
        } else {
            trimmed_line(text, string.span.0)
        };
        if want.is_some() && string.detail.as_deref() != want {
            return Some(format!(
                "the detail of `{}` is {:?}, its definition {want:?}",
                string.name, string.detail
            ));
        }
    }
    None
}

/// Every `(`..`)` pair of `text`'s tokens (`yara-x-parser`'s), as the offsets
/// of the two: a parenthesis in a string, a regexp or a comment is no token.
fn paren_pairs(text: &str) -> Vec<(usize, usize)> {
    let mut open = Vec::new();
    let mut pairs = Vec::new();
    for event in CST::from(text).iter() {
        if let Event::Token { kind, span } = event {
            match kind {
                SyntaxKind::L_PAREN => open.push(span.start()),
                SyntaxKind::R_PAREN => {
                    if let Some(at) = open.pop() {
                        pairs.push((at, span.start()));
                    }
                }
                _ => {}
            }
        }
    }
    pairs
}

/// A finding in the condition `condition` (other than a syntax error) whose
/// range cuts a pair of parentheses of it: holds one of the two and not the
/// other. A finding is about an expression, and an expression in parentheses
/// is shown with them (`(1) + 1`, not `1) + 1`).
fn cut_fault(
    lines: &LineIndex,
    condition: (usize, usize),
    pairs: &[(usize, usize)],
    diagnostics: &[Diagnostic],
) -> Option<String> {
    let inside = |at: usize| condition.0 <= at && at < condition.1;
    for d in diagnostics {
        if d.message.starts_with("YARA syntax error") {
            continue;
        }
        let (start, end) = (lines.offset(d.range.start), lines.offset(d.range.end));
        if !(inside(start) && end <= condition.1) {
            continue;
        }
        let holds = |at: usize| start <= at && at < end;
        if let Some((open, close)) = pairs
            .iter()
            .find(|&&(open, close)| inside(open) && inside(close) && holds(open) != holds(close))
        {
            return Some(format!(
                "the finding {:?} at {start}..{end} cuts the parentheses at {open} and {close}",
                d.message
            ));
        }
    }
    None
}

/// A syntax error placed past the end of the last token of `text` that is
/// not a blank or a comment.
fn eof_fault(text: &str, lines: &LineIndex, diagnostics: &[Diagnostic]) -> Option<String> {
    let last = CST::from(text)
        .iter()
        .filter_map(|event| match event {
            Event::Token { kind, span }
                if !matches!(
                    kind,
                    SyntaxKind::WHITESPACE | SyntaxKind::NEWLINE | SyntaxKind::COMMENT
                ) =>
            {
                Some(span.end())
            }
            _ => None,
        })
        .max()
        .unwrap_or(0);
    diagnostics
        .iter()
        .filter(|d| d.severity == Severity::Error && d.message.starts_with("YARA syntax error"))
        .find(|d| lines.offset(d.range.start) > last)
        .map(|d| {
            format!(
                "the syntax error {:?} starts at {}, past the last token's end {last}",
                d.message,
                lines.offset(d.range.start)
            )
        })
}

/// Whether a run of bytes has two different ASCII letters side by side.
fn has_letter_pair(bytes: &[u8]) -> bool {
    bytes
        .windows(2)
        .any(|w| w[0] != w[1] && w[0].is_ascii_alphabetic() && w[1].is_ascii_alphabetic())
}

/// A `yara_slow_pattern` warning on a text string (no `base64`, whose atoms
/// are its encoding's) that has two different letters side by side.
fn slow_fault(
    lines: &LineIndex,
    pattern: &Pattern<'_>,
    diagnostics: &[Diagnostic],
) -> Option<String> {
    let Pattern::Text(text) = pattern else {
        return None;
    };
    let modifiers = pattern.modifiers();
    if modifiers.base64().is_some()
        || modifiers.base64wide().is_some()
        || !has_letter_pair(text.text.value.as_ref())
    {
        return None;
    }
    let at = text.identifier.span();
    let range = lines.range(opentide_core::ByteSpan::new(at.start(), at.end()));
    diagnostics
        .iter()
        .any(|d| d.code == codes::YARA_SLOW_PATTERN && d.range == range)
        .then(|| {
            format!(
                "`{}` = {} is called slow, and it has two letters side by side",
                text.identifier.name, text.text.literal
            )
        })
}

/// After the `$` of the definition of a named string on a line of its own
/// (blanks, then `$name`, blanks, `=`), in a rule whose `rule ` keyword is the
/// last before it, completion leaves `$name` out.
fn complete_fault(
    text: &str,
    rule_name_at: usize,
    pattern: &Pattern<'_>,
    complete: &dyn Fn(usize) -> Vec<String>,
) -> Option<String> {
    let ident = pattern.identifier();
    let (start, end) = (ident.span().start(), ident.span().end());
    if ident.name.len() < 2 {
        return None;
    }
    let head = text.get(..start)?;
    let keyword = head.rfind("rule ")?;
    let line_start = head.rfind('\n').map_or(0, |at| at + 1);
    let alone = text.get(keyword + 5..rule_name_at)?.trim().is_empty()
        && head.get(line_start..)?.trim().is_empty()
        && text
            .get(end..)?
            .trim_start_matches([' ', '\t'])
            .starts_with('=');
    if !alone {
        return None;
    }
    let offered = complete(start + 1);
    (!offered.iter().any(|label| label == ident.name)).then(|| {
        format!(
            "completion after `$` of `{}` offers {offered:?}",
            ident.name
        )
    })
}

/// The names of the chain `expr` (`m.a[i].b`, which the tree holds as
/// accesses and lookups nested in each other), each with whether an index
/// follows it; `None` for a chain with a call or another expression in it.
fn chain_names<'e>(expr: &'e Expr<'e>) -> Option<Vec<(&'e Ident<'e>, bool)>> {
    match expr {
        Expr::Ident(ident) => Some(vec![(ident, false)]),
        Expr::FieldAccess(access) => {
            let mut names = Vec::new();
            for operand in &access.operands {
                names.extend(chain_names(operand)?);
            }
            Some(names)
        }
        Expr::Lookup(lookup) => {
            let mut names = chain_names(&lookup.primary)?;
            names.last_mut()?.1 = true;
            Some(names)
        }
        _ => None,
    }
}

/// A member of the chain `expr` (`m.a[i].b`) that the catalogue has and that
/// does not hover as itself.
fn member_fault(
    text: &str,
    expr: &Expr<'_>,
    hover: &dyn Fn(usize) -> Option<String>,
) -> Option<String> {
    let catalog = opentide_yara::catalog::Catalog::cached();
    let names = chain_names(expr)?;
    let ((module, _), rest) = names.split_first()?;
    if !catalog.known_modules.contains(module.name) {
        return None;
    }
    let begin = module.span().start();
    // Read as an editor's scan of the text would: from a byte no chain holds.
    let before = begin.checked_sub(1).and_then(|at| text.as_bytes().get(at));
    if before.is_some_and(|&b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'.' | b']')) {
        return None;
    }
    let mut path = String::new();
    for (ident, indexed) in rest {
        let (start, end) = (ident.span().start(), ident.span().end());
        if !plain_chain(text.get(begin..end)?) {
            return None;
        }
        let here = if path.is_empty() {
            ident.name.to_owned()
        } else {
            format!("{path}.{}", ident.name)
        };
        if catalog.member(module.name, &here).is_some() {
            let shown = format!("{}.{}", module.name, here.replace("[]", "[i]"));
            let hover = hover(start);
            if !hover.as_deref().is_some_and(|h| h.contains(&shown)) {
                return Some(format!("`{shown}` hovers as {hover:?}"));
            }
        }
        path = if *indexed { format!("{here}[]") } else { here };
    }
    None
}

/// Whether a chain's text is written without a blank, a comment or a quote
/// outside its brackets, and without a quote or a slash in them: the text an
/// editor's backward scan reads as the chain.
fn plain_chain(chain: &str) -> bool {
    let mut depth = 0usize;
    for c in chain.chars() {
        match c {
            '[' => depth += 1,
            ']' => match depth.checked_sub(1) {
                Some(d) => depth = d,
                None => return false,
            },
            '"' | '/' | '\'' => return false,
            c if depth == 0 && !(c.is_ascii_alphanumeric() || matches!(c, '_' | '.')) => {
                return false;
            }
            _ => {}
        }
    }
    true
}

#[cfg(test)]
mod tests {
    use super::*;

    const RULE: &str = "rule a { strings: $x = \"abc\" $y = \"def\" condition: $x and #x > 1 and any of ($y*) }\nrule b { condition: a }";

    /// The real requests agree at every name of a file with strings, counts,
    /// a wildcard and a rule reference.
    #[test]
    fn the_engine_s_requests_agree_with_each_other() {
        let tokens = opentide_analysis::highlight(opentide_analysis::LanguageId::Yara, RULE).tokens;
        let offsets = name_offsets(RULE, &tokens);
        assert!(offsets.len() >= 8, "{offsets:?}");
        let mut renamed = 0;
        for offset in offsets {
            if let Ok(edits) = assist::rename(RULE, offset, NEW_NAME) {
                renamed += 1;
                assert_eq!(
                    rename_fault(RULE, &edits, &assist::references(RULE, offset, true)),
                    None,
                    "at {offset}"
                );
            }
        }
        assert!(renamed >= 3, "{renamed}");
        let found = opentide_analysis::engines::engine(opentide_analysis::LanguageId::Yara)
            .unwrap()
            .analyze_for(RULE, &opentide_highlight::Setting::default());
        assert_eq!(tree_fault(RULE, &found.diagnostics), None);
        exercise(RULE, &found.diagnostics, &tokens);
    }

    /// A file with module chains (an index, a chain in an index), strings on
    /// lines of their own and one cut short passes every check of the tree on
    /// the real engine, and each check has something to hold there.
    #[test]
    fn the_engine_s_answers_are_what_the_tree_says() {
        let texts = [
            MEMBERS,
            "rule a {\n  strings:\n    $s0 = \"cmd.exe\"\n    $s1 = \"ab\" nocase\n  condition:\n    any of them\n}\n",
            "rule a {\n  condition:\n    true and   \n  // c\n",
        ];
        for text in texts {
            let found = opentide_analysis::engines::engine(opentide_analysis::LanguageId::Yara)
                .unwrap()
                .analyze_for(text, &opentide_highlight::Setting::default());
            assert_eq!(tree_fault(text, &found.diagnostics), None, "{text}");
        }
        // The cut-short file's error is at the end of `and`, not past the blanks.
        let cut = texts[2];
        let found = opentide_analysis::engines::engine(opentide_analysis::LanguageId::Yara)
            .unwrap()
            .analyze_for(cut, &opentide_highlight::Setting::default());
        assert!(
            found
                .diagnostics
                .iter()
                .any(|d| d.message.starts_with("YARA syntax error")),
            "{:?}",
            found.diagnostics
        );
    }

    const MEMBERS: &str = "import \"pe\"\nrule a {\n  condition:\n    pe.number_of_sections > 1 and pe.sections[pe.number_of_sections - 1].name == \"x\"\n}\n";

    /// A member that hovers as another, or not at all, is reported at each
    /// name of its chain the catalogue has; a chain with a blank or a call is
    /// not held.
    #[test]
    fn a_member_that_does_not_hover_as_itself_is_reported() {
        let ast = AST::from(MEMBERS);
        let rule = ast.rules().next().unwrap();
        let mut chains = Vec::new();
        for event in DFSIter::new(&rule.condition) {
            if let DFSEvent::Enter(expr @ Expr::FieldAccess(_)) = event {
                chains.push(expr);
            }
        }
        assert!(chains.len() >= 3, "two chains and the one in the index");
        let real = |at: usize| assist::hover(MEMBERS, at);
        for chain in &chains {
            assert_eq!(member_fault(MEMBERS, chain, &real), None);
        }
        let none = |_: usize| None;
        let faults: Vec<String> = chains
            .iter()
            .filter_map(|c| member_fault(MEMBERS, c, &none))
            .collect();
        assert_eq!(faults.len(), chains.len(), "{faults:?}");
        let name_at = MEMBERS.find(".name").unwrap() + 1;
        let all_but_name = |at: usize| (at != name_at).then(|| real(at)).flatten();
        assert!(
            chains
                .iter()
                .filter_map(|c| member_fault(MEMBERS, c, &all_but_name))
                .any(|f| f.contains("`pe.sections[i].name`"))
        );
        let other = |_: usize| Some("pe.sections".to_owned());
        assert!(chains.iter().any(|c| {
            member_fault(MEMBERS, c, &other).is_some_and(|f| f.contains("pe.number_of_sections"))
        }));
        assert!(plain_chain("pe.sections[pe.number_of_sections - 1].name"));
        assert!(!plain_chain("pe . sections"));
        assert!(!plain_chain("pe.version_info[\"a\"]"));
        assert!(!plain_chain("pe.a]"));
    }

    /// A string defined on a line of its own that completion leaves out is
    /// reported; one on the `strings:` line is not held.
    #[test]
    fn a_completion_that_leaves_a_string_out_is_reported() {
        let text =
            "rule a {\n  strings: $x = \"q\"\n    $s0 = \"cmd\"\n  condition:\n    $s0 and $x\n}\n";
        let ast = AST::from(text);
        let rule = ast.rules().next().unwrap();
        let at = rule.identifier.span().start();
        let patterns: Vec<&Pattern<'_>> = rule.patterns.iter().flatten().collect();
        let nothing = |_: usize| Vec::new();
        let real = |offset: usize| {
            assist::completions(text, offset)
                .into_iter()
                .map(|i| i.label)
                .collect::<Vec<_>>()
        };
        assert_eq!(
            complete_fault(text, at, patterns[0], &nothing),
            None,
            "not alone"
        );
        assert!(complete_fault(text, at, patterns[1], &nothing).is_some());
        assert_eq!(complete_fault(text, at, patterns[1], &real), None);
    }

    /// A finding that cuts a pair of the condition's parentheses is reported;
    /// one that holds both, or neither, and a syntax error, are not; and a
    /// parenthesis in a string is no token.
    #[test]
    fn a_finding_that_cuts_parentheses_is_reported() {
        let text = "rule a { condition: (1) + 1 and \")\" == \"(\" }";
        let pairs = paren_pairs(text);
        let open = text.find('(').unwrap();
        assert_eq!(pairs, [(open, open + 2)], "the quoted ones are no tokens");
        let lines = LineIndex::new(text);
        let condition = (text.find("condition").unwrap(), text.len() - 2);
        let at = |start: usize, end: usize, message: &str| {
            Diagnostic::warning(
                codes::YARA_SUSPICIOUS_EXPRESSION,
                message,
                lines.range(opentide_core::ByteSpan::new(start, end)),
            )
        };
        let whole = at(open, open + 7, "m");
        assert_eq!(cut_fault(&lines, condition, &pairs, &[whole]), None);
        let inner = at(open + 1, open + 2, "m");
        assert_eq!(cut_fault(&lines, condition, &pairs, &[inner]), None);
        let cut = at(open + 1, open + 7, "m");
        assert!(cut_fault(&lines, condition, &pairs, &[cut]).is_some());
        let cut_left = at(open, open + 1, "m");
        assert!(cut_fault(&lines, condition, &pairs, &[cut_left]).is_some());
        let syntax = at(open + 1, open + 7, "YARA syntax error: x");
        assert_eq!(cut_fault(&lines, condition, &pairs, &[syntax]), None);
        // Outside the condition: not held.
        assert_eq!(
            cut_fault(&lines, (0, open), &pairs, &[at(open + 1, open + 7, "m")]),
            None
        );
    }

    /// A slow warning on a text string with a letter pair, and a syntax error
    /// past the last token, are reported; a string of one letter repeated, or
    /// with `base64`, may be slow.
    #[test]
    fn a_slow_letter_pair_and_an_error_past_the_end_are_reported() {
        let text = "rule a {\n  strings:\n    $s0 = \"ab\"\n    $s1 = \"aa\"\n    $s2 = \"ab\" base64\n  condition:\n    any of them\n}\n";
        let lines = LineIndex::new(text);
        let ast = AST::from(text);
        let rule = ast.rules().next().unwrap();
        let patterns: Vec<&Pattern<'_>> = rule.patterns.iter().flatten().collect();
        let slow_at = |p: &Pattern<'_>| {
            let s = p.identifier().span();
            Diagnostic::warning(
                codes::YARA_SLOW_PATTERN,
                "slow",
                lines.range(opentide_core::ByteSpan::new(s.start(), s.end())),
            )
        };
        assert!(slow_fault(&lines, patterns[0], &[slow_at(patterns[0])]).is_some());
        assert_eq!(
            slow_fault(&lines, patterns[0], &[slow_at(patterns[1])]),
            None
        );
        assert_eq!(
            slow_fault(&lines, patterns[1], &[slow_at(patterns[1])]),
            None
        );
        assert_eq!(
            slow_fault(&lines, patterns[2], &[slow_at(patterns[2])]),
            None
        );
        assert!(has_letter_pair(b"x.ab") && !has_letter_pair(b"aa1b") && !has_letter_pair(b""));

        let cut = "rule a { condition: true and \n// c\n";
        let lines = LineIndex::new(cut);
        let at = |offset: usize| lines.range(opentide_core::ByteSpan::new(offset, offset));
        let error =
            |offset| Diagnostic::error(codes::YARA_PARSE_ERROR, "YARA syntax error: x", at(offset));
        let and_end = cut.find("and").unwrap() + 3;
        assert_eq!(eof_fault(cut, &lines, &[error(and_end)]), None);
        assert!(eof_fault(cut, &lines, &[error(cut.len())]).is_some());
        let other = Diagnostic::error(codes::YARA_PARSE_ERROR, "other", at(cut.len()));
        assert_eq!(eof_fault(cut, &lines, &[other]), None);
    }

    /// The rename check fails on edits that leave a reference out, edit one
    /// it does not name, edit nothing, or write another name; a wildcard and
    /// a sigil are left alone.
    #[test]
    fn a_rename_that_is_not_its_references_is_reported() {
        let text = RULE;
        let (x, count) = (text.find("$x").unwrap(), text.find("#x").unwrap());
        let refs = [(x, x + 2), (count, count + 2)];
        let edit = |s: usize, e: usize| ((s, e), NEW_NAME.to_owned());
        let right = [edit(count + 1, count + 2), edit(x + 1, x + 2)];
        assert_eq!(rename_fault(text, &right, &refs), None);
        assert!(
            rename_fault(text, &right[1..], &refs).is_some(),
            "one left out"
        );
        assert!(rename_fault(text, &[], &refs).is_some(), "nothing edited");
        assert!(
            rename_fault(text, &[edit(x, x + 2), edit(count, count + 2)], &refs).is_some(),
            "the sigils edited"
        );
        let more = [right[0].clone(), right[1].clone(), edit(30, 31)];
        assert!(rename_fault(text, &more, &refs).is_some(), "one more");
        let other = [
            right[1].clone(),
            ((count + 1, count + 2), "other".to_owned()),
        ];
        assert!(rename_fault(text, &other, &refs).unwrap().contains("other"));
        // A wildcard reference is no edit.
        let wildcard = text.find("$y*").unwrap();
        let with_wildcard = [refs[0], refs[1], (wildcard, wildcard + 3)];
        assert_eq!(rename_fault(text, &right, &with_wildcard), None);
        assert_eq!(
            refusal_fault(""),
            Some("a refused rename says nothing".to_owned())
        );
        assert_eq!(refusal_fault("why"), None);
    }

    /// The symbol check fails on a string alone on its line whose detail is
    /// missing, another line or more than its line, and on one of two strings
    /// on a line whose detail is not its own definition; the engine's own
    /// symbols pass it.
    #[test]
    fn a_string_symbol_that_does_not_show_its_line_is_reported() {
        let text = "rule a {\n  strings:\n    $x = \"abc\" wide\n    $y = \"d\" $z = \"e\"\n  condition:\n    any of them\n}\n";
        let real = assist::symbols(text);
        let ends = definition_ends(&AST::from(text));
        assert_eq!(symbol_fault(text, &real, &ends), None);
        let with = |name: &str, detail: Option<&str>| {
            let mut symbols = real.clone();
            let symbol = symbols.iter_mut().find(|s| s.name == name).unwrap();
            symbol.detail = detail.map(str::to_owned);
            symbol_fault(text, &symbols, &ends)
        };
        assert_eq!(with("$x", Some("$x = \"abc\" wide")), None);
        assert!(with("$x", None).unwrap().contains("`$x` is None"));
        assert!(with("$x", Some("strings:")).is_some());
        assert!(with("$x", Some("$x = \"abc\" wide\n    $y")).is_some());
        assert_eq!(with("$y", Some("$y = \"d\"")), None, "up to its end");
        assert!(with("$y", Some("$y = \"d\" $z = \"e\"")).is_some());
        assert!(with("$z", Some("$y = \"d\" $z = \"e\"")).is_some());
        assert!(with("$z", None).is_some());
        assert_eq!(with("a", None), None, "a rule");
        assert_eq!(trimmed_line(text, 0), Some("rule a {"));
        assert_eq!(trimmed_line("a\n b", 3), Some("b"), "no line end");
    }

    /// The hover check fails on no hover and on one that does not name the
    /// definition, sigil or not.
    #[test]
    fn a_hover_that_does_not_name_its_definition_is_reported() {
        assert_eq!(hover_fault("$x", Some("the string `$x` in rule `a`")), None);
        assert_eq!(hover_fault("a", Some("rule a")), None);
        assert!(hover_fault("$x", None).is_some());
        assert!(hover_fault("$x", Some("the string `$y`")).is_some());
        assert!(hover_fault("a", Some("")).is_some());
        // An anonymous string has no name to show.
        assert_eq!(hover_fault("$", None), None);
    }
}
