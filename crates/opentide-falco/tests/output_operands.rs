//! An output's `%` token is the field or transformer libsinsp's formatter
//! reads at its start (`parse_field_or_transformer`, partially), shrunk from
//! the end until one compiles. The analysis reads it off the tree (#1612):
//! held here to libsinsp's parser, the AST and the bytes read, over every
//! prefix of the texts of the verdict tests from each of their fields and
//! transformers, and over output tokens written for it.

mod common;

use common::all_texts;
use opentide_falco::{debug_operand, parser::Parser};

/// libsinsp's reading of the operand at the start of `text`.
fn libsinsp(text: &str) -> Option<(opentide_falco::parser::Expr, usize)> {
    let mut p = Parser::new(text);
    p.parse_field_or_transformer().ok().map(|e| (e, p.pos()))
}

/// The texts an output token's operand may start: each text from each place
/// a field or a transformer starts, and its prefixes from there.
fn starts(texts: &[String]) -> Vec<String> {
    let mut out = Vec::new();
    for text in texts {
        let mut before: Option<char> = None;
        for (i, c) in text.char_indices() {
            if c.is_ascii_alphabetic()
                && !before.is_some_and(|b| b.is_ascii_alphanumeric() || b == '_' || b == '.')
                && let Some(rest) = text.get(i..)
            {
                let start: String = rest
                    .chars()
                    .take_while(|c| !matches!(c, '\n' | '%'))
                    .take(40)
                    .collect();
                out.push(start);
            }
            before = Some(c);
        }
    }
    out
}

#[test]
fn the_tree_reads_the_operand_libsinsp_reads() {
    let texts: Vec<String> = all_texts().into_iter().step_by(229).collect();
    let mut cases = starts(&texts);
    cases.extend(
        [
            "proc.name",
            "proc.name]",
            "proc.aname[2] and more",
            "evt.arg[ x]",
            "evt.arg[x",
            "tolower(proc.name)",
            "tolower( proc.name )[1] rest",
            "join(\",\", (proc.name, fd.name))",
            "getopt(proc.args, \"t:\")[t]",
            "val(proc.name)",
            " proc.name",
            "proc.",
            "tolower(proc.name",
            "b64(\"\\q\")",
            "container.info",
            "proc.name\u{8}",
        ]
        .map(str::to_owned),
    );
    let mut read = 0;
    let mut wrong = Vec::new();
    for case in &cases {
        // The formatter's shrinking reads every prefix.
        let mut size = case.len();
        while size > 0 {
            if let Some(head) = case.get(..size) {
                let (tree, libs) = (debug_operand(head), libsinsp(head));
                read += usize::from(tree.is_some());
                if tree != libs {
                    wrong.push(format!("{head:?}\n  tree: {tree:?}\n  libs: {libs:?}"));
                }
            }
            size -= 1;
        }
    }
    assert!(
        wrong.is_empty(),
        "{} of {read}:\n{}",
        wrong.len(),
        wrong[..wrong.len().min(10)].join("\n")
    );
    assert!(read > 5_000, "{read}");
}
