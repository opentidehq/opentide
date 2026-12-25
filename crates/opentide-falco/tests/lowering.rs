//! The analysis reads libsinsp's AST off the tree (`debug_lower`, #1612),
//! and libsinsp's refusal where it refuses the text: no second parse. Held
//! to the port of libsinsp's parser, over libs' parser and compiler tests,
//! the corpus and the public Falco rules, each text with every prefix and
//! every one-character deletion and insertion, read as a rule's condition (a
//! tuning's fragment after the tuned rule's) and as a condition of its own,
//! until the port was deleted: the same AST, spans and values included, or
//! the same message and cursor. What they agreed on is recorded, a digest per
//! source of texts (`common::digest`), and in full for the texts libsinsp
//! lexes otherwise than the context-free lexer.

mod common;

use common::{digest, falco_files, testdata, texts_by_source};
use opentide_falco::debug_lower;

/// Whether `check.rs` reads `text` as a tuning's fragment (`leading_bool_op`).
fn is_fragment(text: &str) -> bool {
    let head = text.trim_start_matches(|c: char| c.is_whitespace() || c == '\u{8}');
    ["and", "or"].iter().any(|kw| {
        head.strip_prefix(kw)
            .is_some_and(|rest| rest.starts_with([' ', '\t', '\u{8}', '\n', '\r', '(']))
    })
}

/// What the tree reads of each text, a line each: as a rule's condition and,
/// for a fragment, alone too. And how many it read an AST of.
fn read(texts: &[String]) -> (usize, Vec<String>) {
    let mut ok = 0;
    let mut lines = Vec::with_capacity(texts.len());
    for text in texts {
        // Read alone, only a fragment reads otherwise.
        for plain in [false, true]
            .into_iter()
            .take(1 + usize::from(is_fragment(text)))
        {
            let lowered = debug_lower(text, plain);
            ok += usize::from(lowered.is_ok());
            lines.push(format!("{lowered:?}"));
        }
    }
    (ok, lines)
}

#[test]
fn what_the_tree_reads_is_the_parse() {
    let mut read_off = 0;
    for (source, texts) in texts_by_source() {
        let chunk = texts.len().div_ceil(4);
        let parts: Vec<(usize, Vec<String>)> = std::thread::scope(|s| {
            let runs: Vec<_> = texts.chunks(chunk).map(|c| s.spawn(|| read(c))).collect();
            runs.into_iter().map(|r| r.join().unwrap()).collect()
        });
        read_off += parts.iter().map(|(n, _)| n).sum::<usize>();
        insta::assert_snapshot!(
            format!("lowered_{source}"),
            digest(parts.into_iter().flat_map(|(_, lines)| lines))
        );
    }
    assert!(read_off > 100_000, "{read_off}");
}

#[test]
fn the_tree_reads_every_public_condition() {
    let mut files = Vec::new();
    falco_files(&testdata().join("conformance/external/falco"), &mut files);
    files.retain(|(path, _)| !path.contains(".broken."));
    assert!(files.len() >= 200, "{}", files.len());
    let missed: Vec<&str> = files
        .iter()
        .filter(|(_, text)| debug_lower(text, false).is_err())
        .map(|(path, _)| path.as_str())
        .collect();
    assert!(missed.is_empty(), "{missed:?}");
}

/// Where libsinsp lexes otherwise than the context-free lexer, the tree reads
/// what libsinsp reads: blanks, spaces and backspaces, a tuning's fragment,
/// nesting near the depth limit. Recorded in full.
#[test]
fn the_tree_reads_where_libsinsp_lexes_otherwise() {
    let mut texts: Vec<String> = [
        r#"proc.name contains"x""#,
        "proc.name =anyof (a)",
        "proc.name = anyof(a)",
        "proc.name = some (a)",
        "proc.name = anyof not",
        "proc.name = anyof or_list",
        r#"proc.aname[ 2] = x"#,
        r#"proc.aname["x" ] = x"#,
        "a or(b) and c",
        "a and(b) or c",
        "not(a) and not (b)",
        "proc.pid > 1e5",
        r#"proc.pid > "5""#,
        r#"proc.name = "\q""#,
        "proc.name = a\x0cand b",
        "not\x08(a)",
        "not\x0b(a)",
        "not\x0c a",
        "proc.name = a\x08b and c",
        "proc.name = a\x08 and c",
        "evt.arg[a\x0bb] exists",
        "evt.arg[a\x08b] exists",
        "evt.arg[\x08] exists",
        "proc.aname[2\x0b] = x",
        "and proc.name = a",
        "and proc.name = a or b and c",
        "or a and b or c",
        "and(a) or b",
        "or(a) and b",
        "  and a and b",
    ]
    .map(str::to_owned)
    .to_vec();
    for depth in [12, 13, 19, 20, 24, 25] {
        texts.push(format!("{}a{}", "(".repeat(depth), ")".repeat(depth)));
        texts.push(format!(
            "{}proc.name in (a){}",
            "not(".repeat(depth),
            ")".repeat(depth)
        ));
    }
    let (ok, lines) = read(&texts);
    assert!(ok >= 20, "{ok}");
    let recorded: Vec<String> = texts
        .iter()
        .flat_map(|t| std::iter::repeat_n(t, 1 + usize::from(is_fragment(t))))
        .zip(&lines)
        .map(|(text, line)| format!("{text:?}\n  {line}"))
        .collect();
    insta::assert_snapshot!("lexed_otherwise", recorded.join("\n"));
}

/// A list's first item with an escape libsinsp refuses is dropped: libsinsp
/// catches the failure past the string, and the list is empty (#1612).
#[test]
fn a_first_list_item_libsinsp_drops_is_an_empty_list() {
    for (text, read) in [
        (r#"proc.name in ("\q")"#, "proc.name in ()"),
        (r"proc.name = anyof ('a\x4')", "proc.name = anyof ()"),
    ] {
        let lowered = debug_lower(text, false);
        assert_eq!(
            lowered.map(|e| e.as_string()),
            Ok(read.to_owned()),
            "{text:?}"
        );
    }
}
