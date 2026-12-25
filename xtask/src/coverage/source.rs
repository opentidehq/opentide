//! What a Rust source file holds, as far as line coverage asks: which lines have code of ours,
//! which are test code, and which lines a reason above them excuses (#5255).
//!
//! It reads tokens, not text, so that a string or a comment that looks like code changes nothing.
//! It relies on rustfmt's layout for one thing: a statement or a match arm ends at the end of a
//! line.

use anyhow::{Result, anyhow};
use proc_macro2::{Delimiter, TokenStream, TokenTree};
use std::collections::BTreeSet;
use std::ops::RangeInclusive;
use std::path::{Path, PathBuf};

/// Lines, both ends included, from 1.
pub type Lines = RangeInclusive<u32>;

/// A parsed source file.
pub struct Source {
    tokens: TokenStream,
}

/// What of a file coverage counts.
#[derive(Debug, Default, PartialEq, Eq)]
pub struct Shape {
    /// The lines with code. A line that holds only brackets, `;`, `,` and `?`, or only an
    /// attribute, has none: llvm-cov counts it with whatever ends or expands there, so no test can
    /// be written for it. Neither has the message of an `assert!`, which is made only when the
    /// check fails.
    pub code: BTreeSet<u32>,
    /// The items compiled for tests only.
    pub tests: Vec<Lines>,
    /// The `#[cfg(test)] mod name;` declarations: the name, or the `#[path]` it gives.
    pub test_modules: Vec<TestModule>,
}

/// A module of its own file that only tests compile.
#[derive(Debug, PartialEq, Eq)]
pub enum TestModule {
    /// `mod name;`
    Named(String),
    /// `#[path = "file.rs"] mod name;`
    At(String),
}

impl TestModule {
    /// The file and the folder the module's code is in, declared in `file`.
    pub fn places(&self, file: &Path) -> [PathBuf; 2] {
        let parent = file.parent().unwrap_or_else(|| Path::new(""));
        match self {
            Self::At(path) => {
                let path = parent.join(path);
                let folder = path.with_extension("");
                [path, folder]
            }
            Self::Named(name) => {
                let stem = file.file_stem().unwrap_or_default();
                let folder = if ["lib", "main", "mod"].iter().any(|root| stem == *root) {
                    parent.to_path_buf()
                } else {
                    parent.join(stem)
                };
                [folder.join(format!("{name}.rs")), folder.join(name)]
            }
        }
    }
}

impl Source {
    /// Reads `text`.
    ///
    /// # Errors
    ///
    /// The text is not Rust tokens.
    pub fn parse(text: &str) -> Result<Self> {
        let tokens = text.parse().map_err(|error| anyhow!("not Rust: {error}"))?;
        Ok(Self { tokens })
    }

    /// The lines with code, and the test code.
    pub fn shape(&self) -> Shape {
        let mut shape = Shape::default();
        walk(&self.tokens, &mut shape);
        shape
    }

    /// The statement, match arm or item that starts on the first line of code below `line`; none
    /// when the block `line` is in ends first.
    pub fn below(&self, line: u32) -> Option<Lines> {
        let mut level: Vec<TokenTree> = self.tokens.clone().into_iter().collect();
        loop {
            let at = level.iter().position(|tree| end(tree) > line)?;
            match &level[at] {
                // The line is inside this group, not above it.
                TokenTree::Group(group) if start(&level[at]) <= line => {
                    level = group.stream().into_iter().collect();
                }
                _ => {
                    let first = (at..level.len()).find(|&index| start(&level[index]) > line)?;
                    let first = after_attributes(&level, first);
                    let last = statement_end(&level, first);
                    return Some(start(level.get(first)?)..=end(&level[last]));
                }
            }
        }
    }
}

fn line_number(line: usize) -> u32 {
    u32::try_from(line).unwrap_or(u32::MAX)
}

fn start(tree: &TokenTree) -> u32 {
    line_number(tree.span().start().line)
}

fn end(tree: &TokenTree) -> u32 {
    line_number(tree.span().end().line)
}

fn is_punct(tree: Option<&TokenTree>, wanted: char) -> bool {
    matches!(tree, Some(TokenTree::Punct(punct)) if punct.as_char() == wanted)
}

fn is_brace(tree: &TokenTree) -> bool {
    matches!(tree, TokenTree::Group(group) if group.delimiter() == Delimiter::Brace)
}

/// The end of the attribute that starts at `at` (`#[…]` or `#![…]`): the index after it, and its
/// tokens.
fn attribute(level: &[TokenTree], at: usize) -> Option<(usize, TokenStream)> {
    if !is_punct(level.get(at), '#') {
        return None;
    }
    let bracket = at + 1 + usize::from(is_punct(level.get(at + 1), '!'));
    match level.get(bracket) {
        Some(TokenTree::Group(group)) if group.delimiter() == Delimiter::Bracket => {
            Some((bracket + 1, group.stream()))
        }
        _ => None,
    }
}

fn after_attributes(level: &[TokenTree], mut at: usize) -> usize {
    while let Some((next, _)) = attribute(level, at) {
        at = next;
    }
    at
}

/// Whether an attribute's tokens say that only a test build has the item: `test`, `cfg(test)`,
/// `cfg(all(test, …))`.
fn only_in_tests(attribute: &TokenStream) -> bool {
    let text: String = attribute.to_string().split_whitespace().collect();
    text == "test" || text == "cfg(test)" || text.starts_with("cfg(all(test,")
}

/// The index of the last token of what starts at `first`: an item, a statement, a match arm, a
/// field, or the block's last expression.
fn statement_end(level: &[TokenTree], first: usize) -> usize {
    // The first word that says what this is.
    let kind = level[first.min(level.len())..]
        .iter()
        .take(8)
        .find_map(|tree| match tree {
            TokenTree::Ident(word) => match word.to_string().as_str() {
                "fn" | "impl" | "trait" | "struct" | "enum" | "union" | "mod" => Some(true),
                "use" | "static" | "type" | "let" => Some(false),
                "pub" | "unsafe" | "async" | "extern" | "const" | "default" => None,
                _ => Some(false),
            },
            TokenTree::Group(_) | TokenTree::Literal(_) => None,
            TokenTree::Punct(_) => Some(false),
        });
    let item = kind == Some(true);
    for index in first..level.len() {
        let tree = &level[index];
        if is_punct(Some(tree), ';') || (item && is_brace(tree)) {
            return index;
        }
        // Not the comma of `HashMap<K, V>`, nor the block before an `else`.
        let last_on_line = level
            .get(index + 1)
            .is_none_or(|next| start(next) > end(tree));
        let continued = is_punct(level.get(index + 1), '.') || is_punct(level.get(index + 1), '?');
        if !item && last_on_line && !continued && (is_punct(Some(tree), ',') || is_brace(tree)) {
            return index;
        }
    }
    level.len().saturating_sub(1)
}

/// The name a `mod name;` declares, when `item` is one.
fn declared_module(item: &[TokenTree]) -> Option<String> {
    let [.., TokenTree::Ident(word), TokenTree::Ident(name), last] = item else {
        return None;
    };
    (word == "mod" && is_punct(Some(last), ';')).then(|| name.to_string())
}

/// The file of `#[path = "…"]`.
fn path_attribute(attribute: &TokenStream) -> Option<String> {
    let text = attribute.to_string();
    let value = text.strip_prefix("path")?.trim_start().strip_prefix('=')?;
    Some(value.trim().trim_matches('"').to_owned())
}

/// What an `assert!`, `assert_eq!`, `assert_ne!` or `debug_` one of them at `at` checks: its
/// arguments without the message.
fn assertion(level: &[TokenTree], at: usize) -> Option<TokenStream> {
    let [
        TokenTree::Ident(name),
        bang,
        TokenTree::Group(arguments),
        ..,
    ] = level.get(at..)?
    else {
        return None;
    };
    let name = name.to_string();
    let checked = match name.strip_prefix("debug_").unwrap_or(&name) {
        "assert" => 1,
        "assert_eq" | "assert_ne" => 2,
        _ => return None,
    };
    let mut commas = 0;
    is_punct(Some(bang), '!').then(|| {
        arguments
            .stream()
            .into_iter()
            .take_while(|tree| {
                commas += usize::from(is_punct(Some(tree), ','));
                commas < checked
            })
            .collect()
    })
}

fn walk(stream: &TokenStream, shape: &mut Shape) {
    let level: Vec<TokenTree> = stream.clone().into_iter().collect();
    let mut at = 0;
    while at < level.len() {
        let from = at;
        let mut test = false;
        let mut path = None;
        while let Some((next, tokens)) = attribute(&level, at) {
            // `#![cfg(test)]` is the file's own, and its whole file is then declared so.
            test |= only_in_tests(&tokens);
            path = path.or_else(|| path_attribute(&tokens));
            at = next;
        }
        if at >= level.len() {
            break;
        }
        if test {
            let last = statement_end(&level, at);
            shape.tests.push(start(&level[from])..=end(&level[last]));
            if let Some(name) = declared_module(&level[at..=last]) {
                shape
                    .test_modules
                    .push(path.map_or(TestModule::Named(name), TestModule::At));
            }
            at = last + 1;
            continue;
        }
        if let Some(checked) = assertion(&level, at) {
            shape.code.insert(start(&level[at]));
            walk(&checked, shape);
            at += 3;
            continue;
        }
        let tree = &level[at];
        match tree {
            TokenTree::Group(group) => walk(&group.stream(), shape),
            TokenTree::Punct(punct) if matches!(punct.as_char(), ';' | ',' | '?') => {}
            _ => shape.code.extend(start(tree)..=end(tree)),
        }
        at += 1;
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn shape(text: &str) -> Shape {
        Source::parse(text).unwrap().shape()
    }

    fn below(text: &str, line: u32) -> Option<(u32, u32)> {
        let lines = Source::parse(text).unwrap().below(line)?;
        Some((*lines.start(), *lines.end()))
    }

    #[test]
    fn a_line_of_brackets_or_of_an_attribute_has_no_code() {
        let text = "\
#[derive(Debug)]
#[serde(
    default
)]
struct A;
fn f() -> R {
    g(
        1,
    )?;
    if x {
        h();
    } else {
        let t = \"
        }
        \";
    }
    // a comment
}
";
        let code: Vec<u32> = shape(text).code.into_iter().collect();
        assert_eq!(code, [5, 6, 7, 8, 10, 11, 12, 13, 14, 15]);
    }

    #[test]
    fn a_hash_that_starts_no_attribute_is_code_and_an_attribute_may_stand_alone() {
        let got =
            shape("#![allow(x)]\nmacro_rules! m {\n    ($a:ident) => {\n        #$a\n    };\n}\n");
        assert_eq!(got.code.into_iter().collect::<Vec<_>>(), [2, 3, 4]);
        assert_eq!(shape("#![cfg(test)]\n"), Shape::default());
    }

    #[test]
    fn the_message_of_an_assertion_is_no_code_and_what_it_checks_is() {
        let text = "\
fn f() {
    assert!(
        g(1, 2),
        \"{}\",
        name()
    );
    debug_assert_eq!(
        a,
        b,
        \"why\"
    );
    assert!(x);
    other!(
        a,
        b
    );
}
";
        let code: Vec<u32> = shape(text).code.into_iter().collect();
        assert_eq!(code, [1, 2, 3, 7, 8, 9, 12, 13, 14, 15]);
    }

    #[test]
    fn test_items_are_found_and_code_that_is_not_only_for_tests_is_not() {
        let text = "\
#[cfg(test)]
use a::{b, c};
#[cfg(any(test, feature = \"x\"))]
fn kept() {}
#[cfg(not(test))]
fn also_kept() {}
#[cfg(all(test, unix))]
mod tests {
    fn f() {}
}
impl A {
    #[test]
    fn t<T>(a: T, b: T)
    where
        T: X,
    {
        g();
    }
    fn kept(&self) {}
}
";
        let got = shape(text);
        assert_eq!(got.tests, [1..=2, 7..=10, 12..=18]);
        assert_eq!(got.code.into_iter().collect::<Vec<_>>(), [4, 6, 11, 19]);
        assert!(got.test_modules.is_empty());
    }

    #[test]
    fn a_test_module_of_its_own_file_is_found_beside_its_parent() {
        let got = shape(
            "#[cfg(test)]\nmod tests;\n#[cfg(test)]\n#[path = \"other.rs\"]\npub(crate) mod more;\nmod kept;\n",
        );
        assert_eq!(
            got.test_modules,
            [
                TestModule::Named("tests".into()),
                TestModule::At("other.rs".into())
            ]
        );
        let named = &got.test_modules[0];
        assert_eq!(
            named.places(Path::new("c/src/lib.rs")),
            [
                PathBuf::from("c/src/tests.rs"),
                PathBuf::from("c/src/tests")
            ]
        );
        assert_eq!(
            named.places(Path::new("c/src/kql.rs"))[0],
            Path::new("c/src/kql/tests.rs")
        );
        assert_eq!(
            got.test_modules[1].places(Path::new("c/src/kql.rs")),
            [
                PathBuf::from("c/src/other.rs"),
                PathBuf::from("c/src/other")
            ]
        );
    }

    const BODY: &str = "\
fn f<A, B>(x: A) -> B
where
    A: X,
{
    // 5
    let m: Map<K, V> = g(|a, b| {
        a
    });
    // 9
    match x {
        // 11
        Some(1) | None if y => unreachable!(\"a\"),
        // 13
        Foo { a } => {
            h();
        }
        _ => 1,
    }
    // 19
    if a {
        b();
    } else {
        c();
    }
    // 25
    W { a: 1 }
        .go()
        .on();
    // 29
    last(
        2,
    )
    // 33
}
// 35
#[inline]
fn g() {}
// 38
";

    #[test]
    fn a_reason_stands_above_a_statement_an_arm_an_item_or_the_last_expression() {
        assert_eq!(below(BODY, 0), Some((1, 34)), "an item with a where clause");
        assert_eq!(
            below(BODY, 5),
            Some((6, 8)),
            "a statement with commas in it"
        );
        assert_eq!(below(BODY, 9), Some((10, 18)), "a match");
        assert_eq!(below(BODY, 11), Some((12, 12)), "an arm");
        assert_eq!(below(BODY, 13), Some((14, 16)), "an arm with a block");
        assert_eq!(below(BODY, 19), Some((20, 24)), "an if with its else");
        assert_eq!(below(BODY, 25), Some((26, 28)), "a method chain");
        assert_eq!(below(BODY, 29), Some((30, 32)), "the last expression");
        assert_eq!(below(BODY, 33), None, "the end of a block");
        assert_eq!(
            below(BODY, 35),
            Some((37, 37)),
            "an item below its attribute"
        );
        assert_eq!(below(BODY, 38), None, "the end of the file");
    }

    #[test]
    fn text_that_is_not_rust_is_an_error() {
        assert!(Source::parse("fn f( {").is_err());
    }
}
