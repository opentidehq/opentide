//! What a Rust source file holds, as far as line coverage asks: which lines have code of ours,
//! which are test code, and which lines a reason above them excuses (#5255).
//!
//! It reads tokens, not text, so that a string or a comment that looks like code changes nothing.
//! It relies on rustfmt's layout for one thing: a statement or a match arm ends at the end of a
//! line.

use anyhow::{Result, anyhow};
use proc_macro2::{Delimiter, Group, TokenStream, TokenTree};
use std::collections::BTreeSet;
use std::ops::RangeInclusive;
use std::path::{Component, Path, PathBuf};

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
    /// The `mod name;` declarations.
    pub modules: Vec<Module>,
    /// Whether a function with a body is compiled whatever the configuration, one that a macro
    /// takes aside: a build that has the file then has lines to count.
    pub functions: bool,
}

/// `mod name;`: a module of its own file.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Module {
    /// Its name.
    pub name: String,
    /// The file its `#[path = "…"]` names.
    pub at: Option<String>,
    /// The inline modules it is declared in, the outermost first.
    pub inside: Vec<String>,
    /// How much of a build has it.
    pub when: When,
}

/// Which builds have an item.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum When {
    /// Every build.
    #[default]
    Always,
    /// One with the `cfg` it names.
    Configured,
    /// A test build only.
    Tests,
}

impl Module {
    /// The files that may hold it, declared in `file`. `own_folder` says that `file` declares its
    /// modules beside it, as `lib.rs` and `mod.rs` do.
    pub fn files(&self, file: &Path, own_folder: bool) -> Vec<PathBuf> {
        let beside = file.parent().unwrap_or_else(|| Path::new(""));
        let mut folder = beside.to_path_buf();
        if !own_folder {
            folder.push(file.file_stem().unwrap_or_default());
        }
        folder.extend(&self.inside);
        match &self.at {
            Some(path) if self.inside.is_empty() => vec![normal(&beside.join(path))],
            Some(path) => vec![normal(&folder.join(path))],
            None => vec![
                folder.join(format!("{}.rs", self.name)),
                folder.join(&self.name).join("mod.rs"),
            ],
        }
    }
}

/// `path` with each `a/..` taken out, as text: two spellings of one file are then equal.
pub fn normal(path: &Path) -> PathBuf {
    let mut out = PathBuf::new();
    for part in path.components() {
        if part == Component::ParentDir
            && matches!(out.components().next_back(), Some(Component::Normal(_)))
        {
            out.pop();
        } else {
            out.push(part);
        }
    }
    out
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
        walk(&trees(&self.tokens), &Place::default(), &mut shape);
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
                    let from = start(level.get(first)?);
                    return Some(from..=end(&level[statement_end(&level, first)]));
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

/// An attribute.
struct Attribute {
    /// The index after it.
    next: usize,
    /// Whether it is `#![…]`, of all that it is in.
    inner: bool,
    /// What is in its brackets.
    tokens: TokenStream,
}

/// The attribute that starts at `at`, if one does.
fn attribute(level: &[TokenTree], at: usize) -> Option<Attribute> {
    if !is_punct(level.get(at), '#') {
        return None;
    }
    let inner = is_punct(level.get(at + 1), '!');
    let bracket = at + 1 + usize::from(inner);
    match level.get(bracket) {
        Some(TokenTree::Group(group)) if group.delimiter() == Delimiter::Bracket => {
            Some(Attribute {
                next: bracket + 1,
                inner,
                tokens: group.stream(),
            })
        }
        _ => None,
    }
}

fn after_attributes(level: &[TokenTree], mut at: usize) -> usize {
    while let Some(attribute) = attribute(level, at) {
        at = attribute.next;
    }
    at
}

/// The builds an attribute leaves its item to: `test`, `cfg(test)` and `cfg(all(test, …))` name a
/// test build.
fn builds(attribute: &TokenStream) -> When {
    let text: String = attribute.to_string().split_whitespace().collect();
    if text == "test" || text == "cfg(test)" || text.starts_with("cfg(all(test,") {
        When::Tests
    } else if text.starts_with("cfg(") {
        When::Configured
    } else {
        When::Always
    }
}

/// What starts at a place, by what ends it.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Kind {
    /// A block, or a `;`: `fn`, `impl`, `struct`.
    Item,
    /// A `;` alone: `let`, `use`, `const X`.
    Declaration,
    /// Anything else: an expression, a match arm, a field.
    Other,
}

fn kind(level: &[TokenTree], first: usize) -> Kind {
    let word = |at: usize| match level.get(at) {
        Some(TokenTree::Ident(word)) => word.to_string(),
        _ => String::new(),
    };
    let mut at = first;
    loop {
        let next = level.get(at + 1);
        let named = matches!(next, Some(TokenTree::Ident(_)));
        match word(at).as_str() {
            "fn" | "trait" | "struct" | "enum" | "union" | "mod" if named => return Kind::Item,
            "impl" => return Kind::Item,
            "let" | "use" => return Kind::Declaration,
            "type" | "static" if named => return Kind::Declaration,
            "const" => {
                let modified = ["fn", "unsafe", "async", "extern"].contains(&word(at + 1).as_str());
                if !modified {
                    // `const { … }` is an expression.
                    return if next.is_some_and(is_brace) {
                        Kind::Other
                    } else {
                        Kind::Declaration
                    };
                }
            }
            // `async { … }` and `unsafe { … }` are expressions, `pub(crate)` and `extern "C"` are
            // not over yet.
            "pub" | "unsafe" | "async" | "extern" | "default" if !next.is_some_and(is_brace) => {
                at += usize::from(matches!(
                    next,
                    Some(TokenTree::Group(_) | TokenTree::Literal(_))
                ));
            }
            _ => return Kind::Other,
        }
        at += 1;
    }
}

/// Whether `=>` is at `at`.
fn is_arrow(level: &[TokenTree], at: usize) -> bool {
    is_punct(level.get(at), '=') && is_punct(level.get(at + 1), '>')
}

/// Whether an expression whose block ended goes on with what is at `at`, on the next line.
fn goes_on(level: &[TokenTree], at: usize) -> bool {
    let twice = |mark| is_punct(level.get(at), mark) && is_punct(level.get(at + 1), mark);
    let method = is_punct(level.get(at), '.') && !is_punct(level.get(at + 1), '.');
    method || is_punct(level.get(at), '?') || twice('&') || twice('|')
}

/// The index of the last token of what starts at `first`: an item, a statement, a match arm, a
/// field, or the block's last expression. `level` has a token at `first`.
fn statement_end(level: &[TokenTree], first: usize) -> usize {
    let kind = kind(level, first);
    // Only the body of a `match`, or of a macro like one, has an arrow beside its parts.
    let arm = (first..level.len())
        .find(|&at| is_arrow(level, at))
        .filter(|_| kind == Kind::Other);
    // A pattern, with its guard, is no end.
    let body = arm.map_or(first, |arrow| arrow + 2);
    for index in body..level.len() {
        let tree = &level[index];
        let next = level.get(index + 1);
        let last_on_line = next.is_none_or(|next| start(next) > end(tree));
        let ends = match kind {
            Kind::Item => is_punct(Some(tree), ';') || is_brace(tree),
            Kind::Declaration => is_punct(Some(tree), ';'),
            // Not the comma of `HashMap<K, V>`, nor the block before an `else`.
            Kind::Other => {
                is_punct(Some(tree), ';')
                    || (last_on_line
                        && (is_punct(Some(tree), ',')
                            || (is_brace(tree) && !goes_on(level, index + 1))))
            }
        };
        if ends {
            return index;
        }
    }
    level.len().saturating_sub(1)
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

fn trees(stream: &TokenStream) -> Vec<TokenTree> {
    stream.clone().into_iter().collect()
}

/// Where [`walk`] is.
#[derive(Clone, Default)]
struct Place {
    /// The inline modules around it.
    inside: Vec<String>,
    /// The builds that have it.
    when: When,
    /// Whether a macro takes it, and may drop it.
    in_macro: bool,
}

fn walk(level: &[TokenTree], place: &Place, shape: &mut Shape) {
    let mut at = 0;
    while at < level.len() {
        let from = at;
        let mut when = When::Always;
        let mut path = None;
        while let Some(attribute) = attribute(level, at) {
            let builds = builds(&attribute.tokens);
            at = attribute.next;
            if attribute.inner && builds != When::Always {
                // All of the file, or of the block, from here.
                let rest = level.get(at..).unwrap_or_default();
                if let (Some(first), Some(last)) = (rest.first(), rest.last())
                    && builds == When::Tests
                {
                    shape.tests.push(start(first)..=end(last));
                }
                return walk_configured(rest, builds, None, place, shape);
            }
            if when != When::Tests && builds != When::Always {
                when = builds;
            }
            path = path.or_else(|| path_attribute(&attribute.tokens));
        }
        if at >= level.len() {
            break;
        }
        if when != When::Always {
            let last = statement_end(level, at);
            if when == When::Tests {
                shape.tests.push(start(&level[from])..=end(&level[last]));
            }
            walk_configured(&level[at..=last], when, path, place, shape);
            at = last + 1;
            continue;
        }
        at += step(level, at, path, place, shape);
    }
}

/// Reads what only the builds `when` have.
fn walk_configured(
    level: &[TokenTree],
    when: When,
    path: Option<String>,
    place: &Place,
    shape: &mut Shape,
) {
    let place = Place {
        when: if place.when == When::Tests {
            When::Tests
        } else {
            when
        },
        ..place.clone()
    };
    if when == When::Tests {
        // Of test code only the modules matter.
        let mut inner = Shape::default();
        let read = step(level, 0, path, &place, &mut inner);
        walk(level.get(read..).unwrap_or_default(), &place, &mut inner);
        shape.modules.append(&mut inner.modules);
    } else {
        let read = step(level, 0, path, &place, shape);
        walk(level.get(read..).unwrap_or_default(), &place, shape);
    }
}

/// Reads what is at `at`, past its attributes, of which `path` is the `#[path]`: how many tokens it
/// took.
fn step(
    level: &[TokenTree],
    at: usize,
    path: Option<String>,
    place: &Place,
    shape: &mut Shape,
) -> usize {
    if let Some(checked) = assertion(level, at) {
        shape.code.insert(start(&level[at]));
        walk(&trees(&checked), place, shape);
        return 3;
    }
    // Past a `pub` or a `pub(crate)`, for the `#[path]` of the `mod` after it.
    if let Some(TokenTree::Ident(word)) = level.get(at)
        && word == "pub"
    {
        shape.code.insert(start(&level[at]));
        let scope = matches!(level.get(at + 1), Some(TokenTree::Group(group)) if group.delimiter() == Delimiter::Parenthesis);
        let read = 1 + usize::from(scope);
        return if at + read < level.len() {
            read + step(level, at + read, path, place, shape)
        } else {
            read
        };
    }
    match level.get(at..).unwrap_or_default() {
        [TokenTree::Ident(word), TokenTree::Ident(name), next, ..] if word == "mod" => {
            shape.code.insert(start(&level[at]));
            if is_punct(Some(next), ';') {
                shape.modules.push(Module {
                    name: name.to_string(),
                    at: path,
                    inside: place.inside.clone(),
                    when: place.when,
                });
            } else if let TokenTree::Group(group) = next {
                let mut place = place.clone();
                place.inside.push(name.to_string());
                walk(&trees(&group.stream()), &place, shape);
            }
            3
        }
        [TokenTree::Punct(bang), TokenTree::Group(group), ..] if bang.as_char() == '!' => {
            shape.code.insert(start(&level[at]));
            take_macro(group, place, shape);
            2
        }
        // `macro_rules! name { … }`
        [
            TokenTree::Punct(bang),
            TokenTree::Ident(_),
            TokenTree::Group(group),
            ..,
        ] if bang.as_char() == '!' => {
            shape.code.insert(start(&level[at]));
            shape.code.insert(start(&level[at + 1]));
            take_macro(group, place, shape);
            3
        }
        [TokenTree::Group(group), ..] => {
            walk(&trees(&group.stream()), place, shape);
            1
        }
        [TokenTree::Punct(punct), ..] if matches!(punct.as_char(), ';' | ',' | '?') => 1,
        [tree, ..] => {
            shape.code.extend(start(tree)..=end(tree));
            let named = matches!(level.get(at + 1), Some(TokenTree::Ident(_)));
            if matches!(tree, TokenTree::Ident(word) if word == "fn")
                && named
                && place.when == When::Always
                && !place.in_macro
            {
                shape.functions |= is_brace(&level[statement_end(level, at)]);
            }
            1
        }
        [] => 1,
    }
}

fn take_macro(group: &Group, place: &Place, shape: &mut Shape) {
    let place = Place {
        in_macro: true,
        ..place.clone()
    };
    walk(&trees(&group.stream()), &place, shape);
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
        let all = shape("#![cfg(test)]\nfn a() {}\nmod b;\nfn c() {}\n");
        assert_eq!(all.tests, vec![2..=4; 1]);
        assert!(all.code.is_empty());
        assert_eq!(shape("#![allow(x)]\n"), Shape::default());
        assert_eq!(shape("m!(\n    pub\n);\n").code, [1, 2].into());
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
        assert_eq!((got.modules, got.functions), (vec![], true));
    }

    /// `name`, or `name=path`, after the modules around it.
    fn module(name: &str, when: When) -> Module {
        let mut inside: Vec<String> = name.split("::").map(str::to_owned).collect();
        let last = inside.pop().unwrap();
        let (name, at) = last.split_once('=').unwrap_or((&last, ""));
        Module {
            name: name.to_owned(),
            at: (!at.is_empty()).then(|| at.to_owned()),
            inside,
            when,
        }
    }

    #[test]
    fn each_module_of_its_own_file_is_found_with_the_builds_that_have_it() {
        let got = shape(
            "\
#[cfg(test)]
mod tests;
#[cfg(test)]
#[path = \"other.rs\"]
pub(crate) mod more;
#[cfg(test)]
use a::b;
pub mod kept;
#[path = \"../x.rs\"]
mod at;
mod a {
    pub mod b {
        mod c;
    }
}
#[cfg(unix)]
mod os {
    mod deep;
    #[cfg(test)]
    mod checks;
}
#[cfg(test)]
mod inline {
    #[cfg(unix)]
    mod helper;
}
",
        );
        assert_eq!(
            got.modules,
            [
                module("tests", When::Tests),
                module("more=other.rs", When::Tests),
                module("kept", When::Always),
                module("at=../x.rs", When::Always),
                module("a::b::c", When::Always),
                module("os::deep", When::Configured),
                module("os::checks", When::Tests),
                module("inline::helper", When::Tests),
            ]
        );
        assert_eq!(got.tests, [1..=2, 3..=5, 6..=7, 19..=20, 22..=26]);
        let code: Vec<u32> = got.code.into_iter().collect();
        assert_eq!(code, [8, 10, 11, 12, 13, 17, 18]);
    }

    #[test]
    fn a_module_is_sought_where_rustc_does() {
        let files = |name: &str, file: &str, own_folder: bool| -> Vec<String> {
            module(name, When::Always)
                .files(Path::new(file), own_folder)
                .iter()
                .map(|path| path.to_string_lossy().into_owned())
                .collect()
        };
        assert_eq!(
            files("m", "c/src/lib.rs", true),
            ["c/src/m.rs", "c/src/m/mod.rs"]
        );
        assert_eq!(
            files("a::m", "c/src/kql.rs", false),
            ["c/src/kql/a/m.rs", "c/src/kql/a/m/mod.rs"]
        );
        assert_eq!(files("m=../x.rs", "c/src/kql.rs", false), ["c/x.rs"]);
        assert_eq!(
            files("a::m=x.rs", "c/src/kql.rs", false),
            ["c/src/kql/a/x.rs"]
        );
        assert_eq!(normal(Path::new("../a/../../b")), Path::new("../../b"));
        assert_eq!(normal(Path::new("/a/b/../c")), Path::new("/a/c"));
    }

    #[test]
    fn a_file_has_functions_when_every_build_has_one_with_a_body() {
        for text in [
            "fn f() {}",
            "impl A { pub(crate) const unsafe fn f() -> [u8; 2] { g() } }",
            "mod a { trait T { fn f(); fn g() {} } }",
        ] {
            assert!(shape(text).functions, "{text}");
        }
        for text in [
            "struct A; const F: fn(u8) -> u8 = g;",
            "trait T { fn f(); }",
            "verus! { fn f() {} }",
            "macro_rules! m { () => { fn f() {} } }",
            "#[cfg(windows)] fn f() {}",
            "#![cfg(windows)] fn f() {}",
            "#[cfg(windows)] mod a { fn f() {} }",
            "#[test] fn f() {}",
        ] {
            assert!(!shape(text).functions, "{text}");
        }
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
    fn a_reason_ends_with_the_arm_it_stands_above() {
        let text = "\
fn f() {
    match x {
        // 3
        K::A {
            x, ..
        }
        | K::B { y: x }
            if x =>
        {
            1
        }
        // 12
        5 => 5,
        ..=0 => 0,
        // 15
        K::C { .. } => W {
            a: 1,
        }
        .go(),
        default => 2,
    }
}
";
        assert_eq!(below(text, 3), Some((4, 11)), "patterns and a guard");
        assert_eq!(below(text, 12), Some((13, 13)), "not the range after it");
        assert_eq!(below(text, 15), Some((16, 19)), "a call on a literal");
        assert_eq!(below(text, 19), Some((20, 20)), "a name like a keyword");
    }

    #[test]
    fn a_reason_ends_with_the_statement_or_item_it_stands_above() {
        let text = "\
fn f() {
    // 2
    let g = |
        A { x }: A,
        y: u8,
    | x + y;
    // 7
    type M = Map<
        K,
        V,
    >;
    // 12
    if a {
        b();
    }
    if c {}
    // 17
    a == B {}
        && c
        || d;
    // 21
    unsafe {
        b();
    }
    c();
    // 26
    const {
        b();
    }
    c();
}
// 32
pub(crate) const unsafe extern \"C\" fn g() {
}
// 35
pub(crate) const X: A = A {
    x: 1,
};
// 39
union U {
    a: u8,
}
// 43
static S: [u8; 1] = [
    1,
];
";
        assert_eq!(below(text, 2), Some((3, 6)), "a closure's parameters");
        assert_eq!(below(text, 7), Some((8, 11)), "generics over lines");
        assert_eq!(below(text, 12), Some((13, 15)), "not the next `if`");
        assert_eq!(below(text, 17), Some((18, 20)), "a condition");
        assert_eq!(below(text, 21), Some((22, 24)), "an unsafe block");
        assert_eq!(below(text, 26), Some((27, 29)), "a const block");
        assert_eq!(below(text, 32), Some((33, 34)), "a function");
        assert_eq!(below(text, 35), Some((36, 38)), "a constant");
        assert_eq!(below(text, 39), Some((40, 42)), "a union");
        assert_eq!(below(text, 43), Some((44, 46)), "a static");
    }

    #[test]
    fn text_that_is_not_rust_is_an_error() {
        assert!(Source::parse("fn f( {").is_err());
    }
}
