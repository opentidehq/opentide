//! The consts of the proof docs (#4254): what Verus's macros and rustdoc cannot show of an
//! `exec const … ensures` or a `spec const`.
//!
//! rustdoc evaluates every const it documents. In ghost mode the body of an `exec const` with an
//! `ensures` calls `verus_builtin::ensures` and its `proof` blocks' lemmas, and that of a `spec
//! const` of type `int` calls `verus_builtin`'s arithmetic: none of them is `const` (E0015). Nor
//! do Verus's macros write a const's clauses into its docs, as they do a function's
//! (`verus_builtin_macros/src/rustdoc.rs`).
//!
//! So rustdoc, and nothing else, reads such a file through a rewritten copy: [`rewrite`] comments
//! the `ensures` and the ghost statements out of the const, and gives it a doc attribute with
//! each clause, in the form Verus's macros give a function's and its `verusdoc` post-processor
//! reads. The clause is the source's text at the spans `verus_syn`, the syntax crate of Verus's
//! macros, parses, so what is shown is what `cargo xtask verify` proves, and no line moves.
//! [`mirror`] is the workspace with those files in place of the originals and a symlink for
//! everything else. [`missing`] then holds the built pages to every clause.

use crate::migrate::{collect, source::Source};
use anyhow::{Context, Result, bail};
use std::collections::BTreeMap;
use std::ops::Range;
use std::path::{Path, PathBuf};
use verus_syn::visit::{self, Visit};
use verus_syn::{
    Attribute, Block, Ensures, Expr, FnMode, ImplItemConst, ImplItemFn, ItemConst, ItemFn, Local,
    Stmt, TraitItemFn, Type, UnOp,
};

/// A const whose contract or definition [`rewrite`] wrote into its docs.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Shown {
    /// The const's name.
    pub name: String,
    /// Whether it is an associated const, documented on its type's page.
    pub associated: bool,
    /// The clauses of its `ensures`; empty for a `spec const`.
    pub ensures: Vec<String>,
    /// A `spec const`'s definition.
    pub body: Option<String>,
}

/// The text of a source file with each const of its `verus!` blocks that rustdoc cannot evaluate
/// rewritten so that it can, its clauses in its docs, and those consts. `None` when the file has
/// none.
pub fn rewrite(text: &str) -> Result<Option<(String, Vec<Shown>)>> {
    // A parse for the few files that can hold one.
    if !(text.contains("verus!") && text.contains("const ")) {
        return Ok(None);
    }
    let file = verus_syn::parse_file(text).context("parse the file")?;
    let mut macros = Vec::new();
    collect(&file.items, &mut macros);
    let mut consts = Consts {
        source: Source::new(text),
        edits: Vec::new(),
        shown: Vec::new(),
        lost: None,
    };
    for item in macros {
        let block = verus_syn::parse2::<verus_syn::File>(item.mac.tokens.clone())
            .context("parse a `verus!` block")?;
        consts.visit_file(&block);
    }
    if let Some(name) = consts.lost {
        bail!("the source text of the const {name} was not found");
    }
    if consts.shown.is_empty() {
        return Ok(None);
    }
    let mut out = text.to_owned();
    consts.edits.sort_by_key(|(range, _)| range.start);
    for (range, new) in consts.edits.iter().rev() {
        out.replace_range(range.clone(), new);
    }
    Ok(Some((out, consts.shown)))
}

/// The parts of an [`ItemConst`] or an [`ImplItemConst`] that [`Consts::add`] reads.
struct Parts<'a> {
    name: String,
    associated: bool,
    /// The item from its visibility on, past its attributes.
    item: Option<Range<usize>>,
    mode: &'a FnMode,
    ty: &'a Type,
    ensures: Option<&'a Ensures>,
    block: Option<&'a Block>,
    expr: Option<&'a Expr>,
}

struct Consts<'a> {
    source: Source<'a>,
    edits: Vec<(Range<usize>, String)>,
    shown: Vec<Shown>,
    /// A const whose spans name no text.
    lost: Option<String>,
}

impl Consts<'_> {
    fn add(&mut self, parts: &Parts<'_>) {
        if self.edit(parts).is_none() {
            self.lost = Some(parts.name.clone());
        }
    }

    /// `None` when a span names no text.
    fn edit(&mut self, parts: &Parts<'_>) -> Option<()> {
        let start = parts.item.as_ref()?.start;
        let mut shown = Shown {
            name: parts.name.clone(),
            associated: parts.associated,
            ensures: Vec::new(),
            body: None,
        };
        let docs = if let (Some(ensures), Some(block)) = (parts.ensures, parts.block) {
            for clause in &ensures.exprs.exprs {
                shown.ensures.push(self.text(&self.source.range(clause)?));
            }
            // `const X: T ensures E { … }` is `const X: T = { … };`.
            let clauses = self.source.range(ensures)?;
            self.comment_out(&clauses, " =");
            let end = self.source.range(block)?.end;
            let mut ghost = Ghost {
                source: &self.source,
                found: Vec::new(),
            };
            ghost.visit_block(block);
            for range in ghost.found {
                self.comment_out(&range?, "");
            }
            self.edits.push((end..end, ";".to_owned()));
            shown
                .ensures
                .iter()
                .map(|clause| special_attr("ensures", &format!("{clause},")))
                .collect::<Vec<_>>()
                .join("\n")
        } else if matches!(parts.mode, FnMode::Spec(_) | FnMode::SpecChecked(_))
            && !is_primitive(parts.ty)
        {
            // Verus's own stand-in for an erased `spec const`: a type of `verus_builtin` or
            // `vstd`, whose value rustdoc does not print.
            let definition = self.source.range(parts.expr?)?;
            let body = self.text(&definition);
            let docs = special_attr("body", &body);
            self.edits
                .push((definition.start..definition.start, "{ /* ".to_owned()));
            self.edits.push((
                definition.end..definition.end,
                " */ unsafe { ::core::mem::zeroed() } }".to_owned(),
            ));
            shown.body = Some(body);
            docs
        } else {
            return Some(());
        };
        // One line, so that the lines below keep their numbers.
        self.edits
            .push((start..start, format!("#[doc = {docs:?}] ")));
        self.shown.push(shown);
        Some(())
    }

    /// Block comments nest, so one inside `range` is no matter.
    fn comment_out(&mut self, range: &Range<usize>, after: &str) {
        self.edits
            .push((range.start..range.start, "/* ".to_owned()));
        self.edits
            .push((range.end..range.end, format!(" */{after}")));
    }

    /// The text of `range`, its later lines without the indentation of its first.
    fn text(&self, range: &Range<usize>) -> String {
        let indent = self.source.indent_of(range.start);
        self.source
            .slice(range)
            .lines()
            .map(|line| line.strip_prefix(indent).unwrap_or(line))
            .collect::<Vec<_>>()
            .join("\n")
    }
}

/// `text` as Verus's macros write a clause into a function's docs (`encoded_str`).
fn special_attr(kind: &str, text: &str) -> String {
    format!("\n```rust\n// verusdoc_special_attr {kind}\n{text}\n```\n")
}

/// Whether rustdoc prints the value of a const of this type: a `spec const` of one keeps its body.
fn is_primitive(ty: &Type) -> bool {
    let Type::Path(path) = ty else {
        return false;
    };
    path.path.get_ident().is_some_and(|name| {
        [
            "bool", "char", "u8", "u16", "u32", "u64", "u128", "usize", "i8", "i16", "i32", "i64",
            "i128", "isize",
        ]
        .iter()
        .any(|primitive| name == primitive)
    })
}

impl<'ast> Visit<'ast> for Consts<'_> {
    fn visit_item_const(&mut self, item: &'ast ItemConst) {
        let bare = ItemConst {
            attrs: Vec::<Attribute>::new(),
            ..item.clone()
        };
        self.add(&Parts {
            name: item.ident.to_string(),
            associated: false,
            item: self.source.range(&bare),
            mode: &item.mode,
            ty: &item.ty,
            ensures: item.ensures.as_ref(),
            block: item.block.as_deref(),
            expr: item.expr.as_deref(),
        });
    }

    fn visit_impl_item_const(&mut self, item: &'ast ImplItemConst) {
        let bare = ImplItemConst {
            attrs: Vec::<Attribute>::new(),
            ..item.clone()
        };
        self.add(&Parts {
            name: item.ident.to_string(),
            associated: true,
            item: self.source.range(&bare),
            mode: &item.mode,
            ty: &item.ty,
            ensures: item.ensures.as_ref(),
            block: item.block.as_deref(),
            expr: item.expr.as_deref(),
        });
    }

    // rustdoc documents no const of a function's body.
    fn visit_item_fn(&mut self, _: &'ast ItemFn) {}
    fn visit_impl_item_fn(&mut self, _: &'ast ImplItemFn) {}
    fn visit_trait_item_fn(&mut self, _: &'ast TraitItemFn) {}
}

/// The ghost statements of an exec const's body.
struct Ghost<'a> {
    source: &'a Source<'a>,
    found: Vec<Option<Range<usize>>>,
}

fn is_ghost(expr: &Expr) -> bool {
    match expr {
        Expr::Unary(unary) => matches!(unary.op, UnOp::Proof(_)),
        Expr::Assert(_) | Expr::AssertForall(_) | Expr::Assume(_) | Expr::RevealHide(_) => true,
        _ => false,
    }
}

impl<'ast> Visit<'ast> for Ghost<'_> {
    fn visit_stmt(&mut self, stmt: &'ast Stmt) {
        let ghost = match stmt {
            Stmt::Expr(expr, _) => is_ghost(expr),
            Stmt::Local(Local { ghost, tracked, .. }) => ghost.is_some() || tracked.is_some(),
            _ => false,
        };
        if ghost {
            self.found.push(self.source.range(stmt));
        } else {
            visit::visit_stmt(self, stmt);
        }
    }
}

/// The `.rs` files under `dir`, from `root`, sorted.
fn rust_files(root: &Path, dir: &Path, out: &mut Vec<PathBuf>) -> Result<()> {
    let full = root.join(dir);
    for entry in std::fs::read_dir(&full).with_context(|| format!("list {}", full.display()))? {
        let entry = entry?;
        let path = dir.join(entry.file_name());
        if entry.file_type()?.is_dir() {
            rust_files(root, &path, out)?;
        } else if path.extension().is_some_and(|extension| extension == "rs") {
            out.push(path);
        }
    }
    Ok(())
}

/// What rustdoc reads in place of the workspace's sources, and what its pages must then show.
#[derive(Debug, Default)]
pub struct Rewritten {
    /// The files rewritten: the path from the workspace's root, and the text.
    pub files: BTreeMap<PathBuf, String>,
    /// Each const of them, with the crate that has it.
    pub consts: Vec<(String, Shown)>,
}

impl Rewritten {
    /// [`rewrite`] of the sources of each crate of `crates` (a name and its `src` from `root`).
    pub fn of(root: &Path, crates: &[(String, PathBuf)]) -> Result<Self> {
        let mut rewritten = Self::default();
        for (name, src) in crates {
            let mut files = Vec::new();
            rust_files(root, src, &mut files)?;
            files.sort();
            for file in files {
                let text = crate::read(&root.join(&file))?;
                if let Some((text, shown)) =
                    rewrite(&text).with_context(|| file.display().to_string())?
                {
                    rewritten.files.insert(file, text);
                    rewritten
                        .consts
                        .extend(shown.into_iter().map(|shown| (name.clone(), shown)));
                }
            }
        }
        Ok(rewritten)
    }
}

/// Makes `tree` the workspace at `root` with `files` in place of its own: the directories above
/// one are directories, everything else a symlink.
pub fn mirror(root: &Path, tree: &Path, files: &BTreeMap<PathBuf, String>) -> Result<()> {
    if tree.exists() {
        // Symlinks are removed, never followed.
        std::fs::remove_dir_all(tree).with_context(|| format!("remove {}", tree.display()))?;
    }
    mirror_dir(root, tree, Path::new(""), files)
}

fn mirror_dir(
    root: &Path,
    tree: &Path,
    dir: &Path,
    files: &BTreeMap<PathBuf, String>,
) -> Result<()> {
    let (from, to) = (root.join(dir), tree.join(dir));
    std::fs::create_dir_all(&to).with_context(|| format!("create {}", to.display()))?;
    for entry in std::fs::read_dir(&from).with_context(|| format!("list {}", from.display()))? {
        let path = dir.join(entry?.file_name());
        let made = tree.join(&path);
        if let Some(text) = files.get(&path) {
            std::fs::write(&made, text).with_context(|| format!("write {}", made.display()))?;
        } else if files.keys().any(|file| file.starts_with(&path)) {
            mirror_dir(root, tree, &path, files)?;
        } else {
            symlink(&root.join(&path), &made)
                .with_context(|| format!("link {}", made.display()))?;
        }
    }
    Ok(())
}

#[cfg(unix)]
fn symlink(original: &Path, link: &Path) -> std::io::Result<()> {
    std::os::unix::fs::symlink(original, link)
}

/// The wrapper is a shell script, as Verus's installer is: there is no run to serve here.
#[cfg(not(unix))]
fn symlink(_: &Path, _: &Path) -> std::io::Result<()> {
    Err(std::io::ErrorKind::Unsupported.into())
}

/// The text of an HTML page without its tags and blanks, its entities read.
fn page_text(html: &str) -> String {
    let mut text = String::with_capacity(html.len());
    let mut tag = false;
    for c in html.chars() {
        match c {
            '<' => tag = true,
            '>' if tag => tag = false,
            c if !tag && !c.is_whitespace() => text.push(c),
            _ => {}
        }
    }
    text.replace("&lt;", "<")
        .replace("&gt;", ">")
        .replace("&quot;", "\"")
        .replace("&#39;", "'")
        .replace("&#x27;", "'")
        .replace("&amp;", "&")
}

/// Whether `html`, processed by `verusdoc`, documents `shown` with each of its clauses.
fn shows(html: &str, shown: &Shown) -> bool {
    let squeeze = |text: &str| text.split_whitespace().collect::<String>();
    let text = page_text(html);
    let keyword = shown.ensures.is_empty()
        || html.contains("<span class=\"verus-spec-keyword\">ensures</span>");
    keyword
        && !html.contains("verusdoc_special_attr")
        && shown
            .ensures
            .iter()
            .map(|clause| format!("{clause},"))
            .chain(shown.body.clone())
            .all(|clause| text.contains(&squeeze(&clause)))
}

/// The consts of `consts` that no page under `doc` shows with their contract, each as a line.
pub fn missing(doc: &Path, consts: &[(String, Shown)]) -> Result<Vec<String>> {
    let mut problems = Vec::new();
    for (name, shown) in consts {
        let mut pages = Vec::new();
        html_files(&doc.join(name.replace('-', "_")), &mut pages)?;
        let own = format!("constant.{}.html", shown.name);
        let anchor = format!("id=\"associatedconstant.{}\"", shown.name);
        let mut found = false;
        for page in pages {
            let its_own = page.file_name().is_some_and(|file| file == own.as_str());
            if shown.associated || its_own {
                let html = crate::read(&page)?;
                found |= (its_own || html.contains(&anchor)) && shows(&html, shown);
            }
        }
        if !found {
            problems.push(format!(
                "{name}: no page shows the const {} with its {}",
                shown.name,
                if shown.body.is_some() {
                    "definition"
                } else {
                    "`ensures`"
                }
            ));
        }
    }
    Ok(problems)
}

fn html_files(dir: &Path, out: &mut Vec<PathBuf>) -> Result<()> {
    if !dir.is_dir() {
        return Ok(());
    }
    for entry in std::fs::read_dir(dir).with_context(|| format!("list {}", dir.display()))? {
        let entry = entry?;
        if entry.file_type()?.is_dir() {
            html_files(&entry.path(), out)?;
        } else if entry.path().extension().is_some_and(|e| e == "html") {
            out.push(entry.path());
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    const SOURCE: &str = r#"
/// Outside.
pub const PLAIN: usize = 1;

verus! {

/// The rows.
#[verifier::external_body]
pub exec const ROWS: &[Row]
    ensures
        ROWS@.len() == 2,
        forall|i: int| // in order
            0 <= i < 2 ==> #[trigger] ROWS@[i].id@ == "a\"b"@,
{
    proof {
        lemma_rows();
    }
    let ghost n = 2int;
    let rows = &[Row { id: "é" }, Row { id: "b" }];
    assert(rows@.len() == n);
    rows
}

/// A bound.
spec const BOUND: int = usize::MAX as int + 1;

spec const SMALL: usize = 3;

exec const FREE: usize = 4;

impl Row {
    pub exec const FIRST: usize ensures FIRST == 0 { 0 }
}

fn f() {
    proof { lemma_rows(); }
}

}
"#;

    fn shown(name: &str, associated: bool, ensures: &[&str], body: Option<&str>) -> Shown {
        Shown {
            name: name.to_owned(),
            associated,
            ensures: ensures.iter().map(|&clause| clause.to_owned()).collect(),
            body: body.map(str::to_owned),
        }
    }

    #[test]
    fn a_const_with_a_contract_is_evaluable_and_documented_from_its_source() {
        let (text, consts) = rewrite(SOURCE).unwrap().unwrap();
        assert_eq!(
            consts,
            [
                shown(
                    "ROWS",
                    false,
                    &[
                        "ROWS@.len() == 2",
                        "forall|i: int| // in order\n    \
                         0 <= i < 2 ==> #[trigger] ROWS@[i].id@ == \"a\\\"b\"@",
                    ],
                    None
                ),
                shown("BOUND", false, &[], Some("usize::MAX as int + 1")),
                shown("FIRST", true, &["FIRST == 0"], None),
            ]
        );
        // The source view and its line numbers are the workspace's.
        assert_eq!(text.lines().count(), SOURCE.lines().count());
        assert!(
            text.contains("```rust\\n// verusdoc_special_attr ensures\\nROWS@.len() == 2,\\n```")
        );
        assert!(text.contains("\n    /* proof {\n        lemma_rows();\n    } */\n"));
        assert!(text.contains("    /* let ghost n = 2int; */\n    let rows = "));
        assert!(text.contains("    /* assert(rows@.len() == n); */\n    rows\n};\n"));
        assert!(text.contains("FIRST: usize /* ensures FIRST == 0 */ = { 0 };"));
        assert!(text.contains(
            "BOUND: int = { /* usize::MAX as int + 1 */ unsafe { ::core::mem::zeroed() } };"
        ));
        // What rustdoc evaluates as it is stays as it is, and so does a function.
        assert!(text.contains("\nspec const SMALL: usize = 3;\n\nexec const FREE: usize = 4;\n"));
        assert!(text.contains("fn f() {\n    proof { lemma_rows(); }\n}"));
        // The result has nothing left to rewrite but the definitions rustdoc prints.
        let block = text.split_once("verus! {").unwrap().1;
        assert!(verus_syn::parse_file(&format!("verus! {{{block}")).is_ok());
    }

    #[test]
    fn a_file_without_such_a_const_is_left_alone() {
        assert_eq!(rewrite("pub const A: usize = 1;\n").unwrap(), None);
        assert_eq!(
            rewrite("verus! { const A: usize = 1; spec fn f() -> int { 0 } }\n").unwrap(),
            None
        );
        assert!(rewrite("verus! { const }\n").is_err());
    }

    /// What `verusdoc` makes of a clause.
    fn page(clause: &str) -> String {
        format!(
            "<h1>Constant</h1><div class=\"docblock\"><div class=\"verus-spec\">\
             <span class=\"verus-spec-keyword\">ensures</span><pre class=\"verus-spec-code\">\
             <code>{clause}</code></pre></div></div>"
        )
    }

    #[test]
    fn a_page_shows_a_const_only_with_every_clause() {
        let rows = shown("ROWS", false, &["ROWS@.len() <= 2", "ROWS@[0] == 1"], None);
        let whole = page(
            "ROWS@.len() &lt;= <span class=\"number\">2</span>,\n\
             </code></pre><pre><code>ROWS@[<span>0</span>] == 1,",
        );
        assert!(shows(&whole, &rows));
        assert!(!shows(&page("ROWS@.len() &lt;= <span>2</span>,"), &rows));
        assert!(!shows(
            &whole.replace("verus-spec-keyword", "comment"),
            &rows
        ));
        assert!(!shows(
            &format!("{whole}// verusdoc_special_attr ensures"),
            &rows
        ));

        let bound = shown("BOUND", false, &[], Some("usize::MAX as int + 1"));
        assert!(shows(
            "<code>usize::MAX <span>as</span> int + 1</code>",
            &bound
        ));
        assert!(!shows("<code>_</code>", &bound));
    }

    fn scratch(name: &str) -> PathBuf {
        let dir = std::env::temp_dir().join(format!("verusdoc-{name}-{}", std::process::id()));
        if dir.exists() {
            std::fs::remove_dir_all(&dir).unwrap();
        }
        std::fs::create_dir_all(&dir).unwrap();
        dir
    }

    fn write(path: &Path, text: &str) {
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(path, text).unwrap();
    }

    #[test]
    fn missing_reads_the_consts_own_page() {
        let doc = scratch("missing");
        let consts = [
            (
                "a-b".to_owned(),
                shown("ROWS", false, &["ROWS@.len() == 2"], None),
            ),
            (
                "a-b".to_owned(),
                shown("FIRST", true, &["FIRST == 0"], None),
            ),
        ];
        assert_eq!(missing(&doc, &consts).unwrap().len(), 2);
        // Another page with the text is not the const's.
        write(&doc.join("a_b/m/fn.f.html"), &page("ROWS@.len() == 2,"));
        write(&doc.join("a_b/m/struct.Row.html"), &page("FIRST == 0,"));
        assert_eq!(missing(&doc, &consts).unwrap().len(), 2);
        write(
            &doc.join("a_b/m/constant.ROWS.html"),
            &page("ROWS@.len() == 2,"),
        );
        write(
            &doc.join("a_b/m/struct.Row.html"),
            &format!(
                "<section id=\"associatedconstant.FIRST\"></section>{}",
                page("FIRST == 0,")
            ),
        );
        assert_eq!(missing(&doc, &consts).unwrap(), Vec::<String>::new());
        std::fs::remove_dir_all(doc).unwrap();
    }

    #[cfg(unix)]
    #[test]
    fn the_mirror_replaces_the_files_and_links_the_rest() {
        let dir = scratch("mirror");
        let (root, tree) = (dir.join("root"), dir.join("tree"));
        write(&root.join("crates/a/src/lib.rs"), SOURCE);
        write(&root.join("crates/a/src/other.rs"), "// other\n");
        write(&root.join("crates/b/src/lib.rs"), "// b\n");
        let crates = [("a".to_owned(), PathBuf::from("crates/a/src"))];
        let rewritten = Rewritten::of(&root, &crates).unwrap();
        assert_eq!(rewritten.consts.len(), 3);
        // Twice: a run replaces the tree of the last, and never what its links name.
        for _ in 0..2 {
            mirror(&root, &tree, &rewritten.files).unwrap();
        }
        let read = |path: &str| std::fs::read_to_string(tree.join(path)).unwrap();
        assert_eq!(
            read("crates/a/src/lib.rs"),
            rewrite(SOURCE).unwrap().unwrap().0
        );
        assert_eq!(read("crates/a/src/other.rs"), "// other\n");
        assert_eq!(read("crates/a/src/../../b/src/lib.rs"), "// b\n");
        assert!(tree.join("crates/b").is_symlink());
        let original = std::fs::read_to_string(root.join("crates/a/src/lib.rs")).unwrap();
        assert_eq!(original, SOURCE);
        std::fs::remove_dir_all(dir).unwrap();
    }
}
