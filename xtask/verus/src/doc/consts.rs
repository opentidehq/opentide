//! The consts of the proof docs (#4254): what Verus's macros and rustdoc cannot show of an
//! `exec const … ensures`, a const under `#[verus_spec(ensures …)]` and a `const fn` under
//! `#[verus_spec(…)]`.
//!
//! rustdoc evaluates every const it documents, and the `const fn`s of the crate that the const
//! calls. In ghost mode the body of one with a contract calls `verus_builtin::ensures` and its
//! `proof` blocks' lemmas, and none of them is `const` (E0015). Verus's macros leave the contract
//! out of a `const fn` in a `verus!` block, not under the attribute. Nor do they write a const's
//! clauses into its docs, as they do a function's (`verus_builtin_macros/src/rustdoc.rs`).
//!
//! So rustdoc, and nothing else, reads such a file through a rewritten copy: [`rewrite`] blanks
//! the contract and the ghost statements of the item, and gives it a doc attribute with each
//! clause, in the form Verus's macros give a function's and its `verusdoc` post-processor reads.
//! The clause is the source's text at the spans `verus_syn`, the syntax crate of Verus's macros,
//! parses, so what is shown is what `cargo xtask verify` proves. No line moves, but the docs'
//! Source page of the file is the copy: `MARKER` says so on each item.
//! [`mirror`] is the workspace with those files in place of the originals and a symlink for
//! everything else. [`missing`] then holds the built pages to every clause.

use super::source::Source;
use anyhow::{Context, Result};
use std::collections::BTreeMap;
use std::ops::Range;
use std::path::{Path, PathBuf};
use verus_syn::visit::{self, Visit};
use verus_syn::{
    Attribute, Block, Expr, Ident, ImplItem, Item, ItemConst, Local, Meta, Pat, Signature,
    SignatureSpecAttr, Stmt, UnOp,
};

/// What stands in the copy for a contract.
const MARKER: &str = "/* cut for rustdoc: the contract is on this item's page, and is proved in \
                      the workspace's source */";

/// What a contract is of.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Kind {
    /// A const, on a page of its own.
    Const,
    /// A `const fn`, on a page of its own or on its type's.
    Fn,
}

/// A const or a `const fn` whose contract [`rewrite`] wrote into its docs.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Shown {
    /// What it is.
    pub kind: Kind,
    /// Its name.
    pub name: String,
    /// The clauses of its contract, each with its keyword (`ensures`).
    pub clauses: Vec<(&'static str, String)>,
}

/// The text of a source file with each contract of a const or a `const fn` that rustdoc cannot
/// read (the module's docs) in the item's docs instead, so that rustdoc can evaluate it, and those
/// items. `None` when the file has none.
pub fn rewrite(text: &str) -> Result<Option<(String, Vec<Shown>)>> {
    // A parse for the few files that can hold one.
    if !(text.contains("verus") && text.contains("const ")) {
        return Ok(None);
    }
    let file = verus_syn::parse_file(text).context("parse the file")?;
    let mut consts = Consts {
        source: Source::new(text),
        edits: Vec::new(),
        shown: Vec::new(),
    };
    consts.items(&file.items)?;
    if consts.shown.is_empty() {
        return Ok(None);
    }
    let mut out = text.to_owned();
    consts.edits.sort_by_key(|(range, _)| range.start);
    for (range, new) in consts.edits.iter().rev() {
        out.replace_range(range.clone(), new);
    }
    // The copy parses, and has nothing left to rewrite.
    rewrite(&out).with_context(|| {
        let names: Vec<_> = consts.shown.iter().map(|shown| &*shown.name).collect();
        format!("the file with {} rewritten", names.join(", "))
    })?;
    Ok(Some((out, consts.shown)))
}

struct Consts<'a> {
    source: Source<'a>,
    edits: Vec<(Range<usize>, String)>,
    shown: Vec<Shown>,
}

impl Consts<'_> {
    fn items(&mut self, items: &[Item]) -> Result<()> {
        for item in items {
            match item {
                Item::Mod(module) if !is_test(&module.attrs) => {
                    if let Some((_, inner)) = &module.content {
                        self.items(inner)?;
                    }
                }
                Item::Macro(item) if item.mac.path.is_ident("verus") => {
                    let block = verus_syn::parse2::<verus_syn::File>(item.mac.tokens.clone())
                        .context("parse a `verus!` block")?;
                    self.items(&block.items)?;
                }
                Item::Const(item) if !is_test(&item.attrs) => {
                    self.edit(item).with_context(|| {
                        format!("the source text of the const {} was not found", item.ident)
                    })?;
                    self.attributed(&item.attrs, &item.ident, None)?;
                }
                Item::Fn(item) if !is_test(&item.attrs) => {
                    self.function(&item.attrs, &item.sig, &item.block)?;
                }
                Item::Impl(item) if !is_test(&item.attrs) => {
                    for inner in &item.items {
                        if let ImplItem::Fn(method) = inner {
                            self.function(&method.attrs, &method.sig, &method.block)?;
                        }
                    }
                }
                _ => {}
            }
        }
        Ok(())
    }

    /// A `const fn`'s contract, where it is an attribute's.
    fn function(&mut self, attrs: &[Attribute], sig: &Signature, block: &Block) -> Result<()> {
        if sig.constness.is_none() || is_test(attrs) {
            return Ok(());
        }
        self.attributed(attrs, &sig.ident, Some((sig, block)))
    }

    /// The contract of a `#[verus_spec(…)]` becomes a doc attribute in its place. One that takes
    /// ghost arguments (`with`) stays: the macro makes two functions of it.
    fn attributed(
        &mut self,
        attrs: &[Attribute],
        name: &Ident,
        function: Option<(&Signature, &Block)>,
    ) -> Result<()> {
        let list = |attr: &&Attribute| is_spec(attr) && matches!(attr.meta, Meta::List(_));
        let Some(attr) = attrs.iter().find(list) else {
            return Ok(());
        };
        let written = attr
            .parse_args::<SignatureSpecAttr>()
            .with_context(|| format!("parse the `verus_spec` of {name}"))?;
        if written.spec.with.is_some() {
            return Ok(());
        }
        self.cut(attr, &written, name, function)
            .with_context(|| format!("the source text of {name}'s contract was not found"))
    }

    /// `None` when a span names no text.
    fn cut(
        &mut self,
        attr: &Attribute,
        written: &SignatureSpecAttr,
        name: &Ident,
        function: Option<(&Signature, &Block)>,
    ) -> Option<()> {
        let spec = &written.spec;
        let requires = spec.requires.as_ref().map(|clause| &clause.exprs);
        let ensures = spec.ensures.as_ref().map(|clause| &clause.exprs);
        let returns = spec.returns.as_ref().map(|clause| &clause.exprs);
        let mut clauses = Vec::new();
        for (keyword, found) in [
            ("requires", requires),
            ("ensures", ensures),
            ("returns", returns),
        ] {
            for clause in found.into_iter().flat_map(|found| &found.exprs) {
                clauses.push((keyword, self.text(&self.source.range(clause)?)));
            }
        }
        let modes = function.map(|(sig, _)| modes_attr(sig, written));
        let docs: String = modes
            .into_iter()
            .chain(
                clauses
                    .iter()
                    .map(|(word, clause)| special_attr(word, clause)),
            )
            .collect();
        self.blank(
            self.source.range(attr)?,
            &format!("{MARKER} #[doc = {docs:?}]"),
        );
        if let Some((_, block)) = function {
            self.ghost(block)?;
        }
        self.shown.push(Shown {
            kind: function.map_or(Kind::Const, |_| Kind::Fn),
            name: name.to_string(),
            clauses,
        });
        Some(())
    }

    /// Blanks the ghost code of `block`.
    fn ghost(&mut self, block: &Block) -> Option<()> {
        let mut ghost = Ghost {
            source: &self.source,
            found: Vec::new(),
        };
        ghost.visit_block(block);
        for range in ghost.found {
            self.blank(range?, "");
        }
        Some(())
    }

    /// `None` when a span names no text.
    fn edit(&mut self, item: &ItemConst) -> Option<()> {
        let (Some(ensures), Some(block)) = (&item.ensures, &item.block) else {
            return Some(());
        };
        let clauses = ensures
            .exprs
            .exprs
            .iter()
            .map(|clause| Some(("ensures", self.text(&self.source.range(clause)?))))
            .collect::<Option<Vec<_>>>()?;
        // The item from its visibility on, past its attributes. One line, so that the lines below
        // keep their numbers.
        let bare = ItemConst {
            attrs: Vec::new(),
            ..item.clone()
        };
        let start = self.source.range(&bare)?.start;
        let docs: String = clauses
            .iter()
            .map(|(word, clause)| special_attr(word, clause))
            .collect();
        self.edits
            .push((start..start, format!("#[doc = {docs:?}] ")));
        // `const X: T ensures E { … }` is `const X: T = { … };`.
        self.blank(self.source.range(ensures)?, &format!("{MARKER} ="));
        let end = self.source.range(block)?.end;
        self.edits.push((end..end, ";".to_owned()));
        self.ghost(block)?;
        self.shown.push(Shown {
            kind: Kind::Const,
            name: item.ident.to_string(),
            clauses,
        });
        Some(())
    }

    /// Puts `with` in place of `range`, whose line breaks stay. Not a comment around it: a `/*` or
    /// `*/` in a literal or a line comment of the range would open or end one.
    fn blank(&mut self, range: Range<usize>, with: &str) {
        let breaks = self.source.slice(&range).matches('\n').count();
        self.edits
            .push((range, format!("{with}{}", "\n".repeat(breaks))));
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

/// `clause` as Verus's macros write one into a function's docs (`encoded_str`).
fn special_attr(keyword: &str, clause: &str) -> String {
    format!("\n```rust\n// verusdoc_special_attr {keyword}\n{clause},\n```\n")
}

/// What Verus's macros write of an exec function's signature (`encoded_sig_info`): the name its
/// contract gives the result.
fn modes_attr(sig: &Signature, written: &SignatureSpecAttr) -> String {
    let result = match &written.ret_pat {
        Some((Pat::Ident(result), _)) => result.ident.to_string(),
        _ => String::new(),
    };
    let params = vec!["\"Default\""; sig.inputs.len()].join(",");
    format!(
        "\n```rust\n// verusdoc_special_attr modes\n// {{ \"fn_mode\": \"exec\", \
         \"ret_mode\": \"Default\", \"param_modes\": [{params}], \"broadcast\": false, \
         \"ret_name\": \"{result}\" }}\n```\n"
    )
}

/// Whether `attr` is Verus's contract attribute: `#[verus_spec(…)]`.
fn is_spec(attr: &Attribute) -> bool {
    attr.path().is_ident("verus_spec")
}

/// Whether `attrs` has `#[cfg(test)]`: rustdoc documents no such item.
fn is_test(attrs: &[Attribute]) -> bool {
    attrs.iter().any(|attr| {
        attr.path().is_ident("cfg") && attr.parse_args::<Ident>().is_ok_and(|name| name == "test")
    })
}

/// The ghost code of an exec body: its ghost statements, the macros of plain Rust that hold them
/// and its loops' contracts.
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
            Stmt::Macro(stmt) => ["proof", "proof_decl", "proof_with"]
                .iter()
                .any(|name| stmt.mac.path.is_ident(name)),
            Stmt::Item(_) => false,
        };
        if ghost {
            self.found.push(self.source.range(stmt));
        } else {
            visit::visit_stmt(self, stmt);
        }
    }

    fn visit_attribute(&mut self, attr: &'ast Attribute) {
        if is_spec(attr) {
            self.found.push(self.source.range(attr));
        }
    }
}

/// The files under `dir`, from `root`.
fn files_under(root: &Path, dir: &Path, out: &mut Vec<PathBuf>) -> Result<()> {
    let full = root.join(dir);
    for entry in std::fs::read_dir(&full).with_context(|| format!("list {}", full.display()))? {
        let entry = entry?;
        let path = dir.join(entry.file_name());
        if entry.file_type()?.is_dir() {
            files_under(root, &path, out)?;
        } else {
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
    /// Each item of them whose contract was cut, with the crate that has it.
    pub consts: Vec<(String, Shown)>,
}

impl Rewritten {
    /// [`rewrite`] of the sources of each crate of `crates` (a name and its `src` from `root`).
    pub fn of(root: &Path, crates: &[(String, PathBuf)]) -> Result<Self> {
        let mut rewritten = Self::default();
        for (name, src) in crates {
            let mut files = Vec::new();
            files_under(root, src, &mut files)?;
            files.retain(|file| file.extension().is_some_and(|extension| extension == "rs"));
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
    let text = page_text(html);
    !html.contains("verusdoc_special_attr")
        && shown.clauses.iter().all(|(keyword, clause)| {
            let clause: String = clause.split_whitespace().collect();
            html.contains(&format!(
                "<span class=\"verus-spec-keyword\">{keyword}</span>"
            )) && text.contains(&format!("{clause},"))
        })
}

/// The items of `consts` that no page of theirs under `doc` shows with their contract, each as a
/// line. A method's page is its type's.
pub fn missing(doc: &Path, consts: &[(String, Shown)]) -> Result<Vec<String>> {
    let mut problems = Vec::new();
    for (name, shown) in consts {
        let mut pages = Vec::new();
        let dir = name.replace('-', "_");
        if doc.join(&dir).is_dir() {
            files_under(doc, Path::new(&dir), &mut pages)?;
        }
        let (what, own) = match shown.kind {
            Kind::Const => ("const", format!("constant.{}.html", shown.name)),
            Kind::Fn => ("const fn", format!("fn.{}.html", shown.name)),
        };
        let method = format!("id=\"method.{}\"", shown.name);
        pages.retain(|page| {
            page.extension()
                .is_some_and(|extension| extension == "html")
        });
        let mut found = false;
        for page in pages {
            if !(page.ends_with(&own) || shown.kind == Kind::Fn) {
                continue;
            }
            let html = crate::read(&doc.join(&page))?;
            found |= (page.ends_with(&own) || html.contains(&method)) && shows(&html, shown);
        }
        if !found {
            problems.push(format!(
                "{name}: no page shows the {what} {} with its contract",
                shown.name
            ));
        }
    }
    Ok(problems)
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

spec const BOUND: int = usize::MAX as int + 1;

exec const FREE: usize = 4;

fn f() {
    proof { lemma_rows(); }
}

#[cfg(test)]
mod tests {
    exec const HIDDEN: usize ensures HIDDEN == 0 { 0 }
}

}
"#;

    fn shown(name: &str, ensures: &[&str]) -> Shown {
        Shown {
            kind: Kind::Const,
            name: name.to_owned(),
            clauses: ensures
                .iter()
                .map(|&clause| ("ensures", clause.to_owned()))
                .collect(),
        }
    }

    #[test]
    fn a_const_with_a_contract_is_evaluable_and_documented_from_its_source() {
        let (text, consts) = rewrite(SOURCE).unwrap().unwrap();
        assert_eq!(
            consts,
            [shown(
                "ROWS",
                &[
                    "ROWS@.len() == 2",
                    "forall|i: int| // in order\n    \
                     0 <= i < 2 ==> #[trigger] ROWS@[i].id@ == \"a\\\"b\"@",
                ],
            )]
        );
        // The Source page shows this copy, not the workspace's text: the line numbers are the
        // workspace's, and the marker says what is cut.
        assert_eq!(text.lines().count(), SOURCE.lines().count());
        assert!(text.contains(&format!(
            "    {MARKER} =\n\n\n\n{{\n    \n\n\n    \n    let rows"
        )));
        assert!(
            text.contains("```rust\\n// verusdoc_special_attr ensures\\nROWS@.len() == 2,\\n```")
        );
        assert!(text.contains("Row { id: \"b\" }];\n    \n    rows\n};\n"));
        // The contract follows the const's own docs and attributes: their first line stays its
        // summary.
        assert!(text.contains("/// The rows.\n#[verifier::external_body]\n#[doc = "));
        assert!(text.contains("```\\n\"] pub exec const ROWS"));
        // Everything after the const stays as it is.
        let rest = |text| {
            str::split_once(text, "spec const BOUND")
                .unwrap()
                .1
                .to_owned()
        };
        assert_eq!(rest(&text), rest(SOURCE));
    }

    #[test]
    fn a_const_in_a_module_is_rewritten_as_one_at_the_top_of_a_file_is() {
        let source = r#"mod around {
    verus! {
    exec const OUTER: usize ensures OUTER == 2 { 2 }
    }
}

verus! {
mod within {
    exec const INNER: usize ensures INNER == 3 { 3 }
}
}
"#;
        let (text, consts) = rewrite(source).unwrap().unwrap();
        assert_eq!(
            consts,
            [
                shown("OUTER", &["OUTER == 2"]),
                shown("INNER", &["INNER == 3"])
            ]
        );
        assert_eq!(text.matches(MARKER).count(), 2);
    }

    /// The nightly of 2026-12-25: `verus_spec` keeps the contract in the body of a const and of a
    /// `const fn`, so rustdoc evaluated neither, nor any const that calls the function.
    #[test]
    fn a_contract_in_an_attribute_becomes_the_docs_of_its_const_or_const_fn() {
        let source = r#"/// Any outcome.
#[verus_spec(
    ensures
        ANY.yes, // of course
        ANY.no,
)]
const ANY: Can = Can { yes: true, no: true };

#[verus_verify]
impl Id {
    /// The identifier.
    #[must_use]
    #[verus_spec(r => requires self.wf(), ensures r@ == written(self))]
    pub const fn text(self, all: &[Id]) -> &'static str {
        proof! { lemma(self); }
        let mut at = 0;
        #[verus_spec(invariant at <= all.len())]
        while at < all.len() {
            at += 1;
        }
        "id"
    }

    #[verus_spec(r => ensures r == 1)]
    pub fn plain(self) -> usize { 1 }

    #[verus_spec(r => with Ghost(n): Ghost<int> ensures r == n)]
    const fn ghostly(self) -> usize { 1 }

    const fn bare(self) -> usize { 1 }
}

#[verus_spec(returns 4usize)]
const fn four() -> usize { 4 }

#[cfg(test)]
#[verus_spec(r => ensures r == 0)]
const fn hidden() -> usize { 0 }
"#;
        let (text, found) = rewrite(source).unwrap().unwrap();
        let function = |name: &str, clauses: &[(&'static str, &str)]| Shown {
            kind: Kind::Fn,
            name: name.to_owned(),
            clauses: clauses
                .iter()
                .map(|&(keyword, clause)| (keyword, clause.to_owned()))
                .collect(),
        };
        assert_eq!(
            found,
            [
                shown("ANY", &["ANY.yes", "ANY.no"]),
                function(
                    "text",
                    &[
                        ("requires", "self.wf()"),
                        ("ensures", "r@ == written(self)")
                    ]
                ),
                function("four", &[("returns", "4usize")]),
            ]
        );
        let line = |number: usize| text.lines().nth(number - 1).unwrap();
        let of = |number: usize| source.lines().nth(number - 1).unwrap();
        assert_eq!(text.lines().count(), source.lines().count());
        assert_eq!(
            line(2),
            format!(
                "{MARKER} #[doc = {:?}]",
                "\n```rust\n// verusdoc_special_attr ensures\nANY.yes,\n```\n\
                 \n```rust\n// verusdoc_special_attr ensures\nANY.no,\n```\n"
            )
        );
        // The result's name is in the docs, as Verus's macros write it.
        assert!(line(13).contains(
            r#"\"param_modes\": [\"Default\",\"Default\"], \"broadcast\": false, \"ret_name\": \"r\" }"#
        ));
        // Nothing ghost is left in the body, and nothing else is gone.
        assert_eq!([line(15), line(17)].map(str::trim), ["", ""]);
        let changed: Vec<_> = (1..=source.lines().count())
            .filter(|&number| line(number) != of(number))
            .collect();
        assert_eq!(changed, [2, 3, 4, 5, 6, 13, 15, 17, 33]);
    }

    #[test]
    fn a_comment_marker_in_a_contract_or_a_proof_ends_no_comment() {
        let source = r#"verus! {
exec const GLOB: &str
    ensures
        GLOB@ != "a/*"@, // see */
        GLOB@ == "**/*.rs"@,
{
    proof { reveal_strlit("*/"); /* a */ } // left /*
    "**/*.rs"
}
}
"#;
        let (text, consts) = rewrite(source).unwrap().unwrap();
        assert_eq!(
            consts,
            [shown(
                "GLOB",
                &["GLOB@ != \"a/*\"@", "GLOB@ == \"**/*.rs\"@"]
            )]
        );
        assert_eq!(text.lines().count(), source.lines().count());
        assert!(text.contains("{\n     // left /*\n    \"**/*.rs\"\n};\n}\n"));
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
        let rows = shown("ROWS", &["ROWS@.len() <= 2", "ROWS@[0] == 1"]);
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
        let consts = [("a-b".to_owned(), shown("ROWS", &["ROWS@.len() == 2"]))];
        assert_eq!(missing(&doc, &consts).unwrap().len(), 1);
        // Another page with the text is not the const's.
        write(&doc.join("a_b/m/fn.f.html"), &page("ROWS@.len() == 2,"));
        assert_eq!(missing(&doc, &consts).unwrap().len(), 1);
        write(
            &doc.join("a_b/m/constant.ROWS.html"),
            &page("ROWS@.len() == 2,"),
        );
        assert_eq!(missing(&doc, &consts).unwrap(), Vec::<String>::new());
        std::fs::remove_dir_all(doc).unwrap();
    }

    #[test]
    fn missing_reads_a_functions_own_page_or_its_types() {
        let doc = scratch("missing-fn");
        let function = Shown {
            kind: Kind::Fn,
            ..shown("text", &["r == 1"])
        };
        let consts = [("a".to_owned(), function)];
        let problems = || missing(&doc, &consts).unwrap();
        // Another function's page, a type without the method, and a page that is no HTML.
        write(&doc.join("a/fn.other.html"), &page("r == 1,"));
        write(&doc.join("a/struct.Other.html"), &page("r == 1,"));
        write(&doc.join("a/sidebar-items.js"), "id=\"method.text\"");
        assert_eq!(
            problems(),
            ["a: no page shows the const fn text with its contract"]
        );
        let method = "<section id=\"method.text\"></section>";
        write(&doc.join("a/enum.Id.html"), method);
        assert_eq!(problems().len(), 1);
        write(
            &doc.join("a/enum.Id.html"),
            &format!("{method}{}", page("r == 1,")),
        );
        assert_eq!(problems(), Vec::<String>::new());
        std::fs::remove_file(doc.join("a/enum.Id.html")).unwrap();
        write(&doc.join("a/fn.text.html"), &page("r == 1,"));
        assert_eq!(problems(), Vec::<String>::new());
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
        assert_eq!(rewritten.consts.len(), 1);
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
