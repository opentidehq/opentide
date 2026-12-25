//! The documentation page of each lint (`data/catalogs/lints/pages/`), and the
//! one text every host shows: `opentide explain`, the editor's hover, the MCP
//! server and the site's "Lint rules" section.
//!
//! A page has no level: that is the catalogue's ([`super::lints`]), so the two
//! cannot disagree. A lint this version reports has a page, and no other lint
//! does: a test of the command line fails for either, and runs each example.
//!
//! Verus: out of scope (rule 3): fixed text laid out as Markdown.

mod model;

use std::fmt::Write as _;
use std::sync::LazyLock;

pub use model::{Evidence, Example, LintPage};

use super::level::Level;
use super::lints::{CATALOGUE, Entry};
use crate::platforms::PLATFORMS;

/// The address of the site's list of lints; a lint's own page is under it.
pub const SITE: &str = "https://opentide.org/docs/cli/lint-rules/";

/// The pages, sorted by code.
static PAGES: LazyLock<Vec<LintPage>> = LazyLock::new(|| {
    opentide_dataset::compiled_value("lint-pages", opentide_dataset::blob!("lint-pages"))
});

/// Every page, sorted by code.
#[must_use]
pub fn all() -> &'static [LintPage] {
    &PAGES
}

/// The page of `code`.
#[must_use]
pub fn page(code: &str) -> Option<&'static LintPage> {
    let at = PAGES
        .binary_search_by(|page| page.code.as_str().cmp(code))
        .ok()?;
    PAGES.get(at)
}

/// The address of the page of `code` on the site, when it has one.
#[must_use]
pub fn address(code: &str) -> Option<String> {
    page(code).map(|page| format!("{SITE}{}/", page.code))
}

/// What the lint finds, in one sentence: the catalogue's, or for a code of the
/// engines theirs.
#[must_use]
pub fn summary(lint: &Entry) -> &str {
    lint.summary
        .as_deref()
        .or_else(|| opentide_core::codes::describe(&lint.code))
        .unwrap_or_default()
}

/// The page of `code` as Markdown, the text that every host shows.
#[must_use]
pub fn markdown(code: &str) -> Option<String> {
    let lint = CATALOGUE.lint(code)?;
    page(code).map(|page| page.markdown(lint))
}

impl LintPage {
    /// The names of the platforms it can report on, as people know them.
    #[must_use]
    pub fn platform_labels(&self) -> Vec<&str> {
        self.platforms
            .iter()
            .map(|id| {
                PLATFORMS
                    .iter()
                    .find(|platform| platform.id == id)
                    .map_or(id.as_str(), |platform| platform.label)
            })
            .collect()
    }

    /// The page as Markdown, with the group and the level of its entry `lint`.
    #[must_use]
    pub fn markdown(&self, lint: &Entry) -> String {
        let mut out = format!("# {}\n\n{}\n\n", self.code, summary(lint));
        let _ = write!(
            out,
            "Severity: {}{}. Group: {}. Platforms: {}.\n\n",
            lint.level.name(),
            cases(lint),
            lint.group,
            match self.platform_labels() {
                labels if labels.is_empty() => "all".to_owned(),
                labels => labels.join(", "),
            },
        );
        let _ = write!(
            out,
            "**{}.** {}\n\n",
            self.title.trim_end_matches('.'),
            self.why
        );
        examples(&mut out, "Reported", &self.finds);
        examples(&mut out, "Not reported", &self.accepts);
        for (heading, text) in [
            ("How to fix", &self.fix),
            ("How it is found", &self.how),
            ("When to ignore it", &self.ignore),
        ] {
            let _ = write!(out, "## {heading}\n\n{text}\n\n");
        }
        let settings = settings(lint);
        let _ = write!(
            out,
            "## Change its level\n\nIn `.opentide/configurations/lint.toml`:\n\n```toml\n{settings}```\n",
        );
        if !self.replaces.is_empty() {
            out.push_str("\n## Replaces\n\n");
            for (scope, codes) in &self.replaces {
                let codes: Vec<String> = codes.iter().map(|code| format!("`{code}`")).collect();
                let _ = writeln!(out, "- {scope}: {}", codes.join(", "));
            }
        }
        if !self.evidence.is_empty() {
            out.push_str("\n## Measured on public rules\n\n");
            for evidence in &self.evidence {
                let _ = writeln!(out, "- {}", evidence.sentence());
            }
        }
        if !self.sources.is_empty() {
            out.push_str("\n## Sources\n\n");
            for source in &self.sources {
                let _ = writeln!(out, "- [{source}]({source})");
            }
        }
        if let Some(credit) = &self.credit {
            let _ = write!(out, "\n## Credit\n\n{credit}\n");
        }
        out
    }
}

/// The kinds of finding with a level of their own, after the lint's.
fn cases(lint: &Entry) -> String {
    lint.cases
        .iter()
        .map(|case| format!(", or {} when {}", case.level.name(), case.when))
        .collect()
}

/// A setting that changes the lint's level, to copy.
fn settings(lint: &Entry) -> String {
    let other = if lint.level == Level::Off {
        Level::Info
    } else {
        Level::Off
    };
    format!("[codes]\n{} = \"{}\"\n", lint.code, other.name())
}

/// A section of examples: each its note and its text.
fn examples(out: &mut String, heading: &str, examples: &[Example]) {
    let _ = write!(out, "## {heading}\n\n");
    for example in examples {
        let _ = write!(
            out,
            "{}\n\n```{}\n{}\n```\n\n",
            example.note,
            example.language,
            example.text.trim_matches('\n')
        );
    }
}

impl Evidence {
    /// The numbers as a sentence.
    #[must_use]
    pub fn sentence(&self) -> String {
        let mut out = format!(
            "{}: {} in {} rules.",
            self.corpus,
            counted(self.hits, "finding"),
            self.rules
        );
        if let (Some(read @ 1..), Some(real)) = (self.read, self.real) {
            let _ = write!(out, " Of {read} read, {real} were real.");
        }
        if let Some(note) = &self.note {
            let _ = write!(out, " {note}");
        }
        out
    }
}

/// `1 finding`, `2 findings`.
fn counted(count: u32, noun: &str) -> String {
    format!("{count} {noun}{}", if count == 1 { "" } else { "s" })
}
