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
// unproved(library): the search is `binary_search_by` of a list read with serde; a test
// finds each page by its code, and none for another
pub fn page(code: &str) -> Option<&'static LintPage> {
    let at = PAGES
        .binary_search_by(|page| page.code.as_str().cmp(code))
        .ok()?;
    PAGES.get(at)
}

/// The address of the page of `code` on the site, when it has one.
#[must_use]
// unproved(no-promise): the text of an address
pub fn address(code: &str) -> Option<String> {
    page(code).map(|page| format!("{SITE}{}/", page.code))
}

/// What the lint finds, in one sentence: the catalogue's, or for a code of the
/// engines theirs.
#[must_use]
// unproved(no-promise): which sentence reads best where a lint has two
pub fn summary(lint: &Entry) -> &str {
    lint.summary
        .as_deref()
        .or_else(|| opentide_core::codes::describe(&lint.code))
        .unwrap_or_default()
}

/// The page of `code` as Markdown, the text that every host shows.
#[must_use]
// unproved(no-decision): the catalogue's entry and the page of one code, handed to the layout
pub fn markdown(code: &str) -> Option<String> {
    let lint = CATALOGUE.lint(code)?;
    page(code).map(|page| page.markdown(lint))
}

impl LintPage {
    /// The names of the platforms it can report on, as people know them.
    #[must_use]
    // unproved(no-decision): a name looked up for each id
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
    // unproved(no-promise): the layout of a page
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
// unproved(no-promise): the wording of a line
fn cases(lint: &Entry) -> String {
    let mut out = String::new();
    for case in &lint.cases {
        let _ = write!(out, ", or {} when {}", case.level.name(), case.when);
    }
    out
}

/// A setting that changes the lint's level, to copy.
// unproved(no-promise): the example a page suggests
fn settings(lint: &Entry) -> String {
    let other = if lint.level == Level::Off {
        Level::Info
    } else {
        Level::Off
    };
    format!("[codes]\n{} = \"{}\"\n", lint.code, other.name())
}

/// A section of examples: each its note and its text.
// unproved(no-promise): the layout of a section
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
    // unproved(no-promise): the wording of a sentence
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
// unproved(no-promise): the wording of a count
fn counted(count: u32, noun: &str) -> String {
    format!("{count} {noun}{}", if count == 1 { "" } else { "s" })
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeMap;

    use super::*;

    /// The lints whose idea is a class of the Adversarial Detection
    /// Engineering framework: each page credits it, whenever it comes.
    const FROM_ADE: [&str; 12] = [
        "alternative_missing",
        "alternative_to_review",
        "command_text_exact_spacing",
        "count_has_upper_bound",
        "exclusion_attacker_controlled",
        "exclusion_to_review",
        "join_keys_cleaned_differently",
        "limit_not_written",
        "one_event_needs_two_programs",
        "program_name_only",
        "query_never_matches",
        "threshold_in_fixed_bins",
    ];

    fn credits_ade(page: &LintPage) -> bool {
        page.credit.as_deref().is_some_and(|credit| {
            [
                "Adversarial Detection Engineering",
                "https://github.com/Adversarial-Detection-Engineering/",
                "Nikolas Bielski",
                "Daniel Koifman",
                "MIT",
            ]
            .iter()
            .all(|part| credit.contains(part))
        })
    }

    fn example(note: &str) -> Example {
        Example {
            language: "kql".to_owned(),
            text: "\nT | take 1\n".to_owned(),
            note: note.to_owned(),
        }
    }

    /// A page with every key, and its catalogue entry.
    fn full() -> (LintPage, Entry) {
        let entry = Entry {
            level: Level::Warning,
            ..CATALOGUE.lint("kql_where_not_first").unwrap().clone()
        };
        let page = LintPage {
            code: "kql_where_not_first".to_owned(),
            title: "A title.".to_owned(),
            why: "Why.".to_owned(),
            how: "How.".to_owned(),
            fix: "Fix.".to_owned(),
            ignore: "Ignore.".to_owned(),
            platforms: vec!["sentinel".to_owned(), "not_a_platform".to_owned()],
            replaces: [(
                "kql".to_owned(),
                vec!["old_a".to_owned(), "old_b".to_owned()],
            )]
            .into(),
            sources: vec!["https://example.com/a".to_owned()],
            credit: Some("From a class.".to_owned()),
            finds: vec![example("Found.")],
            accepts: vec![example("Left alone.")],
            evidence: vec![
                Evidence {
                    corpus: "Rules A".to_owned(),
                    rules: 10,
                    hits: 1,
                    read: Some(4),
                    real: Some(3),
                    note: Some("A note.".to_owned()),
                },
                Evidence {
                    corpus: "Rules B".to_owned(),
                    rules: 20,
                    hits: 2,
                    read: Some(0),
                    real: Some(0),
                    note: None,
                },
            ],
        };
        (page, entry)
    }

    #[test]
    fn a_page_shows_every_key_it_has() {
        let (page, entry) = full();
        assert_eq!(
            page.markdown(&entry),
            format!(
                "# kql_where_not_first\n\n{}\n\n\
                 Severity: warning. Group: performance. Platforms: Microsoft Sentinel, not_a_platform.\n\n\
                 **A title.** Why.\n\n\
                 ## Reported\n\nFound.\n\n```kql\nT | take 1\n```\n\n\
                 ## Not reported\n\nLeft alone.\n\n```kql\nT | take 1\n```\n\n\
                 ## How to fix\n\nFix.\n\n\
                 ## How it is found\n\nHow.\n\n\
                 ## When to ignore it\n\nIgnore.\n\n\
                 ## Change its level\n\nIn `.opentide/configurations/lint.toml`:\n\n\
                 ```toml\n[codes]\nkql_where_not_first = \"off\"\n```\n\n\
                 ## Replaces\n\n- kql: `old_a`, `old_b`\n\n\
                 ## Measured on public rules\n\n\
                 - Rules A: 1 finding in 10 rules. Of 4 read, 3 were real. A note.\n\
                 - Rules B: 2 findings in 20 rules.\n\n\
                 ## Sources\n\n- [https://example.com/a](https://example.com/a)\n\n\
                 ## Credit\n\nFrom a class.\n",
                opentide_core::codes::describe("kql_where_not_first").unwrap(),
            )
        );
    }

    #[test]
    fn a_page_leaves_out_what_it_does_not_have() {
        let (page, entry) = full();
        let short = LintPage {
            platforms: Vec::new(),
            replaces: BTreeMap::new(),
            sources: Vec::new(),
            credit: None,
            evidence: Vec::new(),
            ..page
        }
        .markdown(&entry);
        assert!(short.contains("Platforms: all."), "{short}");
        assert!(
            short.ends_with("kql_where_not_first = \"off\"\n```\n"),
            "{short}"
        );
    }

    #[test]
    fn a_case_and_a_lint_that_is_off_say_their_level() {
        let (page, mut entry) = full();
        entry.summary = Some("The catalogue's sentence.".to_owned());
        entry.level = Level::Off;
        entry.cases = vec![super::super::lints::Case {
            when: "the table is new".to_owned(),
            level: Level::Info,
            engine_note: false,
            no_visibility: false,
        }];
        let text = page.markdown(&entry);
        assert!(text.contains("\n\nThe catalogue's sentence.\n\n"), "{text}");
        assert!(
            text.contains("Severity: off, or info when the table is new. Group"),
            "{text}"
        );
        assert!(text.contains("kql_where_not_first = \"info\""), "{text}");
    }

    #[test]
    fn a_page_is_found_by_its_code_and_has_an_address() {
        assert!(all().is_sorted_by(|a, b| a.code < b.code));
        for lint in all() {
            assert_eq!(page(&lint.code), Some(lint));
            assert!(markdown(&lint.code).is_some(), "{}", lint.code);
            let entry = CATALOGUE.lint(&lint.code).unwrap();
            assert!(!summary(entry).is_empty(), "{}", lint.code);
        }
        assert_eq!(
            address("kql_where_not_first").as_deref(),
            Some("https://opentide.org/docs/cli/lint-rules/kql_where_not_first/")
        );
        for code in ["", "vocab_unknown", "no_such_code"] {
            assert_eq!(page(code), None, "{code}");
            assert_eq!(address(code), None, "{code}");
            assert_eq!(markdown(code), None, "{code}");
        }
    }

    #[test]
    fn a_page_names_platforms_that_exist() {
        for lint in all() {
            for id in &lint.platforms {
                assert!(
                    PLATFORMS.iter().any(|platform| platform.id == id),
                    "{}: {id}",
                    lint.code
                );
            }
        }
    }

    #[test]
    fn a_lint_from_an_ade_class_credits_the_framework() {
        for code in FROM_ADE {
            if let Some(page) = page(code) {
                assert!(credits_ade(page), "{code} lost its credit");
            }
        }
        let (mut page, _) = full();
        assert!(!credits_ade(&page));
        page.credit = Some(
            "The [Adversarial Detection Engineering framework]\
             (https://github.com/Adversarial-Detection-Engineering/x) \
             by Nikolas Bielski and Daniel Koifman (MIT licence)."
                .to_owned(),
        );
        assert!(credits_ade(&page));
    }
}
