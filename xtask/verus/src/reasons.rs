//! Reasons written next to the code they excuse, and the budget that counts them.
//!
//! One form for every check that lets code say "not here, because …" (#5275, #5255): a comment on
//! a line of its own, directly above what it excuses, with a cause from the check's fixed list.
//!
//! ```text
//! // unproved(vendor): only Splunk's own tests say which macros it expands
//! // unproved(pending #5277)
//! ```
//!
//! [`read`] finds them, and says what is wrong with one that does not read. A reason goes on over
//! the next plain comment lines. What the comment excuses is for the check to say: this module
//! knows a tag, its causes and the text.
//!
//! [`over_budget`] holds each crate's number of reasons to a table of the check's own file. The two
//! are equal or the check fails: a number that rises is raised by hand, in the change that adds the
//! reason, and one that falls is written down ([`lower`]), so that it cannot rise again unseen.

use proc_macro2::{TokenStream, TokenTree};
use std::collections::{BTreeMap, BTreeSet};

/// The fewest words a reason has: fewer name a feeling, not a cause.
const FEWEST_WORDS: usize = 3;

/// What one check reads: `// <tag>(<cause>): <reason>`.
#[derive(Debug, Clone, Copy)]
pub struct Form<'a> {
    /// The word before the bracket.
    pub tag: &'a str,
    /// The causes it takes.
    pub causes: &'a [&'a str],
    /// Whether `pending #N`, the open issue that will answer, is a cause too. It needs no reason.
    pub pending: bool,
    /// What opens a comment: `//`, or `#` in Python.
    pub comment: &'a str,
}

/// Why, as its check's list has it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Cause {
    /// One of [`Form::causes`].
    Named(String),
    /// `pending #N`.
    Pending(u32),
}

/// A reason that reads.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Reason {
    /// The line of its tag, from 1.
    pub line: usize,
    /// The last line of its text.
    pub last_line: usize,
    /// Its cause.
    pub cause: Cause,
    /// Its text, on one line; empty only for [`Cause::Pending`].
    pub text: String,
}

/// A comment with the tag that does not read.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Unreadable {
    /// Its line, from 1.
    pub line: usize,
    /// What is wrong, and the form.
    pub message: String,
}

/// The lines of Rust `text` that begin inside a literal, for [`read`]: a comment written there is
/// the literal's text. None when `text` does not lex.
#[must_use]
pub fn lines_in_literals(text: &str) -> BTreeSet<usize> {
    fn collect(tokens: TokenStream, lines: &mut BTreeSet<usize>) {
        for token in tokens {
            match token {
                TokenTree::Group(group) => collect(group.stream(), lines),
                TokenTree::Literal(literal) => {
                    let span = literal.span();
                    lines.extend(span.start().line + 1..=span.end().line);
                }
                TokenTree::Ident(_) | TokenTree::Punct(_) => {}
            }
        }
    }
    let mut lines = BTreeSet::new();
    if let Ok(tokens) = text.parse::<TokenStream>() {
        collect(tokens, &mut lines);
    }
    lines
}

/// Every comment of `text` with the form's tag, in order, but for those on a line of `skip`
/// ([`lines_in_literals`]).
///
/// A near miss is unreadable, never passed over: `// unproved: ..`, `// Unproved(..)`, or the
/// comment after code.
#[must_use]
pub fn read(
    text: &str,
    form: &Form<'_>,
    skip: &BTreeSet<usize>,
) -> Vec<Result<Reason, Unreadable>> {
    let mut found = Vec::new();
    let mut lines = (1..)
        .zip(text.lines())
        .filter(|(at, _)| !skip.contains(at))
        .peekable();
    while let Some((at, line)) = lines.next() {
        let Some(comment) = plain_comment(line, form) else {
            if trails(line, form) {
                found.push(Err(Unreadable {
                    line: at,
                    message: format!(
                        "`{} {}(` goes on a line of its own, above what it excuses",
                        form.comment, form.tag
                    ),
                }));
            }
            continue;
        };
        let rest = match tagged(comment, form) {
            Tagged::No => continue,
            Tagged::NearMiss => {
                found.push(Err(Unreadable {
                    line: at,
                    message: format!("`{comment}`: {}", expected(form)),
                }));
                continue;
            }
            Tagged::Yes(rest) => rest,
        };
        let mut words = rest.to_owned();
        let mut last = at;
        while let Some((next, line)) = lines.peek()
            && *next == last + 1
            && let Some(more) = plain_comment(line, form)
            && matches!(tagged(more, form), Tagged::No)
        {
            words.push(' ');
            words.push_str(more);
            last = *next;
            lines.next();
        }
        found.push(
            parse(&words, form)
                .map(|(cause, text)| Reason {
                    line: at,
                    last_line: last,
                    cause,
                    text,
                })
                .map_err(|wrong| Unreadable {
                    line: at,
                    message: format!("`{}({words}`: {wrong}; {}", form.tag, expected(form)),
                }),
        );
    }
    found
}

/// The text of a line that is a plain comment and nothing else: no doc comment, whose text is the
/// reader's.
fn plain_comment<'t>(line: &'t str, form: &Form<'_>) -> Option<&'t str> {
    let rest = line.trim_start().strip_prefix(form.comment)?;
    (!rest.starts_with(['/', '!'])).then(|| rest.trim())
}

/// Whether a comment opens with the tag.
enum Tagged<'t> {
    /// It does not, or goes on as a sentence does.
    No,
    /// It means to, and is not written so.
    NearMiss,
    /// With `<tag>(`, and what follows.
    Yes(&'t str),
}

fn tagged<'t>(comment: &'t str, form: &Form<'_>) -> Tagged<'t> {
    let Some((word, rest)) = comment.split_at_checked(form.tag.len()) else {
        return Tagged::No;
    };
    if !word.eq_ignore_ascii_case(form.tag) {
        return Tagged::No;
    }
    match rest.strip_prefix('(') {
        Some(rest) if word == form.tag => Tagged::Yes(rest),
        _ if rest.is_empty() || rest.trim_start().starts_with(['(', ':', '[', '{']) => {
            Tagged::NearMiss
        }
        _ => Tagged::No,
    }
}

/// Whether the tag's comment stands after code. A quote before it may be a string's, whose text is
/// no comment.
fn trails(line: &str, form: &Form<'_>) -> bool {
    !line.trim_start().starts_with(form.comment)
        && line
            .split_once(&format!("{} {}(", form.comment, form.tag))
            .is_some_and(|(code, _)| !code.contains(['"', '`']))
}

/// `<cause>): <reason>`, or what is wrong with it.
fn parse(words: &str, form: &Form<'_>) -> Result<(Cause, String), String> {
    let (cause, rest) = words
        .split_once(')')
        .ok_or_else(|| "the bracket is not closed".to_owned())?;
    let cause = cause.trim();
    let cause = match cause.strip_prefix("pending").filter(|_| form.pending) {
        Some(issue) => issue
            .trim()
            .strip_prefix('#')
            .and_then(|number| number.parse::<u32>().ok())
            .filter(|&number| number > 0)
            .map(Cause::Pending)
            .ok_or_else(|| "`pending` names no issue".to_owned())?,
        None if form.causes.contains(&cause) => Cause::Named(cause.to_owned()),
        None => return Err(format!("`{cause}` is no cause")),
    };
    let text = match rest.strip_prefix(':') {
        Some(text) => text.trim().to_owned(),
        None if rest.trim().is_empty() => String::new(),
        None => return Err("a `:` goes between the cause and the reason".to_owned()),
    };
    if matches!(cause, Cause::Named(_)) && text.split_whitespace().count() < FEWEST_WORDS {
        return Err("it gives no reason".to_owned());
    }
    Ok((cause, text))
}

/// The form in words, for a message.
fn expected(form: &Form<'_>) -> String {
    let pending = if form.pending {
        format!(", or `{} {}(pending #N)`", form.comment, form.tag)
    } else {
        String::new()
    };
    format!(
        "write `{} {}(<cause>): <reason>`{pending}, with a cause of: {}",
        form.comment,
        form.tag,
        form.causes.join(", ")
    )
}

/// Where the number of reasons of a crate is not the one its budget gives, with what to do; a crate
/// without a budget has 0. `table` names the table, as `[functions.no] of xtask/verus.toml`.
#[must_use]
pub fn over_budget(
    budget: &BTreeMap<String, usize>,
    counts: &BTreeMap<String, usize>,
    table: &str,
) -> Vec<String> {
    let mut names: Vec<&String> = budget.keys().chain(counts.keys()).collect();
    names.sort();
    names.dedup();
    names
        .into_iter()
        .filter_map(|name| {
            let allowed = budget.get(name).copied();
            let count = counts.get(name).copied().unwrap_or(0);
            match allowed {
                Some(0) => Some(format!(
                    "{name}: a budget of 0 is no line: remove it from {table}"
                )),
                _ if count > allowed.unwrap_or(0) => Some(format!(
                    "{name}: {count} reasons, and {table} allows {}: remove one, or raise the \
                     budget in the same change and say why in the pull request",
                    allowed.unwrap_or(0)
                )),
                Some(allowed) if count < allowed => Some(format!(
                    "{name}: {count} reasons, and {table} still allows {allowed}: lower it"
                )),
                _ => None,
            }
        })
        .collect()
}

/// The TOML `text` with each `crate = count` line of the table `header` (`[functions.no]`) lowered
/// to its count, and without the lines of a crate that has none left. Never raises a line and never
/// adds one.
#[must_use]
pub fn lower(text: &str, header: &str, counts: &BTreeMap<String, usize>) -> String {
    let mut inside = false;
    let mut out = String::with_capacity(text.len());
    for line in text.split_inclusive('\n') {
        let bare = line.trim();
        if bare.starts_with('[') {
            inside = bare == header;
        } else if inside
            && let Some((name, rest)) = bare.split_once('=')
            && let Ok(allowed) = rest
                .split_once('#')
                .map_or(rest, |(number, _)| number)
                .trim()
                .parse::<usize>()
        {
            let name = name.trim().trim_matches('"');
            let count = counts.get(name).copied().unwrap_or(0);
            if count == 0 {
                continue;
            }
            if let Some((key, value)) = line.split_once('=') {
                // Past the `=`: a crate's name may hold a digit.
                let lowered = count.min(allowed).to_string();
                let value = value.replacen(&allowed.to_string(), &lowered, 1);
                out.push_str(&format!("{key}={value}"));
                continue;
            }
        }
        out.push_str(line);
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    const FORM: Form<'_> = Form {
        tag: "unproved",
        causes: &["vendor", "library"],
        pending: true,
        comment: "//",
    };

    const NONE: BTreeSet<usize> = BTreeSet::new();

    fn named(line: usize, last_line: usize, cause: &str, text: &str) -> Reason {
        Reason {
            line,
            last_line,
            cause: Cause::Named(cause.to_owned()),
            text: text.to_owned(),
        }
    }

    fn counts(of: &[(&str, usize)]) -> BTreeMap<String, usize> {
        of.iter()
            .map(|&(name, count)| (name.to_owned(), count))
            .collect()
    }

    #[test]
    fn a_reason_reads_over_its_lines_and_ends_at_code_a_doc_comment_or_the_next_reason() {
        let text = "/// Docs.\n    // unproved(vendor): only Splunk knows\n    //   which macros it takes\n    fn f() {}\n// unproved(library): serde reads the text\n// unproved(pending #12)\n/// Docs.\nfn g() {}\n";
        assert_eq!(
            read(text, &FORM, &NONE),
            [
                Ok(named(
                    2,
                    3,
                    "vendor",
                    "only Splunk knows which macros it takes"
                )),
                Ok(named(5, 5, "library", "serde reads the text")),
                Ok(Reason {
                    line: 6,
                    last_line: 6,
                    cause: Cause::Pending(12),
                    text: String::new(),
                }),
            ]
        );
    }

    #[test]
    fn another_language_has_another_comment() {
        let python = Form {
            tag: "uncovered",
            causes: &["platform"],
            pending: false,
            comment: "#",
        };
        assert_eq!(
            read(
                "x = 1\n# uncovered(platform): runs on Windows only\n",
                &python,
                &NONE
            ),
            [Ok(named(2, 2, "platform", "runs on Windows only"))]
        );
        let [Err(wrong)] = &read("# uncovered(pending #1)\n", &python, &NONE)[..] else {
            panic!("`pending` is a cause of the forms that say so");
        };
        assert!(
            wrong.message.contains("`pending #1` is no cause"),
            "{wrong:?}"
        );
        assert!(!wrong.message.contains("pending #N"), "{wrong:?}");
    }

    #[test]
    fn what_does_not_read_is_named_never_passed_over() {
        for (text, says) in [
            (
                "// unproved(network): it calls the vendor",
                "`network` is no cause",
            ),
            ("// unproved(vendor)", "it gives no reason"),
            ("// unproved(vendor): too hard", "it gives no reason"),
            (
                "// unproved(vendor) only the vendor knows",
                "a `:` goes between",
            ),
            (
                "// unproved(vendor: only the vendor knows",
                "the bracket is not closed",
            ),
            ("// unproved(pending): later on this year", "names no issue"),
            ("// unproved(pending #0)", "names no issue"),
            ("// unproved(pending 12)", "names no issue"),
            (
                "// unproved: only the vendor knows",
                "write `// unproved(<cause>)",
            ),
            (
                "// unproved (vendor): only the vendor knows",
                "write `// unproved(",
            ),
            (
                "// Unproved(vendor): only the vendor knows",
                "write `// unproved(",
            ),
            ("// unproved", "write `// unproved("),
            (
                "let x = 1; // unproved(vendor): only the vendor knows",
                "a line of its own",
            ),
        ] {
            let [Err(wrong)] = &read(text, &FORM, &NONE)[..] else {
                panic!("{text} reads");
            };
            assert_eq!(wrong.line, 1);
            assert!(wrong.message.contains(says), "{text}: {}", wrong.message);
        }
    }

    #[test]
    fn three_words_are_a_reason() {
        assert_eq!(
            read("// unproved(vendor): vendor alone knows", &FORM, &NONE),
            [Ok(named(1, 1, "vendor", "vendor alone knows"))]
        );
    }

    #[test]
    fn a_doc_comment_a_string_and_another_word_are_no_reason() {
        for text in [
            "/// unproved(vendor): a doc comment says how",
            "//! // unproved(vendor): so does this one",
            "let s = \"// unproved(vendor): in a string\";",
            "// unproved functions are counted below",
            "// unprovedly(x) is another word",
            "// see // unproved(vendor): the form in a comment",
        ] {
            assert_eq!(read(text, &FORM, &NONE), [], "{text}");
        }
    }

    #[test]
    fn a_sample_in_a_literal_is_the_literals_text() {
        let text = "const SAMPLE: &str = r#\"\n// unproved(nonsense)\nfn f() {}\n\"#;\n// unproved(vendor): only the vendor knows\nfn g() {}\n";
        let inside = lines_in_literals(text);
        assert_eq!(inside, BTreeSet::from([2, 3, 4]));
        assert_eq!(
            read(text, &FORM, &inside),
            [Ok(named(5, 5, "vendor", "only the vendor knows"))]
        );
        assert_eq!(read(text, &FORM, &NONE).len(), 2);
    }

    #[test]
    fn a_reason_ends_at_the_next_one_even_a_near_miss() {
        let text = "// unproved(vendor): only the vendor knows\n// unproved: and this\n";
        let [Ok(reason), Err(wrong)] = &read(text, &FORM, &NONE)[..] else {
            panic!("two comments");
        };
        assert_eq!((reason.last_line, wrong.line), (1, 2));
    }

    #[test]
    fn a_count_and_its_budget_are_equal_or_said() {
        let budget = counts(&[("a", 2), ("b", 2), ("c", 2), ("gone", 1), ("zero", 0)]);
        let found = over_budget(
            &budget,
            &counts(&[("a", 2), ("b", 3), ("c", 1), ("new", 1)]),
            "[t] of f.toml",
        );
        let says: Vec<_> = found.iter().map(|p| p.split(',').next().unwrap()).collect();
        assert_eq!(
            says,
            [
                "b: 3 reasons",
                "c: 1 reasons",
                "gone: 0 reasons",
                "new: 1 reasons",
                "zero: a budget of 0 is no line: remove it from [t] of f.toml"
            ]
        );
        assert!(found[0].contains("allows 2: remove one, or raise"));
        assert!(found[1].contains("still allows 2: lower it"));
        assert!(found[3].contains("allows 0"));
    }

    #[test]
    fn lowering_never_raises_a_line_adds_one_or_leaves_the_table() {
        let text = "[other]\na = 9\n\n[t]\n# why\na = 5 # five\ns1ql = 11\nb = 2\n\"c\" = 1\ngone = 4\n\n[after]\nb = 9\n";
        assert_eq!(
            lower(
                text,
                "[t]",
                &counts(&[("a", 3), ("s1ql", 1), ("b", 7), ("c", 1), ("new", 1)])
            ),
            "[other]\na = 9\n\n[t]\n# why\na = 3 # five\ns1ql = 1\nb = 2\n\"c\" = 1\n\n[after]\nb = 9\n"
        );
    }
}
