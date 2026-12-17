//! What a language target's engine answers for one input: the value a known
//! seed's expected file holds (`crate::expected`).
//!
//! The replay's checks hold the shape of an answer on every input; a known seed
//! holds one input's answer itself, so a mutant that changes one check's
//! verdict on one construct (a finding's code, severity, place or message, a
//! token's role, a hover, the labels completion offers) fails the replay. Only
//! what the input decides is in it: no time, no counter, no path.

use opentide_core::{Diagnostic, Range};
use opentide_highlight::{HighlightToken, Profile};
use serde::Serialize;

use super::Reading;

/// One input's answer.
#[derive(Debug, Serialize)]
pub struct Answer {
    /// What the input's first bytes draw.
    pub setting: Drawn,
    /// The query the engine was asked about.
    pub text: String,
    /// The analysis's findings under the setting, in its order.
    pub diagnostics: Vec<Finding>,
    /// The highlight tokens: `"<range> <capture>"`, in order.
    pub tokens: Vec<String>,
    /// Hover and signature help at each offset the expected file asks them at
    /// (its `at`).
    pub at: Vec<Asked>,
    /// What completion offers at each offset the expected file asks it at (its
    /// `complete`: a list of every function is long, so it is asked apart).
    pub complete: Vec<Offered>,
}

/// The setting, as text.
#[derive(Debug, Serialize)]
pub struct Drawn {
    /// The platform, or `""`.
    pub platform: &'static str,
    /// `file`, `search` or `rule`.
    pub profile: &'static str,
    /// The Elastic stack, if one was drawn.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub stack: Option<&'static str>,
}

/// One finding.
#[derive(Debug, Serialize)]
pub struct Finding {
    /// Its code.
    pub code: String,
    /// Its severity.
    pub severity: &'static str,
    /// Where it is: `line:character-line:character`, UTF-16 characters from 0.
    pub range: String,
    /// What it says.
    pub message: String,
    /// What it suggests, if anything.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub suggestion: Option<String>,
}

/// Hover and signature help at one offset.
#[derive(Debug, Serialize)]
pub struct Asked {
    /// The byte offset the expected file names (asked at the character
    /// boundary at or before it, within the text).
    pub offset: usize,
    /// The hover's Markdown, if any.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub hover: Option<String>,
    /// The active signature and parameter: `"<label> [<parameter>]"`.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub signature: Option<String>,
}

/// What completion offers at one offset.
#[derive(Debug, Serialize)]
pub struct Offered {
    /// The byte offset, as [`Asked::offset`].
    pub offset: usize,
    /// Each item: `"<label> (<kind>)"`, in its order.
    pub items: Vec<String>,
}

/// `range` as `line:character-line:character`.
fn place(range: Range) -> String {
    format!(
        "{}:{}-{}:{}",
        range.start.line, range.start.character, range.end.line, range.end.character
    )
}

fn profile(profile: Profile) -> &'static str {
    match profile {
        Profile::File => "file",
        Profile::Search => "search",
        Profile::Rule => "rule",
    }
}

fn finding(diagnostic: &Diagnostic) -> Finding {
    Finding {
        code: diagnostic.code.clone(),
        severity: diagnostic.severity.as_str(),
        range: place(diagnostic.range),
        message: diagnostic.message.clone(),
        suggestion: diagnostic.suggestion.clone(),
    }
}

fn token(token: &HighlightToken) -> String {
    format!("{} {}", place(token.range), token.capture)
}

/// Where the positional requests are asked: hover and signature help at each of
/// `at`, completion at each of `complete` (byte offsets of the query).
#[derive(Clone, Copy, Debug, Default)]
pub struct Offsets<'a> {
    /// Hover and signature help.
    pub at: &'a [usize],
    /// Completion.
    pub complete: &'a [usize],
}

/// The answer of `reading`'s engine under its setting, with the positional
/// requests at `offsets`; `None` for a language with no engine.
#[must_use]
pub fn of(reading: &Reading, offsets: Offsets<'_>) -> Option<Answer> {
    let engine = opentide_analysis::engines::engine(reading.language)?;
    let setting = reading.setting.engine();
    let text = reading.text.as_str();
    let found = engine.analyze_for(text, &setting);
    let place = |offset: usize| text.floor_char_boundary(offset.min(text.len()));
    let at = offsets
        .at
        .iter()
        .map(|&offset| Asked {
            offset,
            hover: engine.hover(text, place(offset), &setting),
            signature: engine
                .signature_help(text, place(offset), &setting)
                .and_then(|help| {
                    let active = usize::try_from(help.active_signature).ok()?;
                    help.signatures
                        .get(active)
                        .map(|signature| format!("{} [{}]", signature.label, help.active_parameter))
                }),
        })
        .collect();
    let complete = offsets
        .complete
        .iter()
        .map(|&offset| Offered {
            offset,
            items: engine
                .completions(text, place(offset), &setting)
                .iter()
                .map(|item| format!("{} ({})", item.label, item.kind))
                .collect(),
        })
        .collect();
    Some(Answer {
        setting: Drawn {
            platform: reading.setting.platform,
            profile: profile(reading.setting.profile),
            stack: reading.setting.stack,
        },
        text: reading.text.clone(),
        diagnostics: found.diagnostics.iter().map(finding).collect(),
        tokens: found.tokens.iter().map(token).collect(),
        at,
        complete,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::targets::lang::{reading, rendered};

    /// A text's answer is its engine's under the setting its bytes draw: the
    /// findings with their code, severity, place and message, the tokens with
    /// their role, and hover and completion where asked.
    #[test]
    fn the_answer_is_the_engines_under_the_drawn_setting() {
        // Mode 0 (text), platform 1 (`sentinel`), profile 0, stack 0.
        let read = reading("kql", b"\x00\x01\x00\x00NoSuchTable | take 1").expect("kql");
        assert_eq!(read.setting.platform, "sentinel");
        let answer = of(
            &read,
            Offsets {
                at: &[0, 14, 999],
                complete: &[20, 999],
            },
        )
        .expect("an engine");
        assert_eq!(answer.setting.platform, "sentinel");
        assert_eq!(answer.setting.profile, "file");
        assert_eq!(answer.setting.stack, None);
        assert_eq!(answer.text, "NoSuchTable | take 1");
        let codes: Vec<(&str, &str, &str)> = answer
            .diagnostics
            .iter()
            .map(|f| (f.code.as_str(), f.severity, f.range.as_str()))
            .collect();
        assert!(
            codes.iter().any(|(_, _, range)| *range == "0:0-0:11"),
            "the unknown table is a finding over its name: {codes:?}"
        );
        assert!(
            answer.tokens.iter().any(|t| t.starts_with("0:14-0:18 ")),
            "`take` is a token: {:?}",
            answer.tokens
        );
        assert_eq!(
            answer.at.iter().map(|a| a.offset).collect::<Vec<_>>(),
            [0, 14, 999]
        );
        // Past the end is asked at the end.
        assert_eq!(
            answer.complete.iter().map(|c| c.offset).collect::<Vec<_>>(),
            [20, 999]
        );
        assert_eq!(answer.complete[0].items, answer.complete[1].items);
        assert!(!answer.complete[0].items.is_empty());
        assert!(
            answer.complete[0]
                .items
                .iter()
                .all(|item| item.ends_with(')')),
            "{:?}",
            answer.complete[0].items
        );
        // `take` has a hover.
        assert!(answer.at[1].hover.is_some(), "{:?}", answer.at[1]);
        // The same bytes, the same answer, as JSON.
        let again = of(
            &read,
            Offsets {
                at: &[0, 14, 999],
                complete: &[20, 999],
            },
        )
        .expect("an engine");
        assert_eq!(
            serde_json::to_value(&answer).ok(),
            serde_json::to_value(&again).ok()
        );
        // And the rendered text is the reading's.
        assert_eq!(
            rendered("kql", b"\x00\x01\x00\x00NoSuchTable | take 1").map(|r| r.text),
            Some(answer.text)
        );
    }

    /// The setting is read whole: ES|QL's stack and a profile other than a file.
    #[test]
    fn the_answer_names_the_profile_and_the_stack() {
        // Mode 0, platform 1 (`elastic`), profile 2 (rule), stack 2 (`9.1`).
        let read = reading("esql", b"\x00\x01\x02\x02FROM logs-*").expect("esql");
        let answer = of(&read, Offsets::default()).expect("an engine");
        assert_eq!(answer.setting.platform, "elastic");
        assert_eq!(answer.setting.profile, "rule");
        assert_eq!(answer.setting.stack, Some("9.1"));
        assert!(answer.at.is_empty() && answer.complete.is_empty());
        let read = reading("esql", b"\x00\x00\x01\x00FROM a").expect("esql");
        assert_eq!(
            of(&read, Offsets::default())
                .expect("an engine")
                .setting
                .profile,
            "search"
        );
    }

    #[test]
    fn a_place_is_its_start_and_end() {
        use opentide_core::Position;
        let range = Range {
            start: Position {
                line: 1,
                character: 2,
            },
            end: Position {
                line: 3,
                character: 14,
            },
        };
        assert_eq!(place(range), "1:2-3:14");
    }
}
