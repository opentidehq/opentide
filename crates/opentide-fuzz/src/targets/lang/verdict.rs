//! What a generator knows of the text it drew, held against the engine's
//! findings (#3602): a drawn text is a query whose errors are known in advance.
//!
//! The target's other checks hold for an engine that finds nothing, or that
//! finds an error in every text, as well as for the real one: ranges in the
//! text, tokens tiling it, a format that re-parses. A generator that writes
//! from the engine's own catalogue and grammar knows more: which of its draws
//! are clean and which have the one [`Flaw`] it put in. So a check that refuses
//! what is valid, or one that no longer finds the flaw, fails the replay.
//!
//! - `yara_drawn`: a YARA file with no flaw has no error under the setting it
//!   was drawn for, but Bitdefender's ASCII check on a file drawn to have a
//!   character outside ASCII ([`yara::Drawn::non_ascii`]) and the profile's
//!   refusal of the YARA-X-only syntax a file is drawn to slip in
//!   ([`yara::Drawn::yara_x`], which then has that error); a file with a flaw
//!   has an error of that flaw ([`yara_flaw_codes`]). The generator holds its
//!   own rates over 10,000 fixed draws a profile (`rule_validity.rs`); this
//!   holds every draw, the fuzzer's included.

use opentide_analysis::LanguageId;
use opentide_core::{Diagnostic, Severity, codes};

use super::Setting;
use crate::generate::query::combine::Flaw;
use crate::generate::query::yara;
use crate::known;

/// A query a generating target drew, and what its generator knows of it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Drawn {
    /// The query.
    pub text: String,
    /// What is known of its errors.
    known: Known,
}

/// What a generator knows of the errors of its draw.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Known {
    /// Nothing: the generator does not say.
    Nothing,
    /// A YARA file: its flaw, whether it may have a character outside ASCII
    /// under the Bitdefender profile, and whether it writes YARA-X-only syntax
    /// under a profile that refuses it.
    Yara {
        flaw: Option<Flaw>,
        non_ascii: bool,
        yara_x: bool,
    },
}

impl From<String> for Drawn {
    fn from(text: String) -> Self {
        Self {
            text,
            known: Known::Nothing,
        }
    }
}

impl From<yara::Drawn> for Drawn {
    fn from(drawn: yara::Drawn) -> Self {
        Self {
            text: drawn.text,
            known: Known::Yara {
                flaw: drawn.flaw,
                non_ascii: drawn.non_ascii,
                yara_x: drawn.yara_x,
            },
        }
    }
}

impl Drawn {
    /// Holds the engine's findings on the text, under `setting` (the one it was
    /// drawn for), to what the generator knows.
    pub fn hold(&self, language: LanguageId, setting: &Setting) {
        if self.known == Known::Nothing {
            return;
        }
        let Some(engine) = opentide_analysis::engines::engine(language) else {
            return;
        };
        let found = engine.analyze_for(&self.text, &setting.engine());
        if let Some(fault) = self.fault(&found.diagnostics) {
            known::fail(
                fault.0,
                &format!(
                    "{}: {}\n  drawn for {:?}: `{}`",
                    fault.0,
                    fault.1,
                    setting.platform,
                    self.text.escape_debug()
                ),
            );
        }
    }

    /// What is wrong with `diagnostics` for this draw: the check's code and
    /// why; `None` when they are what the generator knows.
    fn fault(&self, diagnostics: &[Diagnostic]) -> Option<(&'static str, String)> {
        let errors: Vec<&str> = diagnostics
            .iter()
            .filter(|d| d.severity == Severity::Error)
            .map(|d| d.code.as_str())
            .collect();
        match self.known {
            Known::Nothing => None,
            Known::Yara {
                flaw,
                non_ascii,
                yara_x,
            } => yara_fault(&errors, flaw, non_ascii, yara_x).map(|fault| ("yara_drawn", fault)),
        }
    }
}

/// What is wrong with the `errors` of a YARA file drawn with `flaw`, that may
/// have a character outside ASCII (`non_ascii`) and that slips YARA-X-only
/// syntax into a profile that refuses it (`yara_x`).
fn yara_fault(
    errors: &[&str],
    flaw: Option<Flaw>,
    non_ascii: bool,
    yara_x: bool,
) -> Option<String> {
    if yara_x && !errors.contains(&codes::YARA_X_ONLY_SYNTAX) {
        return Some(format!(
            "a file drawn with YARA-X-only syntax for a profile that refuses it has no `{}`, but {errors:?}",
            codes::YARA_X_ONLY_SYNTAX
        ));
    }
    if let Some(flaw) = flaw {
        let of_flaw = yara_flaw_codes(flaw);
        return (!errors.iter().any(|code| of_flaw.contains(code))).then(|| {
            format!(
                "a file drawn with the flaw {flaw:?} has none of its errors {of_flaw:?}, but {errors:?}"
            )
        });
    }
    let unexpected: Vec<&str> = errors
        .iter()
        .copied()
        .filter(|code| {
            !(non_ascii && *code == codes::BITDEFENDER_YARA_ASCII
                || yara_x && *code == codes::YARA_X_ONLY_SYNTAX)
        })
        .collect();
    (!unexpected.is_empty()).then(|| format!("a file drawn with no flaw has errors {unexpected:?}"))
}

/// The errors a YARA file with `flaw` has one of: what the generator writes for
/// it (`generate/query/yara.rs`). A missing argument is an `include` (the file
/// level's place for it, which every draw reaches first); an unknown name an
/// import of a module nothing defines (and the identifiers that read it), or a
/// string no rule defines; an empty list an empty text string (YARA-X's parser
/// refuses it), an empty `of` tuple, or a hex string with no byte.
fn yara_flaw_codes(flaw: Flaw) -> &'static [&'static str] {
    match flaw {
        Flaw::MissingArgument => &[codes::YARA_INCLUDE],
        Flaw::UnknownName => &[
            codes::YARA_UNKNOWN_MODULE,
            codes::YARA_UNDEFINED_STRING,
            codes::YARA_UNDEFINED_IDENTIFIER,
        ],
        Flaw::EmptyList => &[codes::YARA_PARSE_ERROR, codes::YARA_HEX_STRING],
    }
}

#[cfg(test)]
mod tests {
    use arbitrary::Unstructured;
    use opentide_core::Diagnostic;

    use super::*;

    fn error(code: &str) -> Diagnostic {
        Diagnostic::error(code, "m", opentide_core::Range::point(0, 0))
    }

    fn yara(flaw: Option<Flaw>, non_ascii: bool) -> Drawn {
        Drawn {
            text: String::new(),
            known: Known::Yara {
                flaw,
                non_ascii,
                yara_x: false,
            },
        }
    }

    /// A clean draw with an error, a flawed one without its error, are each
    /// reported; Bitdefender's ASCII error is a draw's that may have it, and a
    /// warning is never one; a text the generator says nothing of is not held.
    #[test]
    fn a_draw_whose_errors_are_not_what_its_generator_knows_is_reported() {
        let clean = yara(None, false);
        assert_eq!(clean.fault(&[]), None);
        assert_eq!(
            clean.fault(&[Diagnostic::warning(
                "yara_slow_pattern",
                "m",
                opentide_core::Range::point(0, 0)
            )]),
            None
        );
        assert!(clean.fault(&[error(codes::YARA_TYPE)]).is_some());
        assert!(
            clean
                .fault(&[error(codes::BITDEFENDER_YARA_ASCII)])
                .is_some()
        );
        let ascii = yara(None, true);
        assert_eq!(ascii.fault(&[error(codes::BITDEFENDER_YARA_ASCII)]), None);
        assert!(ascii.fault(&[error(codes::YARA_TYPE)]).is_some());
        for (flaw, code) in [
            (Flaw::MissingArgument, codes::YARA_INCLUDE),
            (Flaw::UnknownName, codes::YARA_UNKNOWN_MODULE),
            (Flaw::UnknownName, codes::YARA_UNDEFINED_STRING),
            (Flaw::EmptyList, codes::YARA_PARSE_ERROR),
            (Flaw::EmptyList, codes::YARA_HEX_STRING),
        ] {
            let flawed = yara(Some(flaw), false);
            assert_eq!(
                flawed.fault(&[error(code), error(codes::YARA_TYPE)]),
                None,
                "{flaw:?}"
            );
            assert!(flawed.fault(&[]).is_some(), "{flaw:?}");
            assert!(
                flawed.fault(&[error(codes::YARA_TYPE)]).is_some(),
                "{flaw:?}"
            );
        }
        // A slip into YARA-X-only syntax has its error, and may have no other.
        let slip = Drawn {
            text: String::new(),
            known: Known::Yara {
                flaw: None,
                non_ascii: false,
                yara_x: true,
            },
        };
        assert_eq!(slip.fault(&[error(codes::YARA_X_ONLY_SYNTAX)]), None);
        assert!(slip.fault(&[]).is_some());
        assert!(
            slip.fault(&[error(codes::YARA_X_ONLY_SYNTAX), error(codes::YARA_TYPE)])
                .is_some()
        );
        assert!(clean.fault(&[error(codes::YARA_X_ONLY_SYNTAX)]).is_some());
        let nothing = Drawn::from("rule".to_owned());
        assert_eq!(nothing.fault(&[error(codes::YARA_TYPE)]), None);
    }

    /// Every draw of a fixed spread, under each platform, is what its
    /// generator knows, flawed ones among them: the check has no false
    /// positive on what the generator writes.
    #[test]
    fn the_yara_draws_are_what_the_generator_knows() {
        let mut flawed = 0;
        for platform in super::super::platforms(LanguageId::Yara) {
            let setting = Setting {
                platform,
                profile: opentide_highlight::Profile::File,
                stack: None,
            };
            for seed in 0..300u64 {
                // 64 to 576 bytes of a splitmix-like stream, from the seed.
                let mut state = seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ 0x3602;
                let bytes: Vec<u8> = (0..64 + seed % 513)
                    .map(|_| {
                        state ^= state << 13;
                        state ^= state >> 7;
                        state ^= state << 17;
                        state.to_le_bytes()[0]
                    })
                    .collect();
                let drawn = Drawn::from(yara::drawn_for(&mut Unstructured::new(&bytes), platform));
                if matches!(drawn.known, Known::Yara { flaw: Some(_), .. }) {
                    flawed += 1;
                }
                drawn.hold(LanguageId::Yara, &setting);
            }
        }
        assert!(flawed >= 30, "{flawed}");
    }
}
