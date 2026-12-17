//! What a generator promises of a query it drew with nothing wrong in it: that it
//! parses (#3604), for YARA that it has no error at all (#3602), and for CQL
//! that it has none of the errors its generator keeps out (#3603).
//!
//! The other checks of a language target hold for an engine that rejects every
//! query (a parse that loses `field: (a or b)`'s list still tiles its tokens and
//! keeps its text). A generator writes the language, and draws, before the
//! query, whether it has a slip (Kibana KQL: a dangling operator, an unclosed
//! parenthesis or quote, a field with no value). One drawn none is a query the
//! grammar accepts, so a syntax error in it is the parser's bug, or the
//! generator's: either way a finding.
//!
//! Only the generators whose clean draws all parse are held: Kibana KQL's (none
//! of 18,720 clean draws of random bytes, nor of the nightly's corpus, has a
//! syntax error), Datadog's (none of 4,000 fixed-seed clean draws, nor of the
//! nightly's corpus, has one), Lucene's in each dialect (none of 11,236
//! clean draws of 12,000 a dialect, once a range bound no longer wrote an
//! escaped space, which Lucene's `RANGE_GOOP` ends at), EQL's (none of 54,387,
//! once a sequence written `with maxspan` before `by`, the builder's mistake the
//! generator makes on purpose, counts as drawn wrong), ES|QL's (none of
//! 105,929, once a command the catalog does not have counts as drawn wrong, and
//! `HIGHLIGHT` and `FILLNULL` read their `ON` names in a subquery) and SPL's
//! (none of the 46,708 clean draws of 60,000 fixed-seed buffers of up to 1 KiB,
//! once a catalog command by its name alone and a wildcard value in an `eval`
//! expression count as drawn wrong). KQL's writes some that do not parse
//! without a flaw, so a check there would fail on the generator. YARA's are
//! held to more (below).
//!
//! YARA's generator knows more (`yara_drawn`): it writes from the engine's own
//! catalogue and grammar, so a file with no flaw has no error at all under the
//! platform it was drawn for, but Bitdefender's ASCII check on a file drawn to
//! have a character outside ASCII ([`yara::Drawn::non_ascii`]) and the profile's
//! refusal of the YARA-X-only syntax a file is drawn to slip in
//! ([`yara::Drawn::yara_x`], which then has that error unless it also has a
//! flaw); and a file with a flaw
//! has an error of that flaw ([`yara_flaw_codes`]). Of 10,000 draws of random
//! bytes for each platform (raw, HarfangLab, Bitdefender), every clean one has
//! no error (9,330, 9,028, 8,740), every flawed one an error of its flaw (670,
//! 676, 673), and every slip its one error (296 and 296). So a check that
//! refuses what is valid, or that no longer finds the flaw, fails the replay.
//!
//! CrowdStrike CQL's (`cql_drawn`, #3603) knows less: it draws arguments from a
//! list of names and values, not from each function's parameters, so the
//! parameter checks' errors, and what may not follow an aggregate, are its own
//! ([`CQL_UNMODELLED`]). Every other error is one it keeps out: a syntax error,
//! an unknown function (but its flaw's), a field shorthand on a regex; and its
//! flaws have
//! their errors: an unknown function `cql_unknown_function`, a call with no
//! argument (of a function that needs one) `cql_missing_parameter`.

use arbitrary::Unstructured;
use opentide_analysis::LanguageId;
use opentide_core::{Severity, codes};

use super::Setting;
use crate::generate::query::combine::Flaw;
use crate::generate::query::{cql, datadog, eql, esql, kuery, lucene, spl, yara};
use crate::known;
use crate::oracles;

/// Holds the query a generating target drew from `bytes` (`query`), under
/// `setting`, to what its generator promises.
pub fn exercise(language: LanguageId, setting: &Setting, bytes: &[u8], query: &str) {
    let u = &mut Unstructured::new(bytes);
    let (again, slipped) = match language {
        LanguageId::Kuery => kuery::drawn(u),
        LanguageId::Datadog => datadog::drawn(u),
        LanguageId::Eql => eql::drawn(u),
        LanguageId::Esql => esql::drawn(u, setting.stack),
        LanguageId::Spl => spl::drawn(u),
        LanguageId::Lucene => lucene_drawn(bytes, query),
        LanguageId::Yara => {
            let drawn = yara::drawn_for(u, setting.platform);
            if drawn.text == query {
                yara_exercise(&drawn, setting);
            }
            (drawn.text, true)
        }
        LanguageId::Cql => {
            let (again, flaw) = cql::drawn(u);
            if again == query {
                cql_exercise(query, flaw, setting);
            }
            (again, true)
        }
        _ => return,
    };
    if again != query {
        known::fail(
            "clean_draw",
            &format!(
                "clean_draw: the bytes draw `{}` the second time and `{}` the first",
                again.escape_debug(),
                query.escape_debug()
            ),
        );
        return;
    }
    if !slipped {
        oracles::reparses(language, query);
    }
}

/// Holds the errors the engine finds in a drawn YARA file, under the setting it
/// was drawn for, to what the generator knows of it.
fn yara_exercise(drawn: &yara::Drawn, setting: &Setting) {
    let Some(engine) = opentide_analysis::engines::engine(LanguageId::Yara) else {
        return;
    };
    let found = engine.analyze_for(&drawn.text, &setting.engine());
    let errors: Vec<&str> = found
        .diagnostics
        .iter()
        .filter(|d| d.severity == Severity::Error)
        .map(|d| d.code.as_str())
        .collect();
    if let Some(fault) = yara_fault(&errors, drawn.flaw, drawn.non_ascii, drawn.yara_x) {
        known::fail(
            "yara_drawn",
            &format!(
                "yara_drawn: {fault}\n  drawn for {:?}: `{}`",
                setting.platform,
                drawn.text.escape_debug()
            ),
        );
    }
}

/// The errors CrowdStrike CQL's generator does not keep out of a draw: it
/// writes the catalog's functions with arguments drawn from a list of names and
/// values, not from each function's parameters, and stages in any order.
const CQL_UNMODELLED: &[&str] = &[
    codes::CQL_UNKNOWN_PARAMETER,
    codes::CQL_MISSING_PARAMETER,
    codes::CQL_UNNAMED_ARGUMENT,
    codes::CQL_DUPLICATE_PARAMETER,
    codes::CQL_PARAMETER_VALUE,
    codes::CQL_FREE_TEXT_AFTER_AGGREGATE,
    codes::CQL_EVENT_FUNCTION_AFTER_AGGREGATE,
    codes::CQL_CORRELATE_AGGREGATE,
    codes::CQL_CORRELATE_PLACEMENT,
    codes::CQL_ASSIGNMENT_AS,
];

/// Holds the errors the engine finds in a drawn CQL query, under the setting
/// it was drawn for, to what the generator knows of it.
fn cql_exercise(query: &str, flaw: Option<Flaw>, setting: &Setting) {
    let Some(engine) = opentide_analysis::engines::engine(LanguageId::Cql) else {
        return;
    };
    let found = engine.analyze_for(query, &setting.engine());
    let errors: Vec<&str> = found
        .diagnostics
        .iter()
        .filter(|d| d.severity == Severity::Error)
        .map(|d| d.code.as_str())
        .collect();
    if let Some(fault) = cql_fault(&errors, flaw) {
        known::fail(
            "cql_drawn",
            &format!("cql_drawn: {fault}\n  `{}`", query.escape_debug()),
        );
    }
}

/// What is wrong with the `errors` of a CQL query drawn with `flaw`: an error
/// the generator keeps out (a syntax error, an unknown function, ...), or a
/// flaw without its error.
fn cql_fault(errors: &[&str], flaw: Option<Flaw>) -> Option<String> {
    let of_flaw = match flaw {
        Some(Flaw::UnknownName) => Some(codes::CQL_UNKNOWN_FUNCTION),
        Some(Flaw::MissingArgument) => Some(codes::CQL_MISSING_PARAMETER),
        // An empty array is a value some parameters take.
        Some(Flaw::EmptyList) | None => None,
    };
    if let Some(code) = of_flaw
        && !errors.contains(&code)
    {
        return Some(format!(
            "a query drawn with the flaw {flaw:?} has no `{code}`, but {errors:?}"
        ));
    }
    let kept_out: Vec<&str> = errors
        .iter()
        .copied()
        .filter(|code| !CQL_UNMODELLED.contains(code) && Some(*code) != of_flaw)
        .collect();
    (!kept_out.is_empty())
        .then(|| format!("a drawn query has errors its generator keeps out: {kept_out:?}"))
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
    // A flaw may break the rule the slip is in (an empty hex string is a syntax
    // error, and the checks of a rule that does not parse are skipped).
    if yara_x && flaw.is_none() && !errors.contains(&codes::YARA_X_ONLY_SYNTAX) {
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
/// string no rule defines; an empty list an empty text string, an empty `of`
/// tuple, or a hex string with no byte.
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

/// Lucene's draw from `bytes` that is `query`: the generator reads the fields of
/// the dialect the setting's platform names, which `bytes` (what follows the
/// setting) does not say, so each platform's draw is made and the one that wrote
/// `query` taken (the first when none did). The slip is drawn first, before
/// any field, so it is the same in each.
fn lucene_drawn(bytes: &[u8], query: &str) -> (String, bool) {
    let draws: Vec<(String, bool)> = super::platforms(LanguageId::Lucene)
        .iter()
        .map(|platform| lucene::drawn(&mut Unstructured::new(bytes), platform))
        .collect();
    let at = draws
        .iter()
        .position(|(text, _)| text == query)
        .unwrap_or(0);
    draws.into_iter().nth(at).unwrap_or_default()
}

#[cfg(test)]
mod tests {
    use std::panic::{AssertUnwindSafe, catch_unwind};

    use super::*;

    const NO_SETTING: Setting = Setting {
        platform: "",
        profile: opentide_highlight::Profile::File,
        stack: None,
    };

    /// What `exercise` fails with, or `None`.
    fn failure(language: LanguageId, bytes: &[u8], query: &str) -> Option<String> {
        catch_unwind(AssertUnwindSafe(|| {
            exercise(language, &NO_SETTING, bytes, query);
        }))
        .err()
        .map(|payload| {
            payload
                .downcast_ref::<String>()
                .cloned()
                .unwrap_or_default()
        })
    }

    /// Bytes whose Kibana KQL draw is (`true`) or is not (`false`) drawn a slip.
    fn bytes(slipped: bool) -> Vec<u8> {
        (0u8..=255)
            .map(|b| vec![b; 64])
            .find(|bytes| kuery::drawn(&mut Unstructured::new(bytes)).1 == slipped)
            .expect("bytes")
    }

    /// A clean draw that parses passes, and one that does not is refused; a draw
    /// with a slip is not held; and the query must be what the bytes draw.
    #[test]
    fn a_clean_draw_must_parse() {
        let clean = bytes(false);
        let (query, _) = kuery::drawn(&mut Unstructured::new(&clean));
        assert_eq!(failure(LanguageId::Kuery, &clean, &query), None);
        // The same bytes, said to have drawn a text that does not parse.
        let message = failure(LanguageId::Kuery, &clean, "a: (b").expect("another text");
        assert!(message.starts_with("[clean_draw]"), "{message}");
        // A clean draw that does not parse: the check is `reparses`, seen to fail on
        // what the generator wrote when the parser rejects it.
        let message = catch_unwind(|| oracles::reparses(LanguageId::Kuery, "a: (b"))
            .err()
            .and_then(|p| p.downcast_ref::<String>().cloned())
            .expect("refused");
        assert!(message.starts_with("[reparses]"), "{message}");
        // A draw with a slip may not parse.
        let slipped = bytes(true);
        let (query, _) = kuery::drawn(&mut Unstructured::new(&slipped));
        assert_eq!(failure(LanguageId::Kuery, &slipped, &query), None);
        // EQL's clean draws are held too.
        let clean = (0u8..=255)
            .map(|b| vec![b; 64])
            .find(|bytes| !eql::drawn(&mut Unstructured::new(bytes)).1)
            .expect("bytes");
        let (query, _) = eql::drawn(&mut Unstructured::new(&clean));
        assert_eq!(failure(LanguageId::Eql, &clean, &query), None);
        let message = failure(LanguageId::Eql, &clean, "process where (").expect("another text");
        assert!(message.starts_with("[clean_draw]"), "{message}");
        // ES|QL's too.
        let clean = (0u8..=255)
            .map(|b| vec![b; 64])
            .find(|bytes| !esql::drawn(&mut Unstructured::new(bytes), None).1)
            .expect("bytes");
        let (query, _) = esql::drawn(&mut Unstructured::new(&clean), None);
        assert_eq!(failure(LanguageId::Esql, &clean, &query), None);
        let message = failure(LanguageId::Esql, &clean, "FROM a | WHERE (").expect("another");
        assert!(message.starts_with("[clean_draw]"), "{message}");
        // A language with no promise held passes anything.
        assert_eq!(failure(LanguageId::Kql, &clean, "T | where ("), None);
    }

    /// Lucene's draw is the one of the platforms' that wrote the query: each
    /// dialect's clean draw passes, and a text no platform draws is refused.
    #[test]
    fn a_clean_lucene_draw_of_any_dialect_must_parse() {
        let clean = (0u8..=255)
            .map(|b| vec![b; 64])
            .find(|bytes| !lucene::drawn(&mut Unstructured::new(bytes), "").1)
            .expect("bytes");
        for platform in super::super::platforms(LanguageId::Lucene) {
            let (query, _) = lucene::drawn(&mut Unstructured::new(&clean), platform);
            assert_eq!(lucene_drawn(&clean, &query).0, query, "{platform}");
            assert_eq!(
                failure(LanguageId::Lucene, &clean, &query),
                None,
                "{platform}"
            );
        }
        let message = failure(LanguageId::Lucene, &clean, "a:(b").expect("another text");
        assert!(message.starts_with("[clean_draw]"), "{message}");
    }

    /// Datadog's draws are held the same way: a clean one passes, and the
    /// query must be what the bytes draw.
    #[test]
    fn a_clean_datadog_draw_must_parse() {
        let clean = (0u8..=255)
            .map(|b| vec![b; 64])
            .find(|bytes| !datadog::drawn(&mut Unstructured::new(bytes)).1)
            .expect("bytes");
        let (query, _) = datadog::drawn(&mut Unstructured::new(&clean));
        assert_eq!(failure(LanguageId::Datadog, &clean, &query), None);
        let message = failure(LanguageId::Datadog, &clean, "@a:(b").expect("another text");
        assert!(message.starts_with("[clean_draw]"), "{message}");
    }

    /// A clean YARA draw with an error, a flawed one without its error, a slip
    /// without its error or with another, are each reported; Bitdefender's
    /// ASCII error is a draw's that may have it, and a YARA draw must be what
    /// its bytes draw.
    #[test]
    fn a_yara_draw_whose_errors_are_not_what_its_generator_knows_is_reported() {
        let clean = |errors: &[&str]| yara_fault(errors, None, false, false);
        assert_eq!(clean(&[]), None);
        assert!(clean(&[codes::YARA_TYPE]).is_some());
        assert!(clean(&[codes::BITDEFENDER_YARA_ASCII]).is_some());
        assert!(clean(&[codes::YARA_X_ONLY_SYNTAX]).is_some());
        let ascii = |errors: &[&str]| yara_fault(errors, None, true, false);
        assert_eq!(ascii(&[codes::BITDEFENDER_YARA_ASCII]), None);
        assert_eq!(ascii(&[]), None);
        assert!(ascii(&[codes::YARA_TYPE]).is_some());
        let slip = |errors: &[&str]| yara_fault(errors, None, false, true);
        assert_eq!(slip(&[codes::YARA_X_ONLY_SYNTAX]), None);
        assert!(slip(&[]).is_some());
        assert!(slip(&[codes::YARA_X_ONLY_SYNTAX, codes::YARA_TYPE]).is_some());
        // A flawed slip is held to its flaw's error alone.
        assert_eq!(
            yara_fault(
                &[codes::YARA_HEX_STRING],
                Some(Flaw::EmptyList),
                false,
                true
            ),
            None
        );
        for (flaw, code) in [
            (Flaw::MissingArgument, codes::YARA_INCLUDE),
            (Flaw::UnknownName, codes::YARA_UNKNOWN_MODULE),
            (Flaw::UnknownName, codes::YARA_UNDEFINED_STRING),
            (Flaw::UnknownName, codes::YARA_UNDEFINED_IDENTIFIER),
            (Flaw::EmptyList, codes::YARA_PARSE_ERROR),
            (Flaw::EmptyList, codes::YARA_HEX_STRING),
        ] {
            let flawed = |errors: &[&str]| yara_fault(errors, Some(flaw), false, false);
            assert_eq!(flawed(&[code, codes::YARA_TYPE]), None, "{flaw:?}");
            assert!(flawed(&[]).is_some(), "{flaw:?}");
            assert!(flawed(&[codes::YARA_TYPE]).is_some(), "{flaw:?}");
        }
        let bytes = [7u8; 256];
        let drawn = yara::drawn_for(&mut Unstructured::new(&bytes), "");
        assert_eq!(failure(LanguageId::Yara, &bytes, &drawn.text), None);
        let message =
            failure(LanguageId::Yara, &bytes, "rule a { condition: true }").expect("another text");
        assert!(message.starts_with("[clean_draw]"), "{message}");
    }

    /// A CQL draw with an error its generator keeps out, or a flaw without
    /// its error, is reported; the parameter checks' errors are not held.
    #[test]
    fn a_cql_draw_with_an_error_its_generator_keeps_out_is_reported() {
        assert_eq!(cql_fault(&[], None), None);
        assert_eq!(cql_fault(CQL_UNMODELLED, None), None);
        assert!(cql_fault(&[codes::CQL_PARSE_ERROR], None).is_some());
        assert!(cql_fault(&[codes::CQL_UNKNOWN_FUNCTION], None).is_some());
        assert!(cql_fault(&[codes::CQL_UNKNOWN_FUNCTION], Some(Flaw::EmptyList)).is_some());
        let unknown = Some(Flaw::UnknownName);
        assert_eq!(cql_fault(&[codes::CQL_UNKNOWN_FUNCTION], unknown), None);
        assert!(cql_fault(&[], unknown).is_some());
        assert!(cql_fault(&[codes::CQL_MISSING_PARAMETER], unknown).is_some());
        assert!(
            cql_fault(
                &[codes::CQL_UNKNOWN_FUNCTION, codes::CQL_PARSE_ERROR],
                unknown
            )
            .is_some()
        );
        let missing = Some(Flaw::MissingArgument);
        assert_eq!(cql_fault(&[codes::CQL_MISSING_PARAMETER], missing), None);
        assert!(cql_fault(&[codes::CQL_UNKNOWN_PARAMETER], missing).is_some());
        assert_eq!(cql_fault(&[], Some(Flaw::EmptyList)), None);
        let bytes = [9u8; 256];
        let (query, _) = cql::drawn(&mut Unstructured::new(&bytes));
        assert_eq!(failure(LanguageId::Cql, &bytes, &query), None);
        let message = failure(LanguageId::Cql, &bytes, "a=1").expect("another text");
        assert!(message.starts_with("[clean_draw]"), "{message}");
    }

    /// Every CQL draw of a fixed spread is what its generator knows, flawed
    /// ones among them.
    #[test]
    fn the_cql_draws_are_what_the_generator_knows() {
        let mut flawed = 0;
        for seed in 0..3_000u64 {
            let mut state = seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ 0x3603;
            let bytes: Vec<u8> = (0..64 + seed % 513)
                .map(|_| {
                    state ^= state << 13;
                    state ^= state >> 7;
                    state ^= state << 17;
                    state.to_le_bytes()[0]
                })
                .collect();
            let (query, flaw) = cql::drawn(&mut Unstructured::new(&bytes));
            flawed += usize::from(flaw.is_some());
            exercise(LanguageId::Cql, &NO_SETTING, &bytes, &query);
        }
        assert!(flawed >= 60, "{flawed}");
    }

    /// Every YARA draw of a fixed spread, under each platform, is what its
    /// generator knows, flawed ones and slips among them: the check has no false
    /// positive on what the generator writes.
    #[test]
    fn the_yara_draws_are_what_the_generator_knows() {
        let (mut flawed, mut slips) = (0, 0);
        for platform in super::super::platforms(LanguageId::Yara) {
            let setting = Setting {
                platform,
                ..NO_SETTING
            };
            for seed in 0..400u64 {
                // 64 to 576 bytes of a xorshift stream, from the seed.
                let mut state = seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ 0x3602;
                let bytes: Vec<u8> = (0..64 + seed % 513)
                    .map(|_| {
                        state ^= state << 13;
                        state ^= state >> 7;
                        state ^= state << 17;
                        state.to_le_bytes()[0]
                    })
                    .collect();
                let drawn = yara::drawn_for(&mut Unstructured::new(&bytes), platform);
                flawed += usize::from(drawn.flaw.is_some());
                slips += usize::from(drawn.yara_x);
                exercise(LanguageId::Yara, &setting, &bytes, &drawn.text);
            }
        }
        assert!(flawed >= 40 && slips >= 8, "{flawed} flawed, {slips} slips");
    }
}
