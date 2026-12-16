//! What a generator promises of a query it drew with nothing wrong in it: that it
//! parses (#3604).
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
//! generator makes on purpose, counts as drawn wrong) and ES|QL's (none of
//! 105,929, once a command the catalog does not have counts as drawn wrong, and
//! `HIGHLIGHT` and `FILLNULL` read their `ON` names in a subquery). KQL's and
//! SPL's write some that do not parse without a flaw, so a check there would
//! fail on the generator.

use arbitrary::Unstructured;
use opentide_analysis::LanguageId;

use super::Setting;
use crate::generate::query::{datadog, eql, esql, kuery, lucene};
use crate::known;
use crate::oracles;

/// Holds the query a generating target drew from `bytes` (`query`) to what its
/// generator promises.
pub fn exercise(language: LanguageId, bytes: &[u8], query: &str, setting: &Setting) {
    let u = &mut Unstructured::new(bytes);
    let (again, slipped) = match language {
        LanguageId::Kuery => kuery::drawn(u),
        LanguageId::Datadog => datadog::drawn(u),
        LanguageId::Eql => eql::drawn(u),
        LanguageId::Esql => esql::drawn(u, setting.stack),
        LanguageId::Lucene => lucene_drawn(bytes, query),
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

    /// What `exercise` fails with under no setting, or `None`.
    fn failure_with(language: LanguageId, bytes: &[u8], query: &str) -> Option<String> {
        let setting = Setting {
            platform: "",
            profile: opentide_highlight::Profile::File,
            stack: None,
        };
        catch_unwind(AssertUnwindSafe(|| {
            exercise(language, bytes, query, &setting);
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
        assert_eq!(failure_with(LanguageId::Kuery, &clean, &query), None);
        // The same bytes, said to have drawn a text that does not parse.
        let message = failure_with(LanguageId::Kuery, &clean, "a: (b").expect("another text");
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
        assert_eq!(failure_with(LanguageId::Kuery, &slipped, &query), None);
        // EQL's clean draws are held too.
        let clean = (0u8..=255)
            .map(|b| vec![b; 64])
            .find(|bytes| !eql::drawn(&mut Unstructured::new(bytes)).1)
            .expect("bytes");
        let (query, _) = eql::drawn(&mut Unstructured::new(&clean));
        assert_eq!(failure_with(LanguageId::Eql, &clean, &query), None);
        let message =
            failure_with(LanguageId::Eql, &clean, "process where (").expect("another text");
        assert!(message.starts_with("[clean_draw]"), "{message}");
        // ES|QL's too.
        let clean = (0u8..=255)
            .map(|b| vec![b; 64])
            .find(|bytes| !esql::drawn(&mut Unstructured::new(bytes), None).1)
            .expect("bytes");
        let (query, _) = esql::drawn(&mut Unstructured::new(&clean), None);
        assert_eq!(failure_with(LanguageId::Esql, &clean, &query), None);
        let message = failure_with(LanguageId::Esql, &clean, "FROM a | WHERE (").expect("another");
        assert!(message.starts_with("[clean_draw]"), "{message}");
        // A language with no promise held passes anything.
        assert_eq!(failure_with(LanguageId::Kql, &clean, "T | where ("), None);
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
                failure_with(LanguageId::Lucene, &clean, &query),
                None,
                "{platform}"
            );
        }
        let message = failure_with(LanguageId::Lucene, &clean, "a:(b").expect("another text");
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
        assert_eq!(failure_with(LanguageId::Datadog, &clean, &query), None);
        let message = failure_with(LanguageId::Datadog, &clean, "@a:(b").expect("another text");
        assert!(message.starts_with("[clean_draw]"), "{message}");
    }
}
