//! What [`pass_verdicts`] answers: whether each pass over a text found no
//! error, and no second verdict where the first noted nothing to run again for.

use opentide_kql::inspect::pass_verdicts;

#[test]
fn a_text_with_nothing_to_note_has_one_verdict() {
    assert_eq!(pass_verdicts("T | take 1"), (true, None));
    assert_eq!(pass_verdicts("T | where"), (false, None));
}
