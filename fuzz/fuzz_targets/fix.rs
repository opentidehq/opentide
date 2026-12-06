#![no_main]
//! Fixes over a generated workspace (#2775): `validate --fix` edits inside its spans, what it writes parses, a stale plan is not written and a second run changes nothing; `lint --fix` renames and changes no byte.

use libfuzzer_sys::arbitrary::Unstructured;
use libfuzzer_sys::fuzz_target;

fuzz_target!(|data: &[u8]| {
    // The target is `opentide_fuzz::find("fix")`: the function nextest replays
    // and the engine of #2761 runs (crates/opentide-fuzz).
    let target = opentide_fuzz::find("fix").expect("a fix target");
    let _ = (target.run)(&mut Unstructured::new(data));
});
