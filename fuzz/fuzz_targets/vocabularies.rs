#![no_main]
//! Vocabulary documents and versions (#2774): a version reads back from what it prints.

use libfuzzer_sys::arbitrary::Unstructured;
use libfuzzer_sys::fuzz_target;

fuzz_target!(|data: &[u8]| {
    // The target is `opentide_fuzz::find("vocabularies")`: the function nextest replays
    // and the engine of #2761 runs (crates/opentide-fuzz).
    let target = opentide_fuzz::find("vocabularies").expect("a vocabularies target");
    let _ = (target.run)(&mut Unstructured::new(data));
});
