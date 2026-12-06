#![no_main]
//! The index over a generated workspace (#2775): after any edits, creations, deletions and renames the incremental index, and the editor's findings on it, equal a full rebuild; overlaid documents give a full load's index.

use libfuzzer_sys::arbitrary::Unstructured;
use libfuzzer_sys::fuzz_target;

fuzz_target!(|data: &[u8]| {
    // The target is `opentide_fuzz::find("index")`: the function nextest replays
    // and the engine of #2761 runs (crates/opentide-fuzz).
    let target = opentide_fuzz::find("index").expect("a index target");
    let _ = (target.run)(&mut Unstructured::new(data));
});
