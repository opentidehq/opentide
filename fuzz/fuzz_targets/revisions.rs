#![no_main]
//! An object file through the revision registry and the migrations (#2774): dispatch, the repeated-keys reader, and a migrated object that validates.

use libfuzzer_sys::arbitrary::Unstructured;
use libfuzzer_sys::fuzz_target;

fuzz_target!(|data: &[u8]| {
    // The target is `opentide_fuzz::find("revisions")`: the function nextest replays
    // and the engine of #2761 runs (crates/opentide-fuzz).
    let target = opentide_fuzz::find("revisions").expect("a revisions target");
    let _ = (target.run)(&mut Unstructured::new(data));
});
