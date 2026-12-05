#![no_main]
//! `analyze()` and the editor requests on Tide YAML, with the queries it
//! injects (#182).

use libfuzzer_sys::arbitrary::Unstructured;
use libfuzzer_sys::fuzz_target;

fuzz_target!(|data: &[u8]| {
    // The target is `opentide_fuzz::find("tide")`: the function nextest replays
    // and the engine of #2761 runs (crates/opentide-fuzz).
    let target = opentide_fuzz::find("tide").expect("a tide target");
    let _ = (target.run)(&mut Unstructured::new(data));
});
