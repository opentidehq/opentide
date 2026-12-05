#![no_main]
//! `analyze()` and the editor requests on kql text (#182).

use libfuzzer_sys::arbitrary::Unstructured;
use libfuzzer_sys::fuzz_target;

fuzz_target!(|data: &[u8]| {
    // The target is `opentide_fuzz::find("kql")`: the function nextest replays
    // and the engine of #2761 runs (crates/opentide-fuzz).
    let target = opentide_fuzz::find("kql").expect("a kql target");
    let _ = (target.run)(&mut Unstructured::new(data));
});
