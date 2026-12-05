#![no_main]
//! `analyze()` and the editor requests on eql text (#182).

use libfuzzer_sys::arbitrary::Unstructured;
use libfuzzer_sys::fuzz_target;

fuzz_target!(|data: &[u8]| {
    // The target is `opentide_fuzz::find("eql")`: the function nextest replays
    // and the engine of #2761 runs (crates/opentide-fuzz).
    let target = opentide_fuzz::find("eql").expect("a eql target");
    let _ = (target.run)(&mut Unstructured::new(data));
});
