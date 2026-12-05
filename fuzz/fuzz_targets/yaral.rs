#![no_main]
//! `analyze()` and the editor requests on YARA-L rules and searches (Google SecOps).

use libfuzzer_sys::arbitrary::Unstructured;
use libfuzzer_sys::fuzz_target;

fuzz_target!(|data: &[u8]| {
    // The target is `opentide_fuzz::find("yaral")`: the function nextest replays
    // and the engine of #2761 runs (crates/opentide-fuzz).
    let target = opentide_fuzz::find("yaral").expect("a yaral target");
    let _ = (target.run)(&mut Unstructured::new(data));
});
