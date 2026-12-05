#![no_main]
//! `analyze()` and the editor requests on Exabeam queries (New-Scale SIEM).

use libfuzzer_sys::arbitrary::Unstructured;
use libfuzzer_sys::fuzz_target;

fuzz_target!(|data: &[u8]| {
    // The target is `opentide_fuzz::find("exabeam")`: the function nextest replays
    // and the engine of #2761 runs (crates/opentide-fuzz).
    let target = opentide_fuzz::find("exabeam").expect("a exabeam target");
    let _ = (target.run)(&mut Unstructured::new(data));
});
