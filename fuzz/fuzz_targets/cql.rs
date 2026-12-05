#![no_main]
//! `analyze()` and the editor requests on CQL queries (CrowdStrike).

use libfuzzer_sys::arbitrary::Unstructured;
use libfuzzer_sys::fuzz_target;

fuzz_target!(|data: &[u8]| {
    // The target is `opentide_fuzz::find("cql")`: the function nextest replays
    // and the engine of #2761 runs (crates/opentide-fuzz).
    let target = opentide_fuzz::find("cql").expect("a cql target");
    let _ = (target.run)(&mut Unstructured::new(data));
});
