#![no_main]
//! The `catalogs` target of crates/opentide-fuzz (#2781).

use libfuzzer_sys::arbitrary::Unstructured;
use libfuzzer_sys::fuzz_target;

fuzz_target!(|data: &[u8]| {
    // The target is `opentide_fuzz::find("catalogs")`: the function nextest replays
    // and the engine of #2761 runs (crates/opentide-fuzz).
    let target = opentide_fuzz::find("catalogs").expect("a catalogs target");
    let _ = target.call(&mut Unstructured::new(data));
});
