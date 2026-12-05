#![no_main]
//! The LSP host on arbitrary message bodies (#182, #185 P2.8).

use libfuzzer_sys::arbitrary::Unstructured;
use libfuzzer_sys::fuzz_target;

fuzz_target!(|data: &[u8]| {
    // The target is `opentide_fuzz::find("protocol")`: the function nextest replays
    // and the engine of #2761 runs (crates/opentide-fuzz).
    let target = opentide_fuzz::find("protocol").expect("a protocol target");
    let _ = (target.run)(&mut Unstructured::new(data));
});
