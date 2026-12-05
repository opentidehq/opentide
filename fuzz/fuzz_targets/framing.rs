#![no_main]
//! The LSP host's message reader on raw bytes: headers, lengths and bodies
//! as a client could send them (#843).

use libfuzzer_sys::arbitrary::Unstructured;
use libfuzzer_sys::fuzz_target;

fuzz_target!(|data: &[u8]| {
    // The target is `opentide_fuzz::find("framing")`: the function nextest replays
    // and the engine of #2761 runs (crates/opentide-fuzz).
    let target = opentide_fuzz::find("framing").expect("a framing target");
    let _ = (target.run)(&mut Unstructured::new(data));
});
