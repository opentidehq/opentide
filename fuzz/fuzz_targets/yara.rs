#![no_main]
//! `analyze()` and the editor requests on YARA signatures (HarfangLab, Bitdefender).

use libfuzzer_sys::arbitrary::Unstructured;
use libfuzzer_sys::fuzz_target;

fuzz_target!(|data: &[u8]| {
    // The target is `opentide_fuzz::find("yara")`: the function nextest replays
    // and the engine of #2761 runs (crates/opentide-fuzz).
    let target = opentide_fuzz::find("yara").expect("a yara target");
    let _ = (target.run)(&mut Unstructured::new(data));
});
