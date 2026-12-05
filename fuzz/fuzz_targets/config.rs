#![no_main]
//! Configuration TOML: the host checker's findings placed in the buffer,
//! hover and completion from the host's schemas (#843).

use libfuzzer_sys::arbitrary::Unstructured;
use libfuzzer_sys::fuzz_target;

fuzz_target!(|data: &[u8]| {
    // The target is `opentide_fuzz::find("config")`: the function nextest replays
    // and the engine of #2761 runs (crates/opentide-fuzz).
    let target = opentide_fuzz::find("config").expect("a config target");
    let _ = (target.run)(&mut Unstructured::new(data));
});
