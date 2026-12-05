#![no_main]
//! Configuration folders (#2774): TOML parse, resolve, merge, the checks, lint settings and sharing; every finding names a key.

use libfuzzer_sys::arbitrary::Unstructured;
use libfuzzer_sys::fuzz_target;

fuzz_target!(|data: &[u8]| {
    // The target is `opentide_fuzz::find("config_resolve")`: the function nextest replays
    // and the engine of #2761 runs (crates/opentide-fuzz).
    let target = opentide_fuzz::find("config_resolve").expect("a config_resolve target");
    let _ = (target.run)(&mut Unstructured::new(data));
});
