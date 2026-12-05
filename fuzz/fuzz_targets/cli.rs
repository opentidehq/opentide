#![no_main]
//! The `opentide` command line: `\0`-separated arguments through the clap
//! tree, hoisting, the output modes and the usage errors (UC-3.3, #825).

use libfuzzer_sys::arbitrary::Unstructured;
use libfuzzer_sys::fuzz_target;

fuzz_target!(|data: &[u8]| {
    // The target is `opentide_fuzz::find("cli")`: the function nextest replays
    // and the engine of #2761 runs (crates/opentide-fuzz).
    let target = opentide_fuzz::find("cli").expect("a cli target");
    let _ = (target.run)(&mut Unstructured::new(data));
});
