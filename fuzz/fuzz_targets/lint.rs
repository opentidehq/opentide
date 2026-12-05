#![no_main]
//! Lint over a generated workspace (#2775): the editor's findings are the command line's, one file or all, and the platform blocks' findings agree through every entry point.

use libfuzzer_sys::arbitrary::Unstructured;
use libfuzzer_sys::fuzz_target;

fuzz_target!(|data: &[u8]| {
    // The target is `opentide_fuzz::find("lint")`: the function nextest replays
    // and the engine of #2761 runs (crates/opentide-fuzz).
    let target = opentide_fuzz::find("lint").expect("a lint target");
    let _ = (target.run)(&mut Unstructured::new(data));
});
