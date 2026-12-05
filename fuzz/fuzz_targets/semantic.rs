#![no_main]
//! The semantic layer (#1946): a rule file from arbitrary YAML in a template
//! workspace with every built-in platform enabled, through `validate` (with
//! the compile check) and `deploy --dry-run`'s compile of every block.

use libfuzzer_sys::arbitrary::Unstructured;
use libfuzzer_sys::fuzz_target;

fuzz_target!(|data: &[u8]| {
    // The target is `opentide_fuzz::find("semantic")`: the function nextest replays
    // and the engine of #2761 runs (crates/opentide-fuzz).
    let target = opentide_fuzz::find("semantic").expect("a semantic target");
    let _ = (target.run)(&mut Unstructured::new(data));
});
