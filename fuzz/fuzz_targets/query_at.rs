#![no_main]
//! `analyze_query_at` on a query, a platform, a position and a stack (#2768).

use libfuzzer_sys::arbitrary::Unstructured;
use libfuzzer_sys::fuzz_target;

fuzz_target!(|data: &[u8]| {
    // The target is `opentide_fuzz::find("query_at")`: the function nextest replays
    // and the engine of #2761 runs (crates/opentide-fuzz).
    let target = opentide_fuzz::find("query_at").expect("a query_at target");
    let _ = (target.run)(&mut Unstructured::new(data));
});
