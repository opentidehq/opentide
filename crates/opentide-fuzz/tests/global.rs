//! A target that installs catalogs for the process runs alone (#2781): another
//! target running on a thread of the same process never sees them.

use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};

use arbitrary::Unstructured;
use opentide_fuzz::{Target, find};

/// A target that leaves the process as it found it, and says so.
fn looks(_: &mut Unstructured<'_>) -> arbitrary::Result<()> {
    assert!(
        !opentide_analysis::catalog_is_workspace(),
        "saw a catalog another target installed"
    );
    Ok(())
}

#[test]
fn another_target_never_sees_the_installed_catalog() {
    let installer = find("catalogs").expect("the catalogs target");
    // `fields-text`: a `fields.json` that installs, and is put back after.
    let input = std::fs::read(
        std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("seeds/catalogs/fields-text"),
    )
    .expect("the seed");
    let observer = Target {
        name: "observer",
        format: 1,
        run: looks,
    };
    let done = AtomicBool::new(false);
    let looked = AtomicU64::new(0);
    std::thread::scope(|scope| {
        scope.spawn(|| {
            while !done.load(Ordering::Relaxed) {
                observer.call(&mut Unstructured::new(&[])).expect("runs");
                looked.fetch_add(1, Ordering::Relaxed);
            }
        });
        for _ in 0..60 {
            let _ = installer.call(&mut Unstructured::new(&input));
        }
        done.store(true, Ordering::Relaxed);
    });
    assert!(looked.load(Ordering::Relaxed) > 0, "the observer never ran");
}

#[test]
fn every_exclusive_target_is_a_real_target() {
    for name in opentide_fuzz::global::WRITERS {
        assert!(find(name).is_some(), "{name}: no such target");
    }
}
