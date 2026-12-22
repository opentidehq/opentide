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

/// A language target asserts that its parse made no repair, by a count the whole
/// process shares: `toolkit`, whose grammars need repairs, never moves it meanwhile.
#[test]
fn another_target_never_sees_the_toolkits_repairs() {
    /// The count stands still for as long as a language target reads it.
    fn still(_: &mut Unstructured<'_>) -> arbitrary::Result<()> {
        let before = opentide_parse::repairs();
        for _ in 0..200 {
            std::thread::yield_now();
            assert_eq!(opentide_parse::repairs(), before, "saw a repair");
        }
        Ok(())
    }
    let toolkit = find("toolkit").expect("the toolkit target");
    // `no-root`: one repair a run.
    let input = std::fs::read(
        std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("seeds/toolkit/no-root"),
    )
    .expect("the seed");
    let observer = Target {
        name: "observer",
        format: 1,
        run: still,
    };
    let before = opentide_parse::repairs();
    std::thread::scope(|scope| {
        scope.spawn(|| {
            for _ in 0..200 {
                observer.call(&mut Unstructured::new(&[])).expect("runs");
            }
        });
        for _ in 0..2_000 {
            toolkit
                .call(&mut Unstructured::new(&input))
                .expect("the seed passes");
        }
    });
    assert!(opentide_parse::repairs() > before, "no repair was made");
}

#[test]
fn every_exclusive_target_is_a_real_target() {
    for name in opentide_fuzz::global::WRITERS {
        assert!(find(name).is_some(), "{name}: no such target");
    }
}
