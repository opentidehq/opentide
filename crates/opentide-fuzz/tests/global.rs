//! A target that changes the state of the process runs alone (#2781): another
//! target running on a thread of the same process never sees the change.

use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};

use arbitrary::Unstructured;
use opentide_fuzz::{Target, find, global};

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
    for name in global::WRITERS {
        assert!(find(name).is_some(), "{name}: no such target");
    }
}

/// #4973: `serve` and `answers` install a transport for every tenant client of
/// the process, so one that ran beside the other took its requests and left
/// them unanswered. The code that installs one fails unless it runs alone, on
/// any one input: the replay shows a target missing from `WRITERS` even where
/// each test has a process of its own.
#[test]
fn a_target_that_installs_a_transport_is_exclusive() {
    for name in [
        #[cfg(feature = "paused-clock")]
        "answers",
        "serve",
    ] {
        let target = find(name).expect("the target");
        assert!(matches!(global::hold(name), global::Held::Exclusive(_)));
        // As a target missing from `WRITERS` runs: its lock is shared.
        let run = |input: &[u8]| {
            let held = global::hold("observer");
            assert!(matches!(held, global::Held::Shared(_)));
            std::panic::catch_unwind(|| {
                let _ = (target.run)(&mut Unstructured::new(input));
            })
        };
        let refused = [[0_u8; 256], [1; 256]]
            .iter()
            .all(|input| run(input).is_err());
        assert!(refused, "{name} ran beside other targets");
    }
}

/// The exclusive lock is this thread's, and only until it is let go.
#[test]
fn a_thread_is_alone_only_while_it_holds_the_exclusive_lock() {
    let alone = || std::panic::catch_unwind(global::assert_alone).is_ok();
    assert!(!alone(), "nothing held");
    let held = global::hold("serve");
    assert!(alone());
    let elsewhere = std::thread::scope(|scope| scope.spawn(alone).join());
    assert!(matches!(elsewhere, Ok(false)), "another thread's lock");
    drop(held);
    assert!(!alone(), "let go");
    let _shared = global::hold("observer");
    assert!(!alone(), "a shared lock");
}

/// A target's time starts when it holds the lock: waiting for one that runs
/// alone is not its own time (the replay's budget, the random run's deadline).
#[test]
fn the_start_of_a_call_is_after_the_wait_for_the_lock() {
    fn nothing(_: &mut Unstructured<'_>) -> arbitrary::Result<()> {
        Ok(())
    }
    let waits = Target {
        name: "observer",
        format: 1,
        run: nothing,
    };
    let released = AtomicBool::new(false);
    std::thread::scope(|scope| {
        let held = global::hold("serve");
        scope.spawn(|| {
            waits
                .call_after(&mut Unstructured::new(&[]), || {
                    assert!(released.load(Ordering::SeqCst), "started before the lock");
                })
                .expect("runs");
        });
        std::thread::sleep(std::time::Duration::from_millis(50));
        released.store(true, Ordering::SeqCst);
        drop(held);
    });
}
