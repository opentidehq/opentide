//! Tests of [`super`]: coalescing, tenants apart, the slice for a marker, a
//! failure kept, invalidation and records.

use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};

use super::*;

fn complete(pairs: &[(&str, &[&str])]) -> Marked {
    Marked::Complete(
        pairs
            .iter()
            .map(|(uuid, ids)| {
                (
                    (*uuid).to_owned(),
                    ids.iter().map(|id| (*id).to_owned()).collect(),
                )
            })
            .collect(),
    )
}

fn ids(ids: &[&str]) -> Listing {
    Listing::Complete(ids.iter().map(|id| (*id).to_owned()).collect())
}

/// A load that counts itself, yields so that other callers overlap it, and
/// answers `marked`.
async fn counted(calls: &AtomicUsize, marked: Marked) -> Result<Marked, DeployError> {
    calls.fetch_add(1, Ordering::SeqCst);
    for _ in 0..5 {
        tokio::task::yield_now().await;
    }
    Ok(marked)
}

#[tokio::test(flavor = "current_thread")]
async fn concurrent_gets_for_one_tenant_share_one_load() {
    let listings = Arc::new(Listings::new());
    let calls = Arc::new(AtomicUsize::new(0));
    let mut tasks = Vec::new();
    for _ in 0..8 {
        let (listings, calls) = (Arc::clone(&listings), Arc::clone(&calls));
        tasks.push(tokio::spawn(async move {
            listings
                .get("t", || counted(&calls, complete(&[("u", &["1"])])))
                .await
        }));
    }
    for task in tasks {
        let marked = task.await.unwrap().unwrap();
        assert_eq!(marked.for_marker("u"), ids(&["1"]));
    }
    assert_eq!(calls.load(Ordering::SeqCst), 1);
    // And a later get reads nothing.
    listings
        .get("t", || counted(&calls, complete(&[])))
        .await
        .unwrap();
    assert_eq!(calls.load(Ordering::SeqCst), 1);
}

#[tokio::test(flavor = "current_thread")]
async fn tenants_load_apart_and_at_once() {
    let listings = Arc::new(Listings::new());
    let calls = Arc::new(AtomicUsize::new(0));
    // Each load waits for the other to have begun: serial loads would hang.
    let begun = Arc::new(tokio::sync::Barrier::new(2));
    let mut tasks = Vec::new();
    for (tenant, id) in [("a", "1"), ("b", "2")] {
        let (listings, calls, begun) = (
            Arc::clone(&listings),
            Arc::clone(&calls),
            Arc::clone(&begun),
        );
        tasks.push(tokio::spawn(async move {
            listings
                .get(tenant, || async {
                    begun.wait().await;
                    counted(&calls, complete(&[("u", &[id])])).await
                })
                .await
        }));
    }
    let a = tasks.remove(0).await.unwrap().unwrap();
    let b = tasks.remove(0).await.unwrap().unwrap();
    assert_eq!(a.for_marker("u"), ids(&["1"]));
    assert_eq!(b.for_marker("u"), ids(&["2"]));
    assert_eq!(calls.load(Ordering::SeqCst), 2);
}

#[test]
fn for_marker_slices_a_complete_listing() {
    let marked = complete(&[("u", &["1", "2"]), ("v", &["3"])]);
    assert_eq!(marked.for_marker("u"), ids(&["1", "2"]));
    assert_eq!(marked.for_marker("v"), ids(&["3"]));
    assert_eq!(marked.for_marker("w"), ids(&[]));
}

#[test]
fn for_marker_passes_a_capped_or_short_listing_through() {
    assert_eq!(
        Marked::Capped { read: 7 }.for_marker("u"),
        Listing::Capped { read: 7 }
    );
    assert_eq!(
        Marked::Short { read: 3, total: 9 }.for_marker("u"),
        Listing::Short { read: 3, total: 9 }
    );
}

#[tokio::test]
async fn a_failed_load_is_kept_and_reproduced() {
    let listings = Listings::new();
    let calls = AtomicUsize::new(0);
    let failing = || async {
        calls.fetch_add(1, Ordering::SeqCst);
        Err::<Marked, _>(
            DeployError::tenant(
                DeployFailure::new("tenant_refused", "no").with_field("detail", "denied"),
            )
            .with_more([DeployFailure::new("second", "also")]),
        )
    };
    let first = listings.get("t", failing).await.unwrap_err();
    let second = listings.get("t", failing).await.unwrap_err();
    assert_eq!(calls.load(Ordering::SeqCst), 1);
    for error in [first, second] {
        assert_eq!(error.scope, DeployScope::Tenant);
        assert_eq!(error.failure.code, "tenant_refused");
        assert_eq!(error.failure.message, "no");
        assert_eq!(
            error.failure.fields,
            vec![("detail".to_owned(), "denied".to_owned())]
        );
        assert_eq!(error.more.len(), 1);
        assert!(!error.is_interrupted());
    }
    // Another tenant is not failed by it.
    assert!(
        listings
            .get("u", || async { Ok(complete(&[])) })
            .await
            .is_ok()
    );
}

#[tokio::test]
async fn a_rule_scoped_and_an_interrupted_failure_keep_their_kind() {
    let listings = Listings::new();
    let rule = listings
        .get("r", || async {
            Err::<Marked, _>(DeployError::rule(DeployFailure::new("x", "m")))
        })
        .await
        .unwrap_err();
    assert_eq!(rule.scope, DeployScope::Rule);
    let mut cancelled = DeployError::rule(DeployFailure::new("interrupted", "stop"));
    cancelled.connector = Some(Box::new(ConnectorError::Cancelled));
    let again = {
        let mut slot = Some(cancelled);
        let error = listings
            .get(
                "c",
                || async move { Err::<Marked, _>(slot.take().unwrap()) },
            )
            .await
            .unwrap_err();
        assert!(error.is_interrupted());
        listings
            .get("c", || async { Ok(complete(&[])) })
            .await
            .unwrap_err()
    };
    assert!(again.is_interrupted());
}

#[tokio::test]
async fn invalidate_forces_a_reload_and_forgets_a_failure() {
    let listings = Listings::new();
    let calls = AtomicUsize::new(0);
    let one = listings
        .get("t", || counted(&calls, complete(&[("u", &["1"])])))
        .await
        .unwrap();
    assert_eq!(one.for_marker("u"), ids(&["1"]));
    listings.invalidate("t");
    let two = listings
        .get("t", || counted(&calls, complete(&[("u", &["1", "2"])])))
        .await
        .unwrap();
    assert_eq!(two.for_marker("u"), ids(&["1", "2"]));
    assert_eq!(calls.load(Ordering::SeqCst), 2);
    // The earlier snapshot is untouched.
    assert_eq!(one.for_marker("u"), ids(&["1"]));

    let failing = Listings::new();
    failing
        .get("t", || async {
            Err::<Marked, _>(DeployError::tenant(DeployFailure::new("x", "m")))
        })
        .await
        .unwrap_err();
    failing.invalidate("t");
    assert!(
        failing
            .get("t", || async { Ok(complete(&[])) })
            .await
            .is_ok()
    );
    // Invalidating an unknown tenant is nothing.
    failing.invalidate("nobody");
}

#[tokio::test]
async fn record_is_visible_to_later_gets_without_a_reload() {
    let listings = Listings::new();
    let calls = AtomicUsize::new(0);
    listings
        .get("t", || counted(&calls, complete(&[("u", &["1"])])))
        .await
        .unwrap();
    listings.record("t", "v", "9");
    listings.record("t", "v", "9");
    listings.record("t", "u", "2");
    let marked = listings
        .get("t", || counted(&calls, complete(&[])))
        .await
        .unwrap();
    assert_eq!(calls.load(Ordering::SeqCst), 1);
    assert_eq!(marked.for_marker("v"), ids(&["9"]));
    assert_eq!(marked.for_marker("u"), ids(&["1", "2"]));
    // Another tenant is not touched.
    let other = listings
        .get("o", || async { Ok(complete(&[])) })
        .await
        .unwrap();
    assert_eq!(other.for_marker("v"), ids(&[]));
}

#[tokio::test]
async fn a_record_made_before_the_load_ends_is_applied_to_it() {
    let listings = Listings::new();
    // Recorded with nothing read yet, and again while the read is running.
    listings.record("t", "v", "9");
    let marked = listings
        .get("t", || async {
            listings.record("t", "w", "8");
            Ok(complete(&[("v", &["9"])]))
        })
        .await
        .unwrap();
    assert_eq!(marked.for_marker("v"), ids(&["9"]));
    assert_eq!(marked.for_marker("w"), ids(&["8"]));
}

#[tokio::test]
async fn record_leaves_a_capped_short_or_failed_listing_alone() {
    let listings = Listings::new();
    listings
        .get("c", || async { Ok(Marked::Capped { read: 2 }) })
        .await
        .unwrap();
    listings.record("c", "u", "1");
    let capped = listings
        .get("c", || async { Ok(complete(&[])) })
        .await
        .unwrap();
    assert_eq!(*capped, Marked::Capped { read: 2 });

    listings
        .get("f", || async {
            Err::<Marked, _>(DeployError::rule(DeployFailure::new("x", "m")))
        })
        .await
        .unwrap_err();
    listings.record("f", "u", "1");
    assert!(
        listings
            .get("f", || async { Ok(complete(&[("u", &["1"])])) })
            .await
            .is_err()
    );
    listings.invalidate("f");
    // A failed slot's record was dropped, not queued for the next load.
    let fresh = listings
        .get("f", || async { Ok(complete(&[])) })
        .await
        .unwrap();
    assert_eq!(fresh.for_marker("u"), ids(&[]));
}
