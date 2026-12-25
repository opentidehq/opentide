//! Tests of [`super`]: one load at a time per tenant, tenants apart, what a
//! failure keeps, what the run's own writes change, a listing begun after a
//! moment, and a run begun afresh.

use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};

use tokio::sync::oneshot;

use super::*;

/// A rule of a listing: its id, and which listing it came from.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Rule(&'static str, &'static str);

impl Keyed for Rule {}

impl ListedRule for Rule {
    type Ids = Exact;

    fn is(&self, id: &str) -> bool {
        self.0 == id
    }

    fn again(&self) -> Self {
        self.clone()
    }
}

type Rules = Listings<Vec<Rule>>;

fn listed(ids: &[&'static str]) -> Vec<Rule> {
    ids.iter().map(|id| Rule(id, "listed")).collect()
}

fn ids(rules: &[Rule]) -> Vec<&'static str> {
    rules.iter().map(|rule| rule.0).collect()
}

/// *tenant*'s kept listing, which this test must not load.
async fn kept(listings: &Rules, tenant: &str) -> Vec<&'static str> {
    let kept: Result<_, String> = listings
        .get(tenant, || async { Err("nothing was kept".to_owned()) })
        .await;
    ids(&kept.unwrap())
}

/// A load that never fails.
async fn load(listings: &Rules, tenant: &str, found: &[&'static str]) -> Vec<&'static str> {
    let found = listed(found);
    let loaded: Result<_, String> = listings.get(tenant, || async { Ok(found) }).await;
    ids(&loaded.unwrap())
}

/// Lets every other task of this thread run until it waits.
async fn settle() {
    for _ in 0..10 {
        tokio::task::yield_now().await;
    }
}

/// A load of tenant `t` running on its own task until it is answered: how to
/// answer it, and what its caller got.
async fn running(
    listings: &Arc<Rules>,
) -> (
    oneshot::Sender<Result<Vec<Rule>, String>>,
    tokio::task::JoinHandle<Result<Arc<Vec<Rule>>, String>>,
) {
    let (answer, answered) = oneshot::channel();
    let (started, running) = oneshot::channel();
    let listings = Arc::clone(listings);
    let task = tokio::spawn(async move {
        listings
            .get("t", || async move {
                started.send(()).unwrap();
                answered.await.unwrap()
            })
            .await
    });
    running.await.unwrap();
    (answer, task)
}

#[tokio::test]
async fn callers_of_one_tenant_share_one_load() {
    let listings = Arc::new(Rules::default());
    let (answer, first) = running(&listings).await;
    let waiting: Vec<_> = (0..4)
        .map(|_| {
            let listings = Arc::clone(&listings);
            tokio::spawn(async move { kept(&listings, "t").await })
        })
        .collect();
    settle().await;
    answer.send(Ok(listed(&["a", "b"]))).unwrap();
    assert_eq!(ids(&first.await.unwrap().unwrap()), ["a", "b"]);
    for caller in waiting {
        assert_eq!(caller.await.unwrap(), ["a", "b"]);
    }
    assert_eq!(kept(&listings, "t").await, ["a", "b"]);
}

/// The load of one tenant is still running when another's begins and ends.
#[tokio::test]
async fn tenants_load_at_once_and_apart() {
    let listings = Arc::new(Rules::default());
    let (answer, first) = running(&listings).await;
    assert_eq!(load(&listings, "u", &["b"]).await, ["b"]);
    answer.send(Ok(listed(&["a"]))).unwrap();
    first.await.unwrap().unwrap();
    assert_eq!(kept(&listings, "t").await, ["a"]);
    assert_eq!(kept(&listings, "u").await, ["b"]);
    // Nor does a write on one change the other.
    listings.forget("t", "b");
    listings.record("t", "c", Rule("c", "created"));
    assert_eq!(kept(&listings, "t").await, ["a", "c"]);
    assert_eq!(kept(&listings, "u").await, ["b"]);
}

/// Each caller that waited on a load that failed loads for itself, one at a
/// time, until one succeeds; the error is its own caller's alone.
#[tokio::test]
async fn a_failed_load_is_its_callers_and_the_next_loads_again() {
    let listings = Arc::new(Rules::default());
    let loads = Arc::new(AtomicUsize::new(0));
    let (answer, first) = running(&listings).await;
    let waiting: Vec<_> = (0..4)
        .map(|_| {
            let (listings, loads) = (Arc::clone(&listings), Arc::clone(&loads));
            tokio::spawn(async move {
                listings
                    .get("t", || async {
                        tokio::task::yield_now().await;
                        match loads.fetch_add(1, Ordering::SeqCst) {
                            0 => Err("second".to_owned()),
                            _ => Ok(listed(&["a"])),
                        }
                    })
                    .await
            })
        })
        .collect();
    settle().await;
    answer.send(Err("first".to_owned())).unwrap();
    assert_eq!(first.await.unwrap(), Err("first".to_owned()));
    let mut failed = Vec::new();
    for caller in waiting {
        match caller.await.unwrap() {
            Ok(rules) => assert_eq!(ids(&rules), ["a"]),
            Err(error) => failed.push(error),
        }
    }
    assert_eq!(failed, ["second"]);
    assert_eq!(loads.load(Ordering::SeqCst), 2);
}

#[tokio::test]
async fn a_caller_dropped_mid_load_hands_the_load_on() {
    let listings = Arc::new(Rules::default());
    let (_answer, first) = running(&listings).await;
    let next = {
        let listings = Arc::clone(&listings);
        tokio::spawn(async move { load(&listings, "t", &["a", "b"]).await })
    };
    settle().await;
    // Made during the load that is dropped: the next one, begun after it,
    // reads the tenant as it is now, whatever was noted.
    listings.forget("t", "a");
    first.abort();
    assert_eq!(next.await.unwrap(), ["a", "b"]);
    assert_eq!(kept(&listings, "t").await, ["a", "b"]);
}

/// A listing serves the moments before it began, not the one at which it had
/// already begun.
#[tokio::test]
async fn after_serves_the_kept_listing_only_when_it_began_after_the_moment() {
    let listings = Rules::default();
    let before = listings.now();
    // Time is counted in loads: nothing began in between.
    assert_eq!(listings.now(), before);
    let after = async |moment, found: &'static [&'static str]| {
        let loaded: Result<_, String> = listings
            .after("t", moment, || async { Ok(listed(found)) })
            .await;
        ids(&loaded.unwrap())
    };
    assert_eq!(after(before, &["a"]).await, ["a"]);
    assert_eq!(after(before, &["unread"]).await, ["a"]);
    let since = listings.now();
    assert_ne!(since, before);
    assert_eq!(after(since, &["a", "b"]).await, ["a", "b"]);
    assert_eq!(after(since, &["unread"]).await, ["a", "b"]);
    assert_eq!(kept(&listings, "t").await, ["a", "b"]);
}

/// The count of loads is the run's, so a load of another tenant does not make
/// a tenant's older listing pass for a newer one.
#[tokio::test]
async fn a_load_of_another_tenant_does_not_renew_a_listing() {
    let listings = Rules::default();
    load(&listings, "t", &["old"]).await;
    let since = listings.now();
    load(&listings, "u", &["other"]).await;
    let loaded: Result<_, String> = listings
        .after("t", since, || async { Ok(listed(&["new"])) })
        .await;
    assert_eq!(ids(&loaded.unwrap()), ["new"]);
}

/// What the run has now, without a load and without waiting for one: nothing
/// before the first listing, the older one while a newer is read.
#[tokio::test]
async fn kept_neither_loads_nor_waits() {
    let listings = Arc::new(Rules::default());
    let now = |tenant| listings.kept(tenant).map(|rules| ids(&rules));
    assert_eq!(now("t"), None);
    let (answer, first) = running(&listings).await;
    assert_eq!(now("t"), None);
    answer.send(Ok(listed(&["a"]))).unwrap();
    first.await.unwrap().unwrap();
    assert_eq!(now("t"), Some(vec!["a"]));
    assert_eq!(now("u"), None);
    let newer: Result<_, String> = listings
        .after("t", listings.now(), || async {
            assert_eq!(now("t"), Some(vec!["a"]));
            listings.forget("t", "a");
            assert_eq!(now("t"), Some(vec![]));
            Ok(listed(&["b"]))
        })
        .await;
    newer.unwrap();
    assert_eq!(now("t"), Some(vec!["b"]));
    listings.invalidate("t");
    assert_eq!(now("t"), None);
}

#[tokio::test]
async fn a_newer_listing_that_fails_leaves_the_kept_one() {
    let listings = Rules::default();
    load(&listings, "t", &["a"]).await;
    let failed = listings
        .after("t", listings.now(), || async { Err("refused") })
        .await;
    assert_eq!(failed, Err("refused"));
    assert_eq!(kept(&listings, "t").await, ["a"]);
}

#[tokio::test]
async fn the_runs_writes_change_the_kept_listing() {
    let listings = Rules::default();
    let read: Result<_, String> = listings
        .get("t", || async { Ok(listed(&["a", "b", "c"])) })
        .await;
    let read = read.unwrap();
    listings.forget("t", "b");
    listings.forget("t", "unknown");
    listings.record("t", "d", Rule("d", "created"));
    assert_eq!(kept(&listings, "t").await, ["a", "c", "d"]);
    // One listed already is not there twice: the run's own is what it holds.
    listings.record("t", "a", Rule("a", "created"));
    let now: Result<_, String> = listings.get("t", || async { Ok(Vec::new()) }).await;
    assert_eq!(
        *now.unwrap(),
        [
            Rule("c", "listed"),
            Rule("d", "created"),
            Rule("a", "created")
        ]
    );
    // What a caller already holds does not change under it.
    assert_eq!(ids(&read), ["a", "b", "c"]);
}

/// A load running when the run writes may have read the tenant before the
/// write: its answer is corrected, for its caller and for the run.
#[tokio::test]
async fn a_write_during_a_load_is_applied_to_its_answer() {
    let listings = Arc::new(Rules::default());
    let (answer, first) = running(&listings).await;
    listings.forget("t", "gone");
    listings.record("t", "new", Rule("new", "created"));
    listings.record("t", "brief", Rule("brief", "created"));
    listings.forget("t", "brief");
    answer.send(Ok(listed(&["gone", "a", "new"]))).unwrap();
    assert_eq!(
        *first.await.unwrap().unwrap(),
        [Rule("a", "listed"), Rule("new", "created")]
    );
    assert_eq!(kept(&listings, "t").await, ["a", "new"]);
}

/// Only a running load is owed the run's writes: none is held once it ended,
/// answered or failed, so a run of many writes keeps none of them.
#[tokio::test]
async fn a_write_is_held_only_while_a_load_runs() {
    let listings = Arc::new(Rules::default());
    let held = |listings: &Rules| {
        let slot = listings.tenants.known("t").unwrap();
        slot.turns.state().run(|state| state.held())
    };
    let (answer, first) = running(&listings).await;
    listings.record("t", "b", Rule("b", "created"));
    assert_eq!(held(&listings), 1);
    answer.send(Ok(listed(&["a"]))).unwrap();
    first.await.unwrap().unwrap();
    listings.record("t", "c", Rule("c", "created"));
    assert_eq!(held(&listings), 0);
    let failed = listings
        .after("t", listings.now(), || async { Err("refused") })
        .await;
    assert_eq!(failed, Err("refused"));
    listings.forget("t", "a");
    assert_eq!(held(&listings), 0);
    assert_eq!(kept(&listings, "t").await, ["b", "c"]);
}

/// A write during a newer load changes the kept listing now, and stays with
/// it when that load fails.
#[tokio::test]
async fn a_write_during_a_newer_load_is_kept_when_it_fails() {
    let listings = Arc::new(Rules::default());
    load(&listings, "t", &["a", "b"]).await;
    let failed = listings
        .after("t", listings.now(), || async {
            listings.forget("t", "a");
            listings.record("t", "c", Rule("c", "created"));
            Err("refused")
        })
        .await;
    assert_eq!(failed, Err("refused"));
    assert_eq!(kept(&listings, "t").await, ["b", "c"]);
}

/// A write no load overlaps is on the tenant when the next load begins, which
/// is read as it is: a rule deleted and made again under its id is there.
#[tokio::test]
async fn a_write_before_a_load_does_not_change_its_answer() {
    let listings = Rules::default();
    listings.forget("t", "early");
    assert_eq!(load(&listings, "t", &["a", "early"]).await, ["a", "early"]);
    listings.forget("t", "a");
    let loaded: Result<_, String> = listings
        .after("t", listings.now(), || async { Ok(listed(&["a"])) })
        .await;
    assert_eq!(ids(&loaded.unwrap()), ["a"]);
}

#[tokio::test]
async fn a_kept_failure_is_the_connectors_to_read() {
    let listings = Rules::default();
    assert_eq!(listings.failure("t"), None);
    listings.keep_failure("t", "refused".to_owned());
    assert_eq!(listings.failure("t").as_deref(), Some("refused"));
    assert_eq!(listings.failure("u"), None);
    // The listing is still read when asked for, and does not lift it.
    assert_eq!(load(&listings, "t", &["a"]).await, ["a"]);
    assert_eq!(listings.failure("t").as_deref(), Some("refused"));
    listings.invalidate("t");
    assert_eq!(listings.failure("t"), None);
}

/// A connector whose listing may be a failure of its own keeps it as the
/// listing: every caller of the run reads it, from one load.
#[tokio::test]
async fn a_failure_that_is_the_listing_is_kept() {
    let listings = Listings::<Result<Vec<Rule>, &str>>::default();
    for _ in 0..2 {
        let loaded: Result<_, String> = listings.get("t", || async { Ok(Err("capped")) }).await;
        assert_eq!(*loaded.unwrap(), Err("capped"));
    }
    let again: Result<_, String> = listings.get("t", || async { Ok(Ok(Vec::new())) }).await;
    assert_eq!(*again.unwrap(), Err("capped"));
}

#[tokio::test]
async fn invalidate_makes_the_next_caller_load_again() {
    let listings = Rules::default();
    load(&listings, "t", &["a"]).await;
    load(&listings, "u", &["u"]).await;
    listings.invalidate("t");
    listings.invalidate("unknown");
    assert_eq!(load(&listings, "t", &["b"]).await, ["b"]);
    assert_eq!(kept(&listings, "u").await, ["u"]);
}

/// The load of an earlier run answers its own caller, and neither holds up
/// the new run nor replaces what it reads.
#[tokio::test]
async fn a_load_running_when_the_run_begins_again_is_not_kept() {
    let listings = Arc::new(Rules::default());
    let (answer, first) = running(&listings).await;
    listings.invalidate("t");
    assert_eq!(load(&listings, "t", &["new"]).await, ["new"]);
    answer.send(Ok(listed(&["old"]))).unwrap();
    assert_eq!(ids(&first.await.unwrap().unwrap()), ["old"]);
    assert_eq!(kept(&listings, "t").await, ["new"]);
}

#[test]
fn a_marked_rule_is_told_by_its_exact_id() {
    let marked = opentide_compile::marker::Marked {
        id: "a1".to_owned(),
        uuids: vec!["u".to_owned()],
    };
    assert!(marked.is("a1"));
    assert!(!marked.is("u"));
    assert!(!marked.is("A1"));
}

/// The debug text of a connector names no tenant and no rule.
#[tokio::test]
async fn the_debug_text_holds_nothing_of_a_tenant() {
    let listings = Rules::default();
    load(&listings, "t", &["a"]).await;
    assert_eq!(format!("{listings:?}"), "Listings { .. }");
}

/// `proving` *gone* over loads that answer *answers* in turn, and how many
/// ran.
async fn proving(
    listings: &Rules,
    gone: Option<&str>,
    answers: &[&[&'static str]],
) -> (Option<Vec<&'static str>>, usize) {
    let loads = AtomicUsize::new(0);
    let found: Result<_, String> = listings
        .proving("t", gone, || async {
            Ok(listed(answers[loads.fetch_add(1, Ordering::SeqCst)]))
        })
        .await;
    let found = found.unwrap().map(|rules| ids(&rules));
    (found, loads.into_inner())
}

/// #4507: a rule answered not found is gone when no listing begun after that
/// holds it; a kept listing that does may predate its deletion.
#[tokio::test]
async fn a_rule_answered_not_found_is_judged_by_a_listing_begun_after() {
    // Nothing kept: the one load is begun after, and settles it either way.
    let listings = Rules::default();
    assert_eq!(
        proving(&listings, Some("a"), &[&["a", "b"]]).await,
        (None, 1)
    );
    let listings = Rules::default();
    assert_eq!(
        proving(&listings, Some("a"), &[&["b"]]).await,
        (Some(vec!["b"]), 1)
    );
    // The kept listing lacks it: nothing is loaded.
    assert_eq!(
        proving(&listings, Some("a"), &[]).await,
        (Some(vec!["b"]), 0)
    );
    // The kept listing holds it: the tenant is listed once more, and that
    // listing is the one kept.
    assert_eq!(
        proving(&listings, Some("b"), &[&["c"]]).await,
        (Some(vec!["c"]), 1)
    );
    assert_eq!(kept(&listings, "t").await, ["c"]);
    assert_eq!(
        proving(&listings, Some("c"), &[&["c", "d"]]).await,
        (None, 1)
    );
    assert_eq!(kept(&listings, "t").await, ["c", "d"]);
    // That listing contradicted an answer: it serves the run's others, for a
    // rule it holds and one it lacks.
    assert_eq!(proving(&listings, Some("d"), &[]).await, (None, 0));
    assert_eq!(
        proving(&listings, Some("e"), &[]).await,
        (Some(vec!["c", "d"]), 0)
    );
    // No rule to judge: as `get`.
    assert_eq!(
        proving(&listings, None, &[]).await,
        (Some(vec!["c", "d"]), 0)
    );
    // One that replaces it has contradicted nothing yet.
    let now = listings.now();
    let _: Result<_, String> = listings
        .after("t", now, || async { Ok(listed(&["d"])) })
        .await;
    assert_eq!(
        proving(&listings, Some("d"), &[&["f"]]).await,
        (Some(vec!["f"]), 1)
    );
}

/// #4724: a rule answered not found is not dropped from the listing: the
/// tenant is listed again, and the lookup reads what it then holds.
#[tokio::test]
async fn a_doubted_rule_is_found_or_not_as_the_tenant_lists_it_again() {
    let listings = Rules::default();
    // Nothing kept: nothing to doubt.
    listings.doubt("t", "a");
    load(&listings, "t", &["a", "b"]).await;
    // One the listing does not hold is no reason to list again.
    listings.doubt("t", "c");
    assert_eq!(kept(&listings, "t").await, ["a", "b"]);
    listings.doubt("t", "a");
    let failed = listings.get("t", || async { Err("refused") }).await;
    assert_eq!(failed, Err("refused"));
    assert_eq!(load(&listings, "t", &["b"]).await, ["b"]);
    assert_eq!(kept(&listings, "t").await, ["b"]);
    // Another rule's later answer lists the tenant again too.
    listings.doubt("t", "b");
    assert_eq!(load(&listings, "t", &[]).await, [""; 0]);
}

/// Credentials that reach none of a tenant's rules list it once more, not
/// once for each rule.
#[tokio::test]
async fn a_listing_read_again_that_holds_a_doubted_rule_serves_the_run() {
    let listings = Rules::default();
    load(&listings, "t", &["a", "b", "c"]).await;
    listings.doubt("t", "a");
    assert_eq!(
        load(&listings, "t", &["a", "b", "c"]).await,
        ["a", "b", "c"]
    );
    for id in ["a", "b", "c"] {
        listings.doubt("t", id);
        assert_eq!(kept(&listings, "t").await, ["a", "b", "c"]);
    }
    listings.invalidate("t");
    load(&listings, "t", &["a"]).await;
    listings.doubt("t", "a");
    assert_eq!(load(&listings, "t", &[]).await, [""; 0]);
}

/// A listing begun before the not-found answer cannot settle it: the next
/// lookup lists the tenant again.
#[tokio::test]
async fn a_listing_begun_before_the_answer_does_not_settle_it() {
    let listings = Rules::default();
    load(&listings, "t", &["a", "b"]).await;
    let begun_before = listings
        .after("t", listings.now(), || async {
            listings.doubt("t", "a");
            Ok::<_, String>(listed(&["a", "b"]))
        })
        .await;
    assert!(begun_before.is_ok());
    assert_eq!(load(&listings, "t", &["b"]).await, ["b"]);
    assert_eq!(kept(&listings, "t").await, ["b"]);
}

/// A later answer about another rule is not settled by a listing begun
/// before it, though that listing settles the first.
#[tokio::test]
async fn a_listing_settles_only_the_answers_before_it() {
    let listings = Rules::default();
    load(&listings, "t", &["a", "b"]).await;
    listings.doubt("t", "a");
    let read: Result<_, String> = listings
        .get("t", || async {
            listings.doubt("t", "b");
            Ok(listed(&["b"]))
        })
        .await;
    assert_eq!(ids(&read.unwrap()), ["b"]);
    assert_eq!(load(&listings, "t", &[]).await, [""; 0]);
}

/// A listing *load* reads anew, whatever is kept.
async fn anew(listings: &Rules, found: &[&'static str]) -> Vec<&'static str> {
    let read: Result<_, String> = listings
        .after("t", listings.now(), || async { Ok(listed(found)) })
        .await;
    ids(&read.unwrap())
}

/// A vendor's list may show a rule late. One this run created stays in the
/// run's listing, so a second lookup of it does not create a second rule.
#[tokio::test]
async fn a_rule_the_run_created_outlives_a_listing_that_lacks_it() {
    let listings = Rules::default();
    load(&listings, "t", &["a"]).await;
    listings.record("t", "new", Rule("new", "created"));
    assert_eq!(anew(&listings, &["a"]).await, ["a", "new"]);
    assert_eq!(kept(&listings, "t").await, ["a", "new"]);
    // Again, and for the caller that settles another rule's answer.
    assert_eq!(
        proving(&listings, Some("a"), &[&[]]).await,
        (Some(vec!["new"]), 1)
    );
    // Once the tenant lists it, the tenant's is the one held.
    let read: Result<_, String> = listings
        .after("t", listings.now(), || async { Ok(listed(&["new"])) })
        .await;
    assert_eq!(*read.unwrap(), [Rule("new", "listed")]);
    // Until the run deletes it.
    listings.forget("t", "new");
    assert_eq!(anew(&listings, &["a"]).await, ["a"]);
}

/// A rule the run created is gone like any other: the tenant answers not
/// found for it, and a listing begun after that lacks it.
#[tokio::test]
async fn a_rule_the_run_created_is_gone_on_an_answer_and_a_later_listing() {
    for doubted in [true, false] {
        let listings = Rules::default();
        load(&listings, "t", &["a"]).await;
        listings.record("t", "new", Rule("new", "created"));
        if doubted {
            // A load begun before the answer says nothing of it.
            let read: Result<_, String> = listings
                .after("t", listings.now(), || async {
                    listings.doubt("t", "new");
                    Ok(listed(&["a"]))
                })
                .await;
            assert_eq!(ids(&read.unwrap()), ["a", "new"]);
            assert_eq!(load(&listings, "t", &["a"]).await, ["a"]);
        } else {
            assert_eq!(
                proving(&listings, Some("new"), &[&["a"]]).await,
                (Some(vec!["a"]), 1)
            );
        }
        assert_eq!(anew(&listings, &["a"]).await, ["a"]);
        // Made again under the same id, it is there again.
        listings.record("t", "new", Rule("new", "again"));
        assert_eq!(anew(&listings, &["a"]).await, ["a", "new"]);
    }
}

/// A rule created before the run listed the tenant is held as well.
#[tokio::test]
async fn a_rule_created_before_any_listing_is_in_the_first() {
    let listings = Rules::default();
    listings.record("t", "new", Rule("new", "created"));
    assert_eq!(load(&listings, "t", &["a"]).await, ["a", "new"]);
}

/// Answered not found, then listed: the rule is there, so a listing that lacks
/// it after that is late again, not proof that the rule is gone.
#[tokio::test]
async fn a_rule_the_run_created_that_is_listed_after_an_answer_stays() {
    let listings = Rules::default();
    listings.record("t", "new", Rule("new", "created"));
    assert_eq!(
        proving(&listings, Some("new"), &[&["new"]]).await,
        (None, 1)
    );
    assert_eq!(anew(&listings, &["a"]).await, ["a", "new"]);
}

/// The answer came while the tenant's first listing was read, so that listing
/// may predate it: the next lookup lists the tenant again, as it does when a
/// listing was already kept.
#[tokio::test]
async fn an_answer_during_the_first_load_is_not_settled_by_it() {
    for before in [None, Some(&["b"])] {
        let listings = Rules::default();
        if let Some(before) = before {
            load(&listings, "t", before).await;
        }
        let read: Result<_, String> = listings
            .after("t", listings.now(), || async {
                listings.doubt("t", "a");
                Ok(listed(&["a", "b"]))
            })
            .await;
        assert_eq!(ids(&read.unwrap()), ["a", "b"]);
        assert_eq!(load(&listings, "t", &["b"]).await, ["b"], "{before:?}");
        assert_eq!(kept(&listings, "t").await, ["b"]);
    }
}

/// A rule the run creates under an id answered not found while the tenant was
/// listed is there: the answer before it is no reason to list again.
#[tokio::test]
async fn a_rule_created_after_an_answer_in_the_same_load_is_not_doubted() {
    let listings = Rules::default();
    let read: Result<_, String> = listings
        .get("t", || async {
            listings.doubt("t", "a");
            listings.record("t", "a", Rule("a", "created"));
            Ok(listed(&["b"]))
        })
        .await;
    assert_eq!(ids(&read.unwrap()), ["b", "a"]);
    assert_eq!(kept(&listings, "t").await, ["b", "a"]);
}

/// A listing that holds a rule answered not found contradicts such answers
/// only while it is the one kept: a newer one in its place has not.
#[test]
fn a_listing_no_longer_kept_contradicts_nothing() {
    let loads = Locked::new(Loads::new());
    let clock = Since::new(&loads);
    let mut state = State::<Vec<Rule>>::new();
    let answered = state.answered("a", &clock);
    let read = |state: &mut State<Vec<Rule>>, after| match state.serve(after, &clock) {
        Served::Load(begun) => (begun, state.finish(begun, listed(&["a"]))),
        Served::Kept(..) => panic!("no kept listing is new enough"),
    };
    let (first, old) = read(&mut state, answered);
    let (second, new) = read(&mut state, state::now(&clock));
    let again = state.answered("a", &clock);
    let of_first = state.judge(first, &old, "a", answered);
    assert!(matches!(of_first, Verdict::Listed));
    let unsettled = state.judge(second, &new, "a", again);
    assert!(matches!(unsettled, Verdict::ListAgain(_)));
    let of_second = state.judge(second, &new, "a", answered);
    assert!(matches!(of_second, Verdict::Listed));
    let settled = state.judge(second, &new, "a", again);
    assert!(matches!(settled, Verdict::Listed));
}
