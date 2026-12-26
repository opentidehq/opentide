//! Ctrl-C on a network call: the one watch every command that talks to a
//! tenant (or the skills repository) puts around its request.

use opentide_connectors::ConnectorError;
use std::time::Duration;
use tokio_util::sync::CancellationToken;

/// How often a press of Ctrl-C is looked for while a call runs.
const POLL: Duration = Duration::from_millis(50);

/// Runs *work* with Ctrl-C watched: a press cancels *cancel*, which the work
/// answers to (a runner stops its call on the tenant where the API allows
/// it) and ends with [`ConnectorError::Cancelled`]. After a press no work
/// starts, so an answer that comes at once cannot be taken in its place.
pub async fn watched<T>(
    work: impl std::future::Future<Output = Result<T, ConnectorError>>,
    cancel: &CancellationToken,
    interrupted: &(dyn Fn() -> bool + Sync),
) -> Result<T, ConnectorError> {
    if interrupted() {
        cancel.cancel();
        return Err(ConnectorError::Cancelled);
    }
    let watch = async {
        while !interrupted() {
            tokio::time::sleep(POLL).await;
        }
        cancel.cancel();
        std::future::pending::<()>().await;
    };
    tokio::select! {
        result = work => result,
        () = watch => Err(ConnectorError::Cancelled),
    }
}

/// Runs *work* with Ctrl-C watched, and answers with the work's own output,
/// never dropping it: a press cancels *cancel* and the work runs on to its
/// end, which is when every backtest has cancelled and deleted what it started
/// on its tenant (a Datadog historical job; `Backtester::settle`). [`watched`]
/// has the same shape (its watch never resolves, so it does not drop its work
/// either); this one says so in its type, returning the work's own output
/// where `watched` answers `Cancelled` only for a work that returns nothing
/// else. The process's own Ctrl-C handler bounds the wait: a second press, or
/// the settle bound, ends the process and names the jobs that may remain.
pub async fn watched_to_settle<T>(
    work: impl std::future::Future<Output = T>,
    cancel: &CancellationToken,
    interrupted: &(dyn Fn() -> bool + Sync),
) -> T {
    let mut work = std::pin::pin!(work);
    let watch = async {
        while !interrupted() {
            tokio::time::sleep(POLL).await;
        }
        cancel.cancel();
    };
    tokio::select! {
        result = &mut work => return result,
        () = watch => {}
    }
    work.await
}

#[cfg(test)]
mod tests {
    use super::*;

    fn run<T>(work: impl std::future::Future<Output = T>) -> T {
        tokio::runtime::Builder::new_current_thread()
            .enable_time()
            .build()
            .unwrap()
            .block_on(work)
    }

    #[test]
    fn work_that_finishes_is_not_cancelled() {
        let cancel = CancellationToken::new();
        let answer = run(watched(async { Ok(7) }, &cancel, &|| false));
        assert!(matches!(answer, Ok(7)));
        assert!(!cancel.is_cancelled());
    }

    #[test]
    fn a_press_cancels_the_token_and_ends_the_work() {
        let cancel = CancellationToken::new();
        // The work ends when the token is cancelled, as a runner's does, so
        // it only returns once the press has cancelled the token.
        let work = async {
            cancel.cancelled().await;
            Err::<(), _>(ConnectorError::Cancelled)
        };
        // The press comes while the work runs: not at the first look.
        let looked = std::sync::atomic::AtomicBool::new(false);
        let pressed = || looked.swap(true, std::sync::atomic::Ordering::SeqCst);
        let answer = run(watched(work, &cancel, &pressed));
        assert!(matches!(answer, Err(ConnectorError::Cancelled)));
        assert!(cancel.is_cancelled());
    }

    /// Work that would answer at once is not begun after a press.
    #[test]
    fn no_work_starts_after_a_press() {
        // A fair choice between the two would let the work win half the time.
        for _ in 0..32 {
            let cancel = CancellationToken::new();
            let begun = std::cell::Cell::new(false);
            let work = async {
                begun.set(true);
                Ok(7)
            };
            let answer = run(watched(work, &cancel, &|| true));
            assert!(matches!(answer, Err(ConnectorError::Cancelled)));
            assert!(cancel.is_cancelled());
            assert!(!begun.get());
        }
    }

    /// A press does not drop the work: it runs on, past the press, to the end
    /// (its cleanup), and its own answer comes back.
    #[test]
    fn a_press_cancels_the_token_and_waits_for_the_work_to_settle() {
        let cancel = CancellationToken::new();
        let settled = std::sync::atomic::AtomicBool::new(false);
        let work = async {
            cancel.cancelled().await;
            // The cleanup that runs after the cancel, which a drop would skip.
            tokio::time::sleep(Duration::from_millis(200)).await;
            settled.store(true, std::sync::atomic::Ordering::SeqCst);
            7
        };
        let answer = run(watched_to_settle(work, &cancel, &|| true));
        assert_eq!(answer, 7);
        assert!(settled.load(std::sync::atomic::Ordering::SeqCst));
        assert!(cancel.is_cancelled());
    }

    #[test]
    fn work_that_finishes_without_a_press_is_not_cancelled() {
        let cancel = CancellationToken::new();
        assert_eq!(run(watched_to_settle(async { 3 }, &cancel, &|| false)), 3);
        assert!(!cancel.is_cancelled());
    }
}
