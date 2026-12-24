//! The verdict of a `validate` run (#4597): from what each error finding is,
//! which checks fail, whether the run fails, and its exit code.
//!
//! [`verdict`] is proved over the run's own report, each finding read as a
//! [`Seen`]: the run passes exactly when no check found an error (and, under
//! `--strict`, no warning that counts), and every error fails at least one of
//! the checks that ran. A check fails on the errors that are its own (`owns`),
//! and the one chosen by [`fallback`] on those no check that ran owns, such as
//! one a host's compile check returns under a code of its own: whether each
//! code is listed is not provable here, as the codes are text, and the rule
//! does not depend on it.

use vstd::prelude::*;

use super::{Check, Report};
use crate::diagnostic::Diagnostic;

/// What the verdict reads of an error finding.
#[expect(
    clippy::struct_excessive_bools,
    reason = "independent facts of one finding, read together by `fails`"
)]
#[verus_verify]
#[derive(Clone, Copy, Debug)]
pub(super) struct Seen {
    /// For each check, at its place in `Check::ALL` ([`place`]), whether the
    /// finding's code is one of the check's own.
    pub(super) listed: [bool; 7],
    /// It is about the workspace's configuration: its object says so, or its
    /// code does (`drift_policy_invalid`, whose findings name no object).
    pub(super) configuration: bool,
    /// The query engine found it.
    pub(super) engine: bool,
    /// Its code is a platform model's constraint code.
    pub(super) constraint: bool,
    /// Its code says the scope selected nothing (`scope_no_match`,
    /// `file_not_found`).
    pub(super) scope: bool,
}

/// The place of *check* in `Check::ALL`.
#[verus_spec(r =>
    ensures
        r == place_of(check),
        r < 7,
)]
pub(super) const fn place(check: Check) -> usize {
    match check {
        Check::IdUniqueness => 0,
        Check::UuidFormat => 1,
        Check::Schema => 2,
        Check::Cve => 3,
        Check::SharingConfig => 4,
        Check::Configuration => 5,
        Check::Queries => 6,
    }
}

/// Whether *seen* is a platform block's model finding under its own
/// constraint code, which the `schema` check runs: not the query engine's
/// finding under the same code, nor a configuration file's.
#[verus_spec(r =>
    ensures
        r == model_constraint_of(*seen),
)]
pub(super) const fn model_constraint(seen: &Seen) -> bool {
    !seen.configuration && !seen.engine && seen.constraint
}

/// Whether *seen* fails *check*.
#[verus_spec(r =>
    ensures
        r == owns(check, *seen),
)]
fn fails(check: Check, seen: &Seen) -> bool {
    let listed = seen.listed[place(check)];
    match check {
        Check::Configuration => seen.configuration,
        Check::Queries => seen.engine || listed,
        Check::Schema => (listed && !seen.configuration) || model_constraint(seen) || seen.scope,
        Check::UuidFormat => (listed && !seen.configuration) || seen.scope,
        Check::IdUniqueness | Check::Cve | Check::SharingConfig => listed && !seen.configuration,
    }
}

/// Whether one of the checks *run* owns *seen*.
#[verus_spec(r =>
    ensures
        r == placed(run@, *seen),
)]
fn is_placed(run: &[Check], seen: &Seen) -> bool {
    let mut k = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= run@.len(),
            forall|j: int| 0 <= j < k ==> !owns(#[trigger] run@[j], *seen),
        decreases run@.len() - k,
    ))]
    while k < run.len() {
        if fails(run[k], seen) {
            return true;
        }
        k += 1;
    }
    false
}

/// The place in *run* of the check that fails on an error none of them owns:
/// `schema`, which reads every object and runs the host's compile check, else
/// the first.
#[verus_spec(r =>
    requires
        run@.len() > 0,
    ensures
        r < run@.len(),
        run@.contains(Check::Schema) ==> run@[r as int] == Check::Schema,
        !run@.contains(Check::Schema) ==> r == 0,
)]
fn fallback(run: &[Check]) -> usize {
    let mut k = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= run@.len(),
            forall|j: int| 0 <= j < k ==> #[trigger] run@[j] != Check::Schema,
        decreases run@.len() - k,
    ))]
    while k < run.len() {
        if let Check::Schema = run[k] {
            return k;
        }
        k += 1;
    }
    0
}

/// A check's status, as the report writes it.
#[verus_spec(r =>
    ensures
        r@ == status_of(failed),
)]
const fn status(failed: bool) -> &'static str {
    if failed { "failed" } else { "passed" }
}

/// What a run came to.
#[verus_verify]
#[derive(Debug)]
pub(super) struct Verdict {
    /// Whether the run fails.
    pub(super) failed: bool,
    /// Whether a warning `--strict` counts was found.
    pub(super) warned: bool,
    /// Each check run with its status, in the order they were given.
    pub(super) checks: Vec<(Check, &'static str)>,
}

/// Whether *counts* says so of any of *warnings*.
#[verus_spec(r =>
    requires
        forall|warning: &Diagnostic| #[trigger] counts.requires((warning,)),
    ensures
        r ==> exists|i: int|
            0 <= i < warnings@.len() && #[trigger] counts.ensures((&warnings@[i],), true),
        !r ==> forall|i: int|
            0 <= i < warnings@.len() ==> #[trigger] counts.ensures((&warnings@[i],), false),
)]
fn any_counts<C: Fn(&Diagnostic) -> bool>(warnings: &[Diagnostic], counts: C) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= warnings@.len(),
            forall|warning: &Diagnostic| #[trigger] counts.requires((warning,)),
            forall|j: int| 0 <= j < i ==> #[trigger] counts.ensures((&warnings@[j],), false),
        decreases warnings@.len() - i,
    ))]
    while i < warnings.len() {
        if counts(&warnings[i]) {
            return true;
        }
        i += 1;
    }
    false
}

/// Marks in *fails_on* the checks of *run* that *issue* fails: each that owns
/// it, and the one at *spare* when it is *unplaced*. (A `Vec`, not a slice:
/// Verus refuses the coercion of a `&mut Vec`.)
#[verus_spec(
    requires
        old(fails_on)@.len() == run@.len(),
    ensures
        final(fails_on)@.len() == run@.len(),
        forall|j: int|
            0 <= j < run@.len() ==> (#[trigger] final(fails_on)@[j] <==> old(fails_on)@[j] || owns(
                run@[j],
                *issue,
            ) || (unplaced && j == spare)),
)]
fn mark(run: &[Check], issue: &Seen, unplaced: bool, spare: usize, fails_on: &mut Vec<bool>) {
    let mut k = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= run@.len(),
            fails_on@.len() == run@.len(),
            old(fails_on)@.len() == run@.len(),
            forall|j: int|
                0 <= j < k ==> (#[trigger] fails_on@[j] <==> old(fails_on)@[j] || owns(
                    run@[j],
                    *issue,
                ) || (unplaced && j == spare)),
            forall|j: int| k <= j < run@.len() ==> #[trigger] fails_on@[j] == old(fails_on)@[j],
        decreases run@.len() - k,
    ))]
    while k < run.len() {
        if fails(run[k], issue) || (unplaced && k == spare) {
            fails_on.set(k, true);
        }
        k += 1;
    }
}

/// What a run of the checks *run* that made *report* comes to: *seen* what the
/// verdict reads of an error, *counts* whether `--strict` counts a warning.
///
/// Proved, whatever *seen* and *counts* answer (`Found`):
/// - the run passes exactly when the report holds no error and, under
///   *strict*, no warning that counts;
/// - each check run is listed, in order, as `failed` exactly when an error is
///   its own (`owns`), or it is the one chosen for those no check run owns;
/// - so, when any check ran, every error fails at least one of them, and a
///   check that failed fails the run.
#[verus_spec(r =>
    requires
        forall|issue: &Diagnostic| #[trigger] seen.requires((issue,)),
        forall|warning: &Diagnostic| #[trigger] counts.requires((warning,)),
    ensures
        r.warned ==> exists|i: int|
            0 <= i < report.warnings@.len() && #[trigger] counts.ensures(
                (&report.warnings@[i],),
                true,
            ),
        !r.warned ==> forall|i: int|
            0 <= i < report.warnings@.len() ==> #[trigger] counts.ensures(
                (&report.warnings@[i],),
                false,
            ),
        !r.failed <==> report.issues@.len() == 0 && !(strict && r.warned),
        r.checks@.len() == run@.len(),
        forall|k: int| 0 <= k < run@.len() ==> (#[trigger] r.checks@[k]).0 == run@[k],
        exists|found: Seq<Seen>, spare: int|
            {
                &&& #[trigger] read_as(seen, report.issues@, found)
                &&& #[trigger] judged(run@, found, spare, r.checks@)
                &&& run@.contains(Check::Schema) ==> run@[spare] == Check::Schema
                &&& run@.len() > 0 ==> every_error_fails(run@, found, r.checks@)
            },
        forall|k: int|
            0 <= k < run@.len() && (#[trigger] r.checks@[k]).1@ == status_of(true) ==> r.failed,
)]
pub(super) fn verdict<S: Fn(&Diagnostic) -> Seen, C: Fn(&Diagnostic) -> bool>(
    report: &Report,
    run: &[Check],
    strict: bool,
    seen: S,
    counts: C,
) -> Verdict {
    let spare = if run.is_empty() { 0 } else { fallback(run) };
    let mut fails_on: Vec<bool> = Vec::new();
    let mut k = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= run@.len(),
            fails_on@.len() == k,
            forall|j: int| 0 <= j < k ==> !#[trigger] fails_on@[j],
        decreases run@.len() - k,
    ))]
    while k < run.len() {
        fails_on.push(false);
        k += 1;
    }
    proof_decl! { let ghost mut found: Seq<Seen> = Seq::empty(); }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= report.issues@.len(),
            forall|issue: &Diagnostic| #[trigger] seen.requires((issue,)),
            read_as(seen, report.issues@.take(i as int), found),
            fails_on@.len() == run@.len(),
            forall|j: int|
                0 <= j < run@.len() ==> (#[trigger] fails_on@[j] <==> fails_in(
                    run@,
                    found,
                    spare as int,
                    j,
                )),
        decreases report.issues@.len() - i,
    ))]
    while i < report.issues.len() {
        let issue = seen(&report.issues[i]);
        let unplaced = !is_placed(run, &issue);
        proof_decl! { let ghost was = found; let ghost before = fails_on@; }
        mark(run, &issue, unplaced, spare, &mut fails_on);
        proof! {
            found = found.push(issue);
            assert(report.issues@.take(i + 1).drop_last() =~= report.issues@.take(i as int));
            assert forall|j: int| 0 <= j < run@.len() implies (#[trigger] fails_on@[j] <==> fails_in(
                run@,
                found,
                spare as int,
                j,
            )) by {
                lemma_one_more(run@, was, issue, spare as int, j);
                assert(before[j] <==> fails_in(run@, was, spare as int, j));
            }
        }
        i += 1;
    }
    let warned = any_counts(&report.warnings, counts);
    let mut checks: Vec<(Check, &'static str)> = Vec::new();
    let mut k = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= run@.len(),
            fails_on@.len() == run@.len(),
            checks@.len() == k,
            forall|j: int|
                0 <= j < k ==> (#[trigger] checks@[j]).0 == run@[j] && checks@[j].1@ == status_of(
                    fails_on@[j],
                ),
        decreases run@.len() - k,
    ))]
    while k < run.len() {
        checks.push((run[k], status(fails_on[k])));
        k += 1;
    }
    let failed = !report.issues.is_empty() || (strict && warned);
    let verdict = Verdict {
        failed,
        warned,
        checks,
    };
    proof! {
        assert(report.issues@.take(i as int) =~= report.issues@);
        assert(read_as(seen, report.issues@, found));
        lemma_statuses_differ();
        assert(judged(run@, found, spare as int, verdict.checks@));
        if run@.len() > 0 {
            lemma_every_error_fails(run@, found, spare as int, verdict.checks@);
        } else {
            assert(!run@.contains(Check::Schema));
        }
        assert(run@.contains(Check::Schema) ==> run@[spare as int] == Check::Schema);
        assert(run@.len() > 0 ==> every_error_fails(run@, found, verdict.checks@));
        assert forall|k: int|
            0 <= k < run@.len() && (#[trigger] verdict.checks@[k]).1@ == status_of(true) implies failed by {
            assert(fails_on@[k]);
            assert(fails_in(run@, found, spare as int, k));
        }
    }
    verdict
}

/// The exit code: 2 for a run that refused an option before it checked
/// anything, else 1 for one that failed.
///
/// Proved: 0 exactly for a run that checked and did not fail. *refused* is the
/// refusal itself, so it cannot be given in the place of *failed*.
#[verus_spec(r =>
    ensures
        r == 0 <==> refused is None && !failed,
        refused is Some <==> r == 2,
        r == 0 || r == 1 || r == 2,
)]
pub(super) const fn exit_code<R>(refused: Option<&R>, failed: bool) -> i32 {
    if refused.is_some() {
        2
    } else if failed {
        1
    } else {
        0
    }
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

/// A finding, read only by what `verdict` is given to read it: not modelled.
#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExDiagnostic(Diagnostic);

/// The report's counts, which the verdict does not read.
#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExStats(super::Stats);

/// The place of `check` in `Check::ALL`.
pub(super) open spec fn place_of(check: Check) -> int {
    match check {
        Check::IdUniqueness => 0,
        Check::UuidFormat => 1,
        Check::Schema => 2,
        Check::Cve => 3,
        Check::SharingConfig => 4,
        Check::Configuration => 5,
        Check::Queries => 6,
    }
}

/// A platform model's own finding, under one of its constraint codes.
pub(super) open spec fn model_constraint_of(seen: Seen) -> bool {
    seen.constraint && !seen.engine && !seen.configuration
}

/// Whether a finding is `check`'s own, so it fails it: a configuration
/// finding is the `configuration` check's, whatever its code; the engine's is
/// the `queries` check's; an empty scope's, the checks' that read objects;
/// any other goes by its code, but for `configuration`.
pub(super) open spec fn owns(check: Check, seen: Seen) -> bool {
    let listed = seen.listed[place_of(check)];
    match check {
        Check::Configuration => seen.configuration,
        Check::Queries => seen.engine || listed,
        _ => {
            ||| listed && !seen.configuration
            ||| check == Check::Schema && model_constraint_of(seen)
            ||| (check == Check::Schema || check == Check::UuidFormat) && seen.scope
        },
    }
}

/// Whether one of the checks `run` owns the finding.
pub(super) open spec fn placed(run: Seq<Check>, seen: Seen) -> bool {
    exists|k: int| 0 <= k < run.len() && owns(#[trigger] run[k], seen)
}

/// Whether `found` is what `seen` read of each of `issues`, in order.
#[verifier::prophetic]
pub(super) open spec fn read_as<S: Fn(&Diagnostic) -> Seen>(
    seen: S,
    issues: Seq<Diagnostic>,
    found: Seq<Seen>,
) -> bool {
    &&& found.len() == issues.len()
    &&& forall|i: int| 0 <= i < issues.len() ==> seen.ensures((&issues[i],), #[trigger] found[i])
}

/// Whether an error of `found` fails the check at `k` of `run`: one it owns, or
/// one none of them owns when it is the check at `spare`.
pub(super) open spec fn fails_in(run: Seq<Check>, found: Seq<Seen>, spare: int, k: int) -> bool {
    exists|i: int|
        0 <= i < found.len() && (owns(run[k], #[trigger] found[i]) || (k == spare && !placed(
            run,
            found[i],
        )))
}

/// Whether `checks` says of each check of `run` whether it failed.
pub(super) open spec fn judged(
    run: Seq<Check>,
    found: Seq<Seen>,
    spare: int,
    checks: Seq<(Check, &'static str)>,
) -> bool {
    &&& checks.len() == run.len()
    &&& run.len() > 0 ==> 0 <= spare < run.len()
    &&& forall|k: int|
        0 <= k < run.len() ==> (#[trigger] checks[k]).1@ == status_of(
            fails_in(run, found, spare, k),
        )
}

/// Whether each error fails a check that ran: one that owns it, when one does.
pub(super) open spec fn every_error_fails(
    run: Seq<Check>,
    found: Seq<Seen>,
    checks: Seq<(Check, &'static str)>,
) -> bool {
    forall|i: int| 0 <= i < found.len() ==> fails_one(run, #[trigger] found[i], checks)
}

/// Whether the error `seen` fails a check that ran: one that owns it, when one
/// does.
pub(super) open spec fn fails_one(
    run: Seq<Check>,
    seen: Seen,
    checks: Seq<(Check, &'static str)>,
) -> bool {
    exists|k: int|
        0 <= k < run.len() && (#[trigger] checks[k]).1@ == status_of(true) && (placed(run, seen)
            ==> owns(run[k], seen))
}

/// The word for a check that failed, or passed.
pub(super) open spec fn status_of(failed: bool) -> Seq<char> {
    if failed {
        "failed"@
    } else {
        "passed"@
    }
}

/// The two words are not one.
proof fn lemma_statuses_differ()
    ensures
        status_of(true) != status_of(false),
{
    reveal_strlit("failed");
    reveal_strlit("passed");
    assert("failed"@[0] == 'f');
    assert("passed"@[0] == 'p');
}

/// One error more fails the check at `k` when it is its own, or left to it.
proof fn lemma_one_more(run: Seq<Check>, found: Seq<Seen>, seen: Seen, spare: int, k: int)
    ensures
        fails_in(run, found.push(seen), spare, k) <==> fails_in(run, found, spare, k) || owns(
            run[k],
            seen,
        ) || (k == spare && !placed(run, seen)),
{
    let more = found.push(seen);
    assert(more[found.len() as int] == seen);
    if fails_in(run, found, spare, k) {
        let i = choose|i: int|
            0 <= i < found.len() && (owns(run[k], #[trigger] found[i]) || (k == spare && !placed(
                run,
                found[i],
            )));
        assert(more[i] == found[i]);
    }
    if fails_in(run, more, spare, k) {
        let i = choose|i: int|
            0 <= i < more.len() && (owns(run[k], #[trigger] more[i]) || (k == spare && !placed(
                run,
                more[i],
            )));
        if i < found.len() {
            assert(more[i] == found[i]);
        }
    }
}

/// No error is left without a check that failed on it.
proof fn lemma_every_error_fails(
    run: Seq<Check>,
    found: Seq<Seen>,
    spare: int,
    checks: Seq<(Check, &'static str)>,
)
    requires
        run.len() > 0,
        judged(run, found, spare, checks),
    ensures
        every_error_fails(run, found, checks),
{
    assert forall|i: int| 0 <= i < found.len() implies fails_one(
        run,
        #[trigger] found[i],
        checks,
    ) by {
        let k = if placed(run, found[i]) {
            choose|k: int| 0 <= k < run.len() && owns(#[trigger] run[k], found[i])
        } else {
            spare
        };
        assert(fails_in(run, found, spare, k));
        assert(checks[k].1@ == status_of(true));
    }
}

} // verus!
