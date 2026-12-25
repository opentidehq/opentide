//! What an edit means for the findings kept of every object, proved with Verus (#4807,
//! `.agents/skills/verus/SKILL.md`): which files are checked again, and which keep the findings
//! they have.
//!
//! The workspace says of each change which files it touched and what it means for the others
//! ([`Others`]). Changes may come several at a time before the next check: [`Owed`] adds them up,
//! and [`Owed::plan`] decides what the check runs. Proved, for any series of changes and checks
//! (`theorem_kept_equals_fresh`): **if each change keeps its promise (`stands`), the findings
//! kept after each check are the ones a run over every object would find**, on every file. A
//! change's promise is about the findings just before it, and the check compares with the ones
//! kept, which may be several changes old: the proof is that this is enough.
//!
//! The promise itself is not proved. It is what `Workspace::invalidate` says of a change, over all
//! the checks `validate` runs, and `kept_findings_equal_a_fresh_run_after_random_edits` plays it.
//! A normal build erases the specs and proofs.

use std::collections::BTreeSet;
use std::path::PathBuf;

use vstd::prelude::*;

/// What changes mean for the kept findings of the files they did not touch, the least first.
#[verus_verify]
#[derive(Debug, Clone, Copy)]
pub(super) enum Others {
    /// They are what a run would make.
    Stand,
    /// The ones that may hold an object's name are checked again
    /// ([`Renamed::may_word`](opentide_workspace::Renamed::may_word)).
    MayWordAName,
    /// Something the checks of other objects read changed: every object is checked again.
    Stale,
}

/// A set of files.
#[verus_verify(external_body)]
pub(super) struct Files(BTreeSet<PathBuf>);

/// What the next check owes the kept findings, for the changes since the last one.
#[verus_verify]
pub(super) struct Owed {
    others: Others,
    /// The object files to check again.
    files: Files,
    /// A deployment state shard changed: the shards are scanned again.
    states: bool,
}

/// What a check runs.
#[verus_verify]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Plan {
    /// Every object.
    Every,
    /// What is kept stands, but for the files owed (when `files`) and the deployment state shards
    /// (when `states`).
    Kept {
        /// The files owed are checked again.
        files: bool,
        /// The shards are scanned again.
        states: bool,
    },
}

#[verus_verify]
impl Files {
    #[verus_verify(external_body)]
    #[verus_spec(r => ensures r@ == Set::<PathBuf>::empty())]
    fn none() -> Self {
        Files(BTreeSet::new())
    }

    #[verus_verify(external_body)]
    #[verus_spec(ensures final(self)@ == old(self)@.union(files@.to_set()))]
    fn add(&mut self, files: Vec<PathBuf>) {
        self.0.extend(files);
    }

    #[verus_verify(external_body)]
    #[verus_spec(r => ensures r == (self@ == Set::<PathBuf>::empty()))]
    fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    #[verus_verify(external_body)]
    fn len(&self) -> usize {
        self.0.len()
    }
}

#[verus_verify]
impl Owed {
    /// Nothing: no change since the last check.
    #[verus_spec(r => ensures r.debt() == nothing())]
    pub(super) fn nothing() -> Self {
        Owed {
            others: Others::Stand,
            files: Files::none(),
            states: false,
        }
    }

    /// A change of `files`, which means `others` for the rest.
    #[verus_spec(
        ensures
            final(self).debt() == join(
                old(self).debt(),
                Debt { others, files: files@.to_set(), states: false },
            ),
    )]
    pub(super) fn change(&mut self, others: Others, files: Vec<PathBuf>) {
        self.others = match (self.others, others) {
            (Others::Stale, _) | (_, Others::Stale) => Others::Stale,
            (Others::MayWordAName, _) | (_, Others::MayWordAName) => Others::MayWordAName,
            (Others::Stand, Others::Stand) => Others::Stand,
        };
        self.files.add(files);
    }

    /// A deployment state shard changed.
    #[verus_spec(
        ensures
            final(self).debt() == join(
                old(self).debt(),
                Debt { others: Others::Stand, files: Set::empty(), states: true },
            ),
    )]
    pub(super) fn state_change(&mut self) {
        self.states = true;
        proof! {
            assert(self.files@ =~= old(self).files@.union(Set::empty()));
        }
    }

    /// Whether the files whose kept findings may word an object's name are owed too, to be given
    /// to [`Self::word`] before the check is planned.
    #[verus_spec(r => ensures r == (self.debt().others is MayWordAName))]
    pub(super) fn asks_for_words(&self) -> bool {
        matches!(self.others, Others::MayWordAName)
    }

    /// The files whose kept findings may word an object's name.
    #[verus_spec(
        ensures
            final(self).debt() == worded(old(self).debt(), files@.to_set()),
    )]
    pub(super) fn word(&mut self, files: Vec<PathBuf>) {
        self.files.add(files);
    }

    /// What the check runs: `kept` when there are findings kept. Past `most` files, one run over
    /// every object is the cheaper one.
    #[verus_spec(r =>
        ensures
            r is Every || r == kept_but(self.debt()),
            !kept || self.debt().others is Stale ==> r is Every,
    )]
    pub(super) fn plan(&self, kept: bool, most: usize) -> Plan {
        if !kept || matches!(self.others, Others::Stale) || self.files.len() > most {
            return Plan::Every;
        }
        Plan::Kept {
            files: !self.files.is_empty(),
            states: self.states,
        }
    }

    /// The files owed.
    #[verus_verify(external)]
    pub(super) fn files(&self) -> &BTreeSet<PathBuf> {
        &self.files.0
    }
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

impl View for Files {
    type V = Set<PathBuf>;

    uninterp spec fn view(&self) -> Set<PathBuf>;
}

/// What changes mean for the findings of before them.
#[cfg(verus_keep_ghost)]
pub(super) ghost struct Debt {
    /// For the files not in `files`.
    pub others: Others,
    /// The files touched.
    pub files: Set<PathBuf>,
    /// Whether a shard was.
    pub states: bool,
}

impl Owed {
    /// What is owed.
    pub(super) closed spec fn debt(&self) -> Debt {
        Debt { others: self.others, files: self.files@, states: self.states }
    }
}

/// No change.
pub(super) open spec fn nothing() -> Debt {
    Debt { others: Others::Stand, files: Set::empty(), states: false }
}

/// One change after another.
pub(super) open spec fn join(a: Debt, b: Debt) -> Debt {
    Debt {
        others: if a.others is Stale || b.others is Stale {
            Others::Stale
        } else if a.others is MayWordAName || b.others is MayWordAName {
            Others::MayWordAName
        } else {
            Others::Stand
        },
        files: a.files.union(b.files),
        states: a.states || b.states,
    }
}

/// With the files that word a name.
pub(super) open spec fn worded(debt: Debt, files: Set<PathBuf>) -> Debt {
    Debt { files: debt.files.union(files), ..debt }
}

/// The findings of each file, whatever a file's findings are.
#[cfg(verus_keep_ghost)]
type Found<F> = spec_fn(PathBuf) -> F;

/// What the proof is told of files and findings: which files are deployment state shards, and
/// which findings may word an object's name.
#[cfg(verus_keep_ghost)]
#[verifier::reject_recursive_types(F)]
pub(super) ghost struct Reads<F> {
    pub shard: spec_fn(PathBuf) -> bool,
    pub may_word: spec_fn(F) -> bool,
}

/// What a debt promises: a file's findings are `now` what they were `before`, unless the debt says
/// they may not be. A shard's change when a shard does. Any other file's change when it is touched,
/// when the rest is stale, or when names changed and its findings of `before` may word one.
pub(super) open spec fn stands<F>(
    reads: Reads<F>,
    debt: Debt,
    before: Found<F>,
    now: Found<F>,
) -> bool {
    debt.others is Stale || forall|p: PathBuf|
        #![trigger now(p)]
        #![trigger before(p)]
        (if (reads.shard)(p) {
            !debt.states
        } else {
            &&& !debt.files.contains(p)
            &&& debt.others is MayWordAName ==> !(reads.may_word)(before(p))
        }) ==> now(p) == before(p)
}

/// The findings after a check: a fresh run's (`now`) of what it ran again, the kept ones of the
/// rest.
pub(super) open spec fn checked<F>(
    reads: Reads<F>,
    plan: Plan,
    files: Set<PathBuf>,
    kept: Found<F>,
    now: Found<F>,
) -> Found<F> {
    |p: PathBuf|
        match plan {
            Plan::Every => now(p),
            Plan::Kept { files: some, states } => if (reads.shard)(p) {
                if states {
                    now(p)
                } else {
                    kept(p)
                }
            } else {
                if some && files.contains(p) {
                    now(p)
                } else {
                    kept(p)
                }
            },
        }
}

/// Promises add up: what a debt says of the findings kept, and a change of the ones after it.
proof fn lemma_join<F>(
    reads: Reads<F>,
    a: Debt,
    b: Debt,
    kept: Found<F>,
    between: Found<F>,
    now: Found<F>,
)
    requires
        stands(reads, a, kept, between),
        stands(reads, b, between, now),
    ensures
        stands(reads, join(a, b), kept, now),
{
    if !(join(a, b).others is Stale) {
        assert forall|p: PathBuf|
            #![trigger now(p)]
            #![trigger kept(p)]
            (if (reads.shard)(p) {
                !join(a, b).states
            } else {
                &&& !join(a, b).files.contains(p)
                &&& join(a, b).others is MayWordAName ==> !(reads.may_word)(kept(p))
            }) implies now(p) == kept(p) by {
            assert(between(p) == kept(p));
            assert(now(p) == between(p));
        }
    }
}

/// The plan that keeps all it can under `owed`.
pub(super) open spec fn kept_but(owed: Debt) -> Plan {
    Plan::Kept { files: owed.files != Set::<PathBuf>::empty(), states: owed.states }
}

/// One step of an editor's session: a change, or a check.
#[cfg(verus_keep_ghost)]
#[verifier::reject_recursive_types(F)]
pub(super) ghost enum Step<F> {
    /// The workspace took a change that means `debt`; a fresh run finds `now` after it.
    Change { debt: Debt, now: Found<F> },
    /// The findings are asked for: `words` are the files given to [`Owed::word`], if they were
    /// asked for, and `plan` is what [`Owed::plan`] said.
    Check { words: Set<PathBuf>, plan: Plan },
}

/// Where a session is.
#[cfg(verus_keep_ghost)]
#[verifier::reject_recursive_types(F)]
pub(super) ghost struct State<F> {
    /// The findings kept.
    pub kept: Found<F>,
    /// What a fresh run would find.
    pub now: Found<F>,
    /// What is owed.
    pub owed: Debt,
}

/// What is owed when the check is planned.
pub(super) open spec fn asked(owed: Debt, words: Set<PathBuf>) -> Debt {
    if owed.others is MayWordAName {
        worded(owed, words)
    } else {
        owed
    }
}

/// Whether a step is one that can happen in `state`: a change keeps its promise; the files given
/// are all the ones whose kept findings may word a name; a plan is one [`Owed::plan`] gives.
pub(super) open spec fn happens<F>(reads: Reads<F>, state: State<F>, step: Step<F>) -> bool {
    match step {
        Step::Change { debt, now } => stands(reads, debt, state.now, now),
        Step::Check { words, plan } => {
            let owed = asked(state.owed, words);
            &&& forall|p: PathBuf|
                #![trigger words.contains(p)]
                !(reads.shard)(p) && (reads.may_word)((state.kept)(p)) ==> words.contains(p)
            &&& plan is Every || plan == kept_but(owed)
            &&& owed.others is Stale ==> plan is Every
        },
    }
}

/// The state after a step.
pub(super) open spec fn after<F>(reads: Reads<F>, state: State<F>, step: Step<F>) -> State<F> {
    match step {
        Step::Change { debt, now } => State { now, owed: join(state.owed, debt), ..state },
        Step::Check { words, plan } => State {
            kept: checked(reads, plan, asked(state.owed, words).files, state.kept, state.now),
            owed: nothing(),
            ..state
        },
    }
}

/// The state after the first `n` steps.
pub(super) open spec fn played<F>(
    reads: Reads<F>,
    first: State<F>,
    steps: Seq<Step<F>>,
    n: nat,
) -> State<F>
    decreases n,
{
    if n == 0 {
        first
    } else {
        after(reads, played(reads, first, steps, (n - 1) as nat), steps[n - 1])
    }
}

/// A check gives the findings a fresh run would.
proof fn lemma_check<F>(reads: Reads<F>, state: State<F>, words: Set<PathBuf>, plan: Plan)
    requires
        stands(reads, state.owed, state.kept, state.now),
        happens(reads, state, Step::Check { words, plan }),
    ensures
        forall|p: PathBuf| #[trigger]
            (after(reads, state, Step::Check { words, plan }).kept)(p) == (state.now)(p),
{
    let next = after(reads, state, Step::Check { words, plan });
    assert forall|p: PathBuf| #[trigger] (next.kept)(p) == (state.now)(p) by {
        let owed = asked(state.owed, words);
        assert(words.contains(p) || !words.contains(p));
        assert(owed.files.contains(p) ==> owed.files != Set::<PathBuf>::empty());
    }
}

/// After any series of changes and checks that happens from a first run over every object, each
/// check gives the findings a fresh run would find then, on every file.
pub(super) proof fn theorem_kept_equals_fresh<F>(
    reads: Reads<F>,
    first: State<F>,
    steps: Seq<Step<F>>,
    n: nat,
)
    requires
        n <= steps.len(),
        first.owed == nothing(),
        forall|p: PathBuf| #[trigger] (first.kept)(p) == (first.now)(p),
        forall|i: int|
            0 <= i < n ==> happens(
                reads,
                played(reads, first, steps, i as nat),
                #[trigger] steps[i],
            ),
    ensures
        ({
            let state = played(reads, first, steps, n);
            &&& stands(reads, state.owed, state.kept, state.now)
            &&& n > 0 && steps[n - 1] is Check ==> forall|p: PathBuf| #[trigger]
                (state.kept)(p) == (state.now)(p)
        }),
    decreases n,
{
    if n > 0 {
        let m = (n - 1) as nat;
        theorem_kept_equals_fresh(reads, first, steps, m);
        let state = played(reads, first, steps, m);
        assert(happens(reads, state, steps[m as int]));
        match steps[m as int] {
            Step::Change { debt, now } => {
                lemma_join(reads, state.owed, debt, state.kept, state.now, now);
            },
            Step::Check { words, plan } => {
                lemma_check(reads, state, words, plan);
            },
        }
    }
}

} // verus!

#[cfg(test)]
mod tests {
    use super::{Others, Owed, Plan};
    use std::path::PathBuf;

    #[test]
    fn more_files_than_most_is_a_run_over_every_object() {
        let mut owed = Owed::nothing();
        owed.change(
            Others::Stand,
            vec![PathBuf::from("a.yaml"), PathBuf::from("b.yaml")],
        );
        let kept = Plan::Kept {
            files: true,
            states: false,
        };
        assert_eq!(owed.plan(true, 3), kept);
        assert_eq!(owed.plan(true, 2), kept);
        assert_eq!(owed.plan(true, 1), Plan::Every);
    }
}
