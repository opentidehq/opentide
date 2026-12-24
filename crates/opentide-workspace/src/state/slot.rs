//! What the fold and the staging cleanup decide of one rule on one tenant
//! (#4597): the ids production's shard and the inflight record know there (a
//! [`Slot`]), and the step each run takes on them, proved to forget none.
//!
//! [`super::fold`] and [`super::retire`] read the JSON into a [`Slot`], ask
//! what a decision needs to know ([`Folding::Ask`], [`Cleaning::Ask`], so that
//! nothing is asked in vain), and write what it says. Each contract is about
//! the ids alone, and is stated on `after_fold` and `forgets`; the theorem
//! over any history of runs, merges and closes (`any_history`) rests on them.

use serde_json::Value;
use vstd::prelude::*;

use super::inflight::DeploymentRecord;
use super::retire::{Action, Held, Left, Outcome};
use super::shard::Shard;
use super::sysdig;

/// One entry of a record's `displaced` or `duplicates`.
#[verus_verify]
#[derive(Clone, Copy, Debug)]
pub struct Entry<'a> {
    /// The rule's id.
    pub id: &'a str,
    /// The rule it replaces, when a Sysdig entry names one.
    pub replaces: Option<&'a str>,
}

/// Every id the shard and one record know of a rule on one tenant. The
/// record's `joined`, notes on the policies of rules named here, is left out.
#[verus_verify]
#[derive(Clone, Debug)]
pub struct Slot<'a> {
    /// The id the shard binds: production's rule.
    pub shard: Option<&'a str>,
    /// The rule the shard's Sysdig binding still has to retire.
    pub shard_replaces: Option<&'a str>,
    /// The id the record binds.
    pub bound: Option<&'a str>,
    /// The rule the record's Sysdig binding replaces.
    pub bound_replaces: Option<&'a str>,
    /// The record's `displaced`.
    pub displaced: Vec<Entry<'a>>,
    /// The record's `duplicates`.
    pub duplicates: Vec<Entry<'a>>,
}

/// An answer to a question a decision asks.
#[verus_verify]
#[derive(Clone, Copy, Debug)]
pub enum Said {
    /// Yes.
    Yes,
    /// No.
    No,
    /// It cannot be read.
    Unread,
}

/// What the fold knows of a binding a merged change holds on a `RELEASE`
/// tenant, beside its ids.
#[verus_verify]
#[derive(Clone, Copy, Debug)]
#[expect(
    clippy::struct_excessive_bools,
    reason = "one flag per fact the decision reads"
)]
pub struct Merge {
    /// Whether the platform is Sysdig, whose rename makes another rule.
    pub sysdig: bool,
    /// Whether the platform gave the id: `false` for a derived address.
    pub stored: bool,
    /// Whether the forge itself reports a change of the list merged.
    pub confirmed: bool,
    /// Whether a change that did not merge holds the binding too.
    pub open: bool,
}

/// What the fold makes of the record's binding.
#[verus_verify]
#[derive(Clone, Copy, Debug)]
pub enum Fate {
    /// It stays as it is.
    Kept,
    /// It stays, held by the changes that did not merge alone.
    LeftToTheOpen,
    /// It stays, its changes not marked merged: a later push decides.
    Undecided,
    /// The shard binds it; the rule the shard bound, if any, is the one it
    /// replaces.
    Moved,
    /// The shard bound it already.
    Confirmed,
    /// The shard binds it, and the rule the shard bound goes to `displaced`.
    Displaced,
    /// The shard keeps its own, and it goes to `duplicates`.
    Duplicate,
    /// Production deploys the same address there: the copy is its own.
    Dropped,
}

/// The step the fold takes on a slot.
#[verus_verify]
#[derive(Clone, Copy, Debug)]
pub struct FoldStep {
    /// What becomes of the binding.
    pub fate: Fate,
    /// Whether the rule the record's binding replaces goes to `duplicates`.
    pub list_replaced: bool,
    /// Whether the rule the shard's former binding was replacing goes to
    /// `duplicates`.
    pub list_unfinished: bool,
    /// Whether the shard's own id leaves `displaced` and `duplicates`.
    pub release_shards: bool,
}

/// What [`fold_slot`] answers.
#[verus_verify]
#[derive(Clone, Copy, Debug)]
pub enum Folding {
    /// It has to know whether production deploys the record's copy there.
    Ask,
    /// The step to take.
    Step(FoldStep),
}

/// Whether *list* has an entry of *id*.
#[verus_spec(r => ensures r == lists_g(entries(list@), id@))]
fn listed(list: &[Entry<'_>], id: &str) -> bool {
    let mut at = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= at <= list@.len(),
            forall|i: int| 0 <= i < at ==> (#[trigger] list@[i]).id@ != id@,
        decreases list@.len() - at,
    ))]
    while at < list.len() {
        if list[at].id == id {
            proof! { assert(entries(list@).contains(list@[at as int]@)); }
            return true;
        }
        at += 1;
    }
    false
}

/// Whether an entry of *list* says that the rule *id* replaces *old*, once it
/// is added there: an entry of *id* that names none takes it (#4753).
#[verus_spec(r => ensures r == says(entries(list@), id@, old@))]
fn says_replaces(list: &[Entry<'_>], id: &str, old: &str) -> bool {
    let mut at = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= at <= list@.len(),
            forall|i: int| 0 <= i < at ==> (#[trigger] list@[i])@
                != (GEntry { id: id@, replaces: Some(old@) }) && list@[i]@ != bare(id@),
        decreases list@.len() - at,
    ))]
    while at < list.len() {
        if list[at].id == id && (list[at].replaces.is_none() || is(list[at].replaces, old)) {
            proof! {
                assert(entries(list@).contains(list@[at as int]@));
                assert(list@[at as int]@ == bare(id@) || list@[at as int]@ == GEntry {
                    id: id@,
                    replaces: Some(old@),
                });
            }
            return true;
        }
        at += 1;
    }
    false
}

/// Whether an entry of *list* names *id*: as its own, or as the rule it
/// replaces.
#[verus_spec(r => ensures r == section_names(entries(list@), id@))]
fn entry_names(list: &[Entry<'_>], id: &str) -> bool {
    let mut at = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= at <= list@.len(),
            forall|i: int| 0 <= i < at ==> (#[trigger] list@[i])@.id != id@
                && list@[i]@.replaces != Some(id@),
        decreases list@.len() - at,
    ))]
    while at < list.len() {
        if list[at].id == id || is(list[at].replaces, id) {
            proof! { assert(entries(list@).contains(list@[at as int]@)); }
            return true;
        }
        at += 1;
    }
    false
}

/// Whether *held* is *id*.
#[verus_spec(r => ensures r == (text(held) == Some(id@)))]
fn is(held: Option<&str>, id: &str) -> bool {
    match held {
        Some(held) => held == id,
        None => false,
    }
}

/// What [`Slot::taken_back`] answers.
#[verus_verify]
#[derive(Clone, Copy, Debug)]
pub struct TakenBack {
    /// Whether the record's binding goes: it is of the rule the shard bound
    /// before, whose merge would bring it back.
    pub unbinds: bool,
    /// Whether the rule's own entry leaves `duplicates`. While the record
    /// binds another rule it stays: it tells the fold that binding is older
    /// than the shard's.
    pub unlists: bool,
}

#[verus_verify]
impl Slot<'_> {
    /// Whether the shard names *id*: its binding, or the rule that replaces.
    #[verus_spec(r => ensures r == shard_names(self@, id@))]
    pub(super) fn shard_names(&self, id: &str) -> bool {
        is(self.shard, id) || is(self.shard_replaces, id)
    }

    /// Whether a binding names *id*, the shard's or the record's: a rule in
    /// use, which is not listed for the cleanup.
    #[verus_spec(r => ensures r == in_use(self@, id@))]
    pub(super) fn in_use(&self, id: &str) -> bool {
        self.shard_names(id) || is(self.bound, id) || is(self.bound_replaces, id)
    }

    /// Whether *id*, which the record's former binding named or the run was
    /// still to retire, goes to `duplicates` once the record binds what this
    /// slot says. *ended* is whether the run took it off the tenant, or found
    /// it gone. A displaced id stays under `displaced`.
    #[verus_spec(r => ensures r == left_over(self@, id@, ended))]
    pub(super) fn lists_left(&self, id: &str, ended: bool) -> bool {
        !self.in_use(id) && !ended && !listed(&self.displaced, id)
    }

    /// What production's binding of *id* takes out of the record, this slot
    /// being the files before it.
    #[verus_spec(r => ensures r == taken_back(self@, id@))]
    pub(super) fn taken_back(&self, id: &str) -> TakenBack {
        let unbinds = match self.shard {
            Some(former) => is(self.bound, former),
            None => false,
        };
        TakenBack {
            unbinds,
            unlists: unbinds || self.bound.is_none() || is(self.bound, id),
        }
    }

    /// Whether *old*, the rule the `displaced` entry of *id* was replacing,
    /// takes that entry's place there, once production binds *id* again and
    /// that binding *replaces* this: nothing else would name it.
    #[verus_spec(r => ensures r == relists(self@, id@, text(replaces), old@))]
    pub(super) fn relists(&self, id: &str, replaces: Option<&str>, old: &str) -> bool {
        id != old
            && !is(replaces, old)
            && !listed(&self.displaced, old)
            && !listed(&self.duplicates, old)
    }

    /// Whether anything names *id*, so that a later run can find the rule.
    #[verus_spec(r => ensures r == known(self@, id@))]
    pub(super) fn names(&self, id: &str) -> bool {
        self.in_use(id) || entry_names(&self.displaced, id) || entry_names(&self.duplicates, id)
    }

    /// Whether the rule the shard's binding replaces is to be listed once the
    /// shard's rule goes to `displaced`: an older entry of that rule, which
    /// keeps what it says, names another.
    #[verus_spec(r =>
        ensures
            r == (self@.shard matches Some(former) && self@.shard_replaces matches Some(old)
                && lists_g(self@.displaced, former) && !says(self@.displaced, former, old)
                && unnamed(self@, old)),
    )]
    fn entry_is_older(&self) -> bool {
        match (self.shard, self.shard_replaces) {
            (Some(former), Some(old)) => {
                listed(&self.displaced, former)
                    && !says_replaces(&self.displaced, former, old)
                    && self.unfinished_unnamed()
            }
            _ => false,
        }
    }

    /// Whether the rule the record's binding replaces is to be listed once
    /// that binding leaves the record without the shard taking it.
    #[verus_spec(r =>
        ensures
            r == (self@.bound_replaces matches Some(old) && !shard_names(self@, old)
                && !lists_g(self@.displaced, old)),
    )]
    fn replaced_unnamed(&self) -> bool {
        match self.bound_replaces {
            Some(old) => !self.shard_names(old) && !listed(&self.displaced, old),
            None => false,
        }
    }

    /// Whether the rule the shard's binding replaces is to be listed once the
    /// record's takes its place.
    #[verus_spec(r =>
        ensures
            r == (self@.shard_replaces matches Some(old) && unnamed(self@, old)),
    )]
    fn unfinished_unnamed(&self) -> bool {
        match self.shard_replaces {
            Some(old) => {
                !is(self.bound, old)
                    && !is(self.bound_replaces, old)
                    && !entry_names(&self.displaced, old)
                    && !entry_names(&self.duplicates, old)
            }
            None => false,
        }
    }
}

/// The step the fold takes on *slot*, whose binding a merged change holds on a
/// `RELEASE` tenant, as *merge* says. *deploys* is the answer to
/// [`Folding::Ask`], `None` until it was asked: whether production has the
/// rule for the tenant (the shard binds none), deploys it under the binding's
/// name and kind (the shard binds another; always, for a platform other than
/// Sysdig, which has no such question), or deploys the derived address.
#[verus_spec(r =>
    ensures
        // It asks once.
        deploys is Some ==> r is Step,
        r matches Folding::Step(step) ==> fold_is(slot@, merge, deploys, step),
)]
pub(super) fn fold_slot(slot: &Slot<'_>, merge: Merge, deploys: Option<Said>) -> Folding {
    proof! { lemma_fold(slot@); }
    let Some(id) = slot.bound else {
        return Folding::Step(plain(Fate::Kept));
    };
    if !merge.stored {
        return match deploys {
            None => Folding::Ask,
            Some(Said::No) => Folding::Step(plain(Fate::Duplicate)),
            Some(Said::Yes | Said::Unread) => Folding::Step(plain(Fate::Dropped)),
        };
    }
    let Some(former) = slot.shard else {
        return match deploys {
            None => Folding::Ask,
            Some(Said::Yes) => Folding::Step(FoldStep {
                list_unfinished: slot.unfinished_unnamed(),
                ..plain(Fate::Moved)
            }),
            Some(Said::No | Said::Unread) => Folding::Step(plain(Fate::Kept)),
        };
    };
    if former == id {
        return Folding::Step(FoldStep {
            list_replaced: slot.replaced_unnamed(),
            ..plain(Fate::Confirmed)
        });
    }
    let productions = if merge.sysdig {
        match deploys {
            None => return Folding::Ask,
            Some(Said::Unread) => return Folding::Step(plain(Fate::Undecided)),
            Some(Said::Yes) => true,
            Some(Said::No) => false,
        }
    } else {
        true
    };
    if !productions && merge.open {
        return Folding::Step(plain(Fate::LeftToTheOpen));
    }
    let taken_back = merge.sysdig && listed(&slot.duplicates, former);
    if merge.confirmed && productions {
        if is(slot.bound_replaces, former) {
            return Folding::Step(FoldStep {
                list_unfinished: slot.unfinished_unnamed(),
                ..plain(Fate::Moved)
            });
        }
        if !taken_back {
            return Folding::Step(FoldStep {
                list_unfinished: slot.entry_is_older(),
                ..plain(Fate::Displaced)
            });
        }
    }
    Folding::Step(FoldStep {
        list_replaced: slot.replaced_unnamed(),
        release_shards: true,
        ..plain(Fate::Duplicate)
    })
}

/// What the fold makes of the name-keyed entry *id* a merged change holds on a
/// `RELEASE` tenant, *held* being the id the state file has for its key. It
/// names no rule it replaces, and an id the forge does not vouch for stays in
/// the record rather than under `duplicates`.
#[verus_spec(r =>
    ensures
        forall|s: GSlot| #[trigger]
            named_slot(s, text(held), id@) ==> named_is(s, merged_now, r),
)]
pub(super) fn fold_named(held: Option<&str>, id: &str, merged_now: bool) -> Fate {
    proof! {
        assert forall|s: GSlot| #[trigger] named_slot(s, text(held), id@) implies keeps_all(s) by {
            lemma_fold(s);
        }
    }
    match held {
        None => Fate::Moved,
        Some(held) if held == id => Fate::Confirmed,
        Some(_) if merged_now => Fate::Displaced,
        Some(_) => Fate::Kept,
    }
}

/// *fate* with nothing else to do.
#[verus_spec(r =>
    ensures r == (FoldStep { fate, list_replaced: false, list_unfinished: false, release_shards: false }),
)]
fn plain(fate: Fate) -> FoldStep {
    FoldStep {
        fate,
        list_replaced: false,
        list_unfinished: false,
        release_shards: false,
    }
}

/// What the staging cleanup knows of one id the record retires, beside the
/// ids: facts of the record alone, which nothing has to be asked for.
#[verus_verify]
#[derive(Clone, Copy, Debug)]
#[expect(
    clippy::struct_excessive_bools,
    reason = "one flag per fact the decision reads"
)]
pub struct Retired {
    /// Where the record holds it.
    pub held: Held,
    /// Whether the platform is Sysdig, whose rename makes another rule.
    pub sysdig: bool,
    /// Whether the platform is HarfangLab, which adopts a YARA file by its
    /// marker.
    pub harfanglab: bool,
    /// Whether the id is a derived address.
    pub derived: bool,
    /// Whether the record's Sysdig binding has the name and the kind of the
    /// rule it replaces: the shard's rule created again.
    pub same_rule: bool,
    /// Whether the record's Sysdig binding names the rule.
    pub named: bool,
}

/// A question [`clean`] asks of the default branch's tip.
#[verus_verify]
#[derive(Clone, Copy, Debug)]
pub enum Question {
    /// Whether a shard or another record binds the id.
    Owned,
    /// Whether the tenant, or one of its backend, accepts `RELEASE`.
    Release,
    /// Whether the tip deploys the address, whichever rule derives it.
    TipAddress,
    /// Whether the tip deploys the rule as a YARA file.
    TipYara,
    /// Whether the tip deploys the Sysdig rule under its own name and kind.
    TipNamed,
    /// Whether the tip deploys the rule, whatever its block holds.
    TipAny,
}

/// The answers so far; `None` was not asked.
#[verus_verify]
#[derive(Clone, Copy, Debug)]
pub struct Answers {
    /// To [`Question::Owned`].
    pub owned: Option<bool>,
    /// To [`Question::Release`].
    pub release: Option<bool>,
    /// To the question of the tip.
    pub tip: Option<bool>,
}

/// What [`clean`] answers.
#[verus_verify]
#[derive(Clone, Copy, Debug)]
pub enum Cleaning {
    /// It has to know this.
    Ask(Question),
    /// What to do with the id.
    Act(Action),
}

/// What the tip has to be asked before *id* is deleted from a tenant that
/// accepts `RELEASE`, `None` when no copy of it can be production's.
#[verus_spec(r =>
    ensures
        r is Some == guarded(slot@, id@, retired),
        r == Some(Question::TipAddress) <==> retired.derived,
        // Beside a shard that binds another rule, the rule's own name decides.
        r == Some(Question::TipNamed) <==> guarded(slot@, id@, retired) && !retired.derived
            && retired.sysdig && !(retired.held is Duplicate && retired.harfanglab
            && slot@.shard is None) && retired.named && slot@.shard is Some && slot@.shard
            != Some(id@),
        // A HarfangLab id that is not derived is a YARA file's.
        r == Some(Question::TipYara) <==> guarded(slot@, id@, retired) && !retired.derived
            && retired.harfanglab && r != Some(Question::TipNamed),
        r != Some(Question::Owned) && r != Some(Question::Release),
)]
fn tip_question(slot: &Slot<'_>, id: &str, retired: Retired) -> Option<Question> {
    if retired.derived {
        return Some(Question::TipAddress);
    }
    // Production adopts a YARA file by its marker, so with no shard binding
    // the duplicate can be the file it binds (harfanglab-1.0 1.25).
    if matches!(retired.held, Held::Duplicate) && retired.harfanglab && slot.shard.is_none() {
        return Some(Question::TipYara);
    }
    if !matches!(retired.held, Held::Binding | Held::Replaced) {
        return None;
    }
    if let Some(bound) = slot.shard {
        // The shard's rule created again under its own name and kind: the
        // tip's name says nothing of the copy.
        if matches!(retired.held, Held::Binding)
            && retired.sysdig
            && retired.same_rule
            && is(slot.bound_replaces, bound)
        {
            return None;
        }
        // Production deploys the rule the shard binds, so this one is its own
        // only when the tip has its name (deployment-state 1.39).
        if retired.sysdig && bound != id && retired.named {
            return Some(Question::TipNamed);
        }
    }
    if retired.harfanglab {
        Some(Question::TipYara)
    } else {
        Some(Question::TipAny)
    }
}

/// What the staging cleanup does with *id*, which the record of *slot*
/// retires: the ownership check, then the `RELEASE`-tenant guard, then
/// production's own replacement, which must finish first.
#[verus_spec(r =>
    ensures
        r matches Cleaning::Act(action) ==> cleans(slot@, id@, retired, answers, action),
        // It asks nothing twice.
        r == Cleaning::Ask(Question::Owned) ==> answers.owned is None,
        r == Cleaning::Ask(Question::Release) ==> answers.release is None,
        r matches Cleaning::Ask(question) ==> question is Owned || question is Release
            || answers.tip is None,
)]
pub(super) fn clean(slot: &Slot<'_>, id: &str, retired: Retired, answers: Answers) -> Cleaning {
    if (!matches!(retired.held, Held::Binding) && is(slot.bound, id)) || slot.shard_names(id) {
        return Cleaning::Act(Action::Leave(Left::OwnedElsewhere));
    }
    match answers.owned {
        None => return Cleaning::Ask(Question::Owned),
        Some(true) => return Cleaning::Act(Action::Leave(Left::OwnedElsewhere)),
        Some(false) => {}
    }
    match answers.release {
        None => return Cleaning::Ask(Question::Release),
        Some(false) => return Cleaning::Act(Action::Delete),
        Some(true) => {}
    }
    if let Some(question) = tip_question(slot, id, retired) {
        match answers.tip {
            None => return Cleaning::Ask(question),
            Some(true) => return Cleaning::Act(Action::Leave(Left::Production)),
            Some(false) => {}
        }
    }
    if slot.shard_replaces.is_some() {
        return Cleaning::Act(Action::Leave(Left::Unfinished));
    }
    Cleaning::Act(Action::Delete)
}

/// Whether the record hands *id*, which [`clean`] left to production, over to
/// its `duplicates`: a Sysdig rule the shard does not bind, which production
/// would otherwise find named nowhere (deployment-state 1.39).
#[verus_spec(r =>
    ensures
        r == handed(text(shard), id@, held, sysdig, action),
)]
pub(super) fn hands_over(
    shard: Option<&str>,
    id: &str,
    held: Held,
    sysdig: bool,
    action: Action,
) -> bool {
    sysdig
        && matches!(held, Held::Binding | Held::Replaced)
        && matches!(action, Action::Leave(Left::Production))
        && !is(shard, id)
}

/// Whether the record forgets an id once its retirement came to *outcome*
/// (`None`: the run did not reach it), *`replaced_kept`* being whether the
/// rule it replaces is kept for the next run.
#[verus_spec(r => ensures r == forgets(action, outcome, replaced_kept))]
pub(super) fn settles(action: Action, outcome: Option<Outcome>, replaced_kept: bool) -> bool {
    let done = match action {
        Action::Leave(Left::Unfinished) => false,
        Action::Leave(_) => true,
        Action::Delete => matches!(outcome, Some(Outcome::Deleted | Outcome::Left)),
    };
    done && !replaced_kept
}

/// The order the retirements are acted on: their own, but each after those of
/// the rules it replaces (*replaces*, by index), deepest first in a chain; a
/// cycle, which the record cannot prove, keeps the order it met. A rule that
/// replaces none comes before every rule that replaces it, cycle or not: it
/// may be named by them alone.
#[verus_spec(r =>
    requires
        in_range(replaces@),
    ensures
        r@.len() == replaces@.len(),
        r@.no_duplicates(),
        forall|p: int| 0 <= p < r@.len() ==> (#[trigger] r@[p]) < replaces@.len(),
        forall|i: usize| i < replaces@.len() ==> #[trigger] r@.contains(i),
        leaves_first(replaces@, r@),
)]
pub(super) fn replaced_first(replaces: &[Vec<usize>]) -> Vec<usize> {
    let mut state = Visits(Vec::new());
    let mut order = Vec::new();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            state.0@.len() <= replaces@.len(),
            forall|i: int| 0 <= i < state.0@.len() ==> #[trigger] state.0@[i] is Not,
        decreases replaces@.len() - state.0@.len(),
    ))]
    while state.0.len() < replaces.len() {
        state.0.push(Visit::Not);
    }
    let mut at = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= at <= replaces@.len(),
            in_range(replaces@),
            visited(replaces@, state.0@, order@),
            forall|i: int| 0 <= i < at ==> #[trigger] state.0@[i] is Done,
            forall|i: int| 0 <= i < state.0@.len() ==> !(#[trigger] state.0@[i] is Open),
        decreases replaces@.len() - at,
    ))]
    while at < replaces.len() {
        visit(at, replaces, &mut state, &mut order);
        at += 1;
    }
    proof! { lemma_whole(replaces@, state.0@, order@); }
    order
}

/// Where [`replaced_first`] is with one retirement.
#[verus_verify]
#[derive(Clone, Copy, Debug)]
enum Visit {
    /// Not met yet.
    Not,
    /// The rules it replaces are being visited.
    Open,
    /// In the order.
    Done,
}

/// [`Visit`] of each retirement.
#[verus_verify]
struct Visits(Vec<Visit>);

/// Puts the retirement *at* in *order*, after those of the rules it replaces.
#[verus_spec(
    requires
        in_range(replaces@),
        at < replaces@.len(),
        visited(replaces@, old(state).0@, old(order)@),
    ensures
        visited(replaces@, final(state).0@, final(order)@),
        goes_on(old(state).0@, final(state).0@),
        !(final(state).0@[at as int] is Not),
        old(state).0@[at as int] is Not ==> final(state).0@[at as int] is Done,
    decreases waiting(old(state).0@).len(),
)]
fn visit(at: usize, replaces: &[Vec<usize>], state: &mut Visits, order: &mut Vec<usize>) {
    if !matches!(state.0[at], Visit::Not) {
        return;
    }
    proof_decl! { let ghost was = state.0@; }
    let first = &replaces[at];
    if !first.is_empty() {
        state.0.set(at, Visit::Open);
        proof! { lemma_fewer(was, state.0@, at as int); }
        let mut next = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                0 <= next <= first@.len(),
                at < replaces@.len(),
                first@ == replaces@[at as int]@,
                in_range(replaces@),
                visited(replaces@, state.0@, order@),
                was.len() == replaces@.len(),
                was[at as int] is Not,
                goes_on(was.update(at as int, Visit::Open), state.0@),
                waiting(was.update(at as int, Visit::Open)).len() < waiting(was).len(),
                was == old(state).0@,
                forall|k: int| 0 <= k < next && replaces@[(#[trigger] first@[k]) as int]@.len() == 0
                    ==> state.0@[first@[k] as int] is Done,
            decreases first@.len() - next,
        ))]
        while next < first.len() {
            proof! { lemma_no_more(was.update(at as int, Visit::Open), state.0@); }
            visit(first[next], replaces, state, order);
            next += 1;
        }
    }
    proof! { lemma_push(replaces@, state.0@, order@, at); }
    state.0.set(at, Visit::Done);
    order.push(at);
}

/// What became of one retirement, in the plan's order.
#[verus_verify]
#[derive(Clone, Debug)]
pub struct Ended {
    /// What the plan asked for.
    pub action: Action,
    /// Its outcome, `None` when the run did not reach it.
    pub outcome: Option<Outcome>,
    /// The retirements of the rules it replaces, by index.
    pub replaces: Vec<usize>,
}

/// Which of the retirements the record forgets: one that [`settles`], unless
/// one before it of a rule it replaces is kept, down a whole chain.
#[verus_spec(r =>
    ensures
        r@.len() == ended@.len(),
        forall|i: int| 0 <= i < r@.len() ==> #[trigger] r@[i] == forgets(
            ended@[i].action, ended@[i].outcome, waits(ended@[i].replaces@, r@, i)),
)]
pub(super) fn settled(ended: &[Ended]) -> Vec<bool> {
    let mut out: Vec<bool> = Vec::new();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            out@.len() <= ended@.len(),
            forall|i: int| 0 <= i < out@.len() ==> #[trigger] out@[i] == forgets(
                ended@[i].action, ended@[i].outcome, waits(ended@[i].replaces@, out@, i)),
        decreases ended@.len() - out@.len(),
    ))]
    while out.len() < ended.len() {
        let one = &ended[out.len()];
        let (mut kept, mut next) = (false, 0);
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                0 <= next <= one.replaces@.len(),
                kept == exists|k: int| 0 <= k < next && (#[trigger] one.replaces@[k]) < out@.len()
                    && !out@[one.replaces@[k] as int],
            decreases one.replaces@.len() - next,
        ))]
        while next < one.replaces.len() {
            let old = one.replaces[next];
            if old < out.len() && !out[old] {
                kept = true;
            }
            next += 1;
        }
        proof_decl! { let ghost was = out@; }
        let forgotten = settles(one.action, one.outcome, kept);
        out.push(forgotten);
        proof! {
            assert forall|i: int| 0 <= i < out@.len() implies #[trigger] out@[i] == forgets(
                ended@[i].action, ended@[i].outcome, waits(ended@[i].replaces@, out@, i)) by {
                assert(waits(ended@[i].replaces@, out@, i) == waits(ended@[i].replaces@, was, i)) by {
                    assert forall|j: int| 0 <= j < i implies #[trigger] out@[j] == was[j] by {}
                }
            }
        }
    }
    out
}

/// How the sides of one slot compare in a replay: which hold a value, and
/// which of them name the same remote object.
#[verus_verify]
#[derive(Clone, Copy, Debug)]
#[expect(
    clippy::struct_excessive_bools,
    reason = "one flag per fact the decision reads"
)]
pub struct Sides {
    /// The run's base holds a value.
    pub base: bool,
    /// The run holds one after it.
    pub ours: bool,
    /// The default branch's tip holds one.
    pub tip: bool,
    /// The base's and the run's are the same object.
    pub base_ours: bool,
    /// The tip's and the run's are.
    pub tip_ours: bool,
    /// The tip's and the base's are.
    pub tip_base: bool,
    /// The run changed the value, or what goes beside it.
    pub changed: bool,
}

/// What [`pick`] answers.
#[verus_verify]
#[derive(Clone, Copy, Debug)]
pub struct Picked {
    /// The run bound another object than its base's.
    pub rebound: bool,
    /// The slot takes the run's value; else it keeps the tip's, if any.
    pub ours: bool,
    /// The tip's, a third object, is set aside for the run's: the conflict.
    pub aside: bool,
}

/// Which side's value a replayed slot takes, and whether the tip's is set
/// aside.
#[verus_spec(r => ensures r == picked(sides))]
pub(super) fn pick(sides: Sides) -> Picked {
    let rebound = sides.ours && !(sides.base && sides.base_ours);
    if !sides.ours {
        return Picked {
            rebound,
            ours: false,
            aside: false,
        };
    }
    if !sides.tip {
        return Picked {
            rebound,
            ours: true,
            aside: false,
        };
    }
    if rebound {
        let third = !(sides.tip_ours || (sides.base && sides.tip_base));
        return Picked {
            rebound,
            ours: true,
            aside: third,
        };
    }
    Picked {
        rebound,
        ours: sides.changed && sides.tip_ours,
        aside: false,
    }
}

/// Whether an object a replay set aside, or the rule its binding replaced,
/// goes to `duplicates`: unless the run itself took it off its record, the
/// kept binding holds it, or a list does.
#[verus_spec(r => ensures r == (!retired && !held && !listed))]
pub(super) fn lists_aside(retired: bool, held: bool, listed: bool) -> bool {
    !retired && !held && !listed
}

/// *list*'s entries, as the decisions see them.
pub(super) fn entries_of(list: &[Value]) -> Vec<Entry<'_>> {
    list.iter()
        .map(|entry| Entry {
            id: super::fold::id_of(entry),
            replaces: entry.get("replaces").and_then(Value::as_str),
        })
        .collect()
}

/// The ids *shard* and *record* know on *platform*'s *tenant*: the JSON read
/// as the decisions see it. Not proved: each field is one lookup.
pub(super) fn slot_of<'a>(
    record: &'a DeploymentRecord,
    shard: &'a Shard,
    platform: &str,
    tenant: &str,
) -> Slot<'a> {
    let replaces = |objects: &'a serde_json::Map<String, Value>| {
        (platform == sysdig::PLATFORM)
            .then(|| objects.get(tenant)?.get("replaces")?.as_str())
            .flatten()
    };
    let section = |held: &'a super::retire::Section| {
        let list = held.get(platform).and_then(|tenants| tenants.get(tenant));
        entries_of(list.map_or(&[], Vec::as_slice))
    };
    Slot {
        shard: shard.get(platform, tenant),
        shard_replaces: replaces(&shard.sysdig),
        bound: record.get(platform, tenant),
        bound_replaces: replaces(&record.sysdig),
        displaced: section(&record.displaced),
        duplicates: section(&record.duplicates),
    }
}

verus! {

/// An entry's ids.
#[expect(dead_code, reason = "a ghost type of the proof: a normal build erases its uses")]
pub ghost struct GEntry {
    pub id: Seq<char>,
    pub replaces: Option<Seq<char>>,
}

/// A slot's ids.
#[expect(dead_code, reason = "a ghost type of the proof: a normal build erases its uses")]
pub ghost struct GSlot {
    pub shard: Option<Seq<char>>,
    pub shard_replaces: Option<Seq<char>>,
    pub bound: Option<Seq<char>>,
    pub bound_replaces: Option<Seq<char>>,
    pub displaced: ISet<GEntry>,
    pub duplicates: ISet<GEntry>,
}

pub open spec fn text(held: Option<&str>) -> Option<Seq<char>> {
    match held {
        Some(held) => Some(held@),
        None => None,
    }
}

impl View for Entry<'_> {
    type V = GEntry;

    open spec fn view(&self) -> GEntry {
        GEntry { id: self.id@, replaces: text(self.replaces) }
    }
}

pub open spec fn entries(list: Seq<Entry<'_>>) -> ISet<GEntry> {
    ISet::new(|e: GEntry| exists|i: int| 0 <= i < list.len() && (#[trigger] list[i])@ == e)
}

impl View for Slot<'_> {
    type V = GSlot;

    open spec fn view(&self) -> GSlot {
        GSlot {
            shard: text(self.shard),
            shard_replaces: text(self.shard_replaces),
            bound: text(self.bound),
            bound_replaces: text(self.bound_replaces),
            displaced: entries(self.displaced@),
            duplicates: entries(self.duplicates@),
        }
    }
}

/// An entry of the section has the id.
pub open spec fn lists_g(section: ISet<GEntry>, id: Seq<char>) -> bool {
    exists|e: GEntry| #[trigger] section.contains(e) && e.id == id
}

/// An entry of the section names the id, as its own or as the rule it replaces.
pub open spec fn section_names(section: ISet<GEntry>, id: Seq<char>) -> bool {
    exists|e: GEntry| #[trigger] section.contains(e) && (e.id == id || e.replaces == Some(id))
}

pub open spec fn shard_names(s: GSlot, id: Seq<char>) -> bool {
    s.shard == Some(id) || s.shard_replaces == Some(id)
}

/// A binding names the rule.
pub open spec fn in_use(s: GSlot, id: Seq<char>) -> bool {
    shard_names(s, id) || s.bound == Some(id) || s.bound_replaces == Some(id)
}

/// What `lists_left` answers.
pub open spec fn left_over(s: GSlot, id: Seq<char>, ended: bool) -> bool {
    !in_use(s, id) && !ended && !lists_g(s.displaced, id)
}

/// What `taken_back` answers.
pub open spec fn taken_back(s: GSlot, id: Seq<char>) -> TakenBack {
    let unbinds = s.shard is Some && s.bound == s.shard;
    TakenBack { unbinds, unlists: unbinds || s.bound is None || s.bound == Some(id) }
}

/// What `relists` answers.
pub open spec fn relists(
    s: GSlot,
    id: Seq<char>,
    replaces: Option<Seq<char>>,
    old: Seq<char>,
) -> bool {
    &&& old != id
    &&& replaces != Some(old)
    &&& !lists_g(s.displaced, old)
    &&& !lists_g(s.duplicates, old)
}

/// What `pick` answers.
pub open spec fn picked(sides: Sides) -> Picked {
    let rebound = sides.ours && !(sides.base && sides.base_ours);
    Picked {
        rebound,
        ours: sides.ours && (!sides.tip || rebound || (sides.changed && sides.tip_ours)),
        aside: rebound && sides.tip && !sides.tip_ours && !(sides.base && sides.tip_base),
    }
}

/// The sides of a slot whose three ids are these.
pub open spec fn sides_of(
    base: Option<Seq<char>>,
    ours: Option<Seq<char>>,
    tip: Option<Seq<char>>,
    changed: bool,
) -> Sides {
    Sides {
        base: base is Some,
        ours: ours is Some,
        tip: tip is Some,
        base_ours: base is Some && base == ours,
        tip_ours: tip is Some && tip == ours,
        tip_base: tip is Some && tip == base,
        changed,
    }
}

/// Two runs that each gave the rule another id: the slot binds this run's,
/// and the other's is set aside, whatever the base held. Neither run's new
/// id is lost: the tip's is out of the slot only when it is set aside, or
/// when it is the one this run replaced; this run's, only when the run kept
/// its base's and the tip moved on.
pub proof fn lemma_two_runs(
    base: Option<Seq<char>>,
    ours: Option<Seq<char>>,
    tip: Option<Seq<char>>,
    changed: bool,
)
    ensures
        ({
            let pick = picked(sides_of(base, ours, tip, changed));
            let bound = if pick.ours {
                ours
            } else {
                tip
            };
            &&& ours is Some && tip is Some && ours != tip && ours != base && tip != base ==> bound
                == ours && pick.aside
            &&& tip is Some ==> bound == tip || pick.aside || (tip == base && ours != base)
            &&& ours is Some ==> bound == ours || ours == base
            &&& pick.aside ==> tip is Some && bound != tip
        }),
{
}

/// Something names the rule, so a later run can update or delete it.
pub open spec fn known(s: GSlot, id: Seq<char>) -> bool {
    ||| shard_names(s, id)
    ||| s.bound == Some(id)
    ||| s.bound_replaces == Some(id)
    ||| section_names(s.displaced, id)
    ||| section_names(s.duplicates, id)
}

/// An entry of the id says it replaces `old`, or will once `with_entry` adds
/// that it does.
pub open spec fn says(section: ISet<GEntry>, id: Seq<char>, old: Seq<char>) -> bool {
    section.contains(GEntry { id, replaces: Some(old) }) || section.contains(bare(id))
}

/// Neither the record's binding nor an entry of its lists names the rule.
pub open spec fn unnamed(s: GSlot, id: Seq<char>) -> bool {
    &&& s.bound != Some(id)
    &&& s.bound_replaces != Some(id)
    &&& !section_names(s.displaced, id)
    &&& !section_names(s.duplicates, id)
}

/// `with_binding`: the entry, unless its id is listed. An entry already there
/// that says it replaces nothing takes what the new one replaces.
pub open spec fn with_entry(section: ISet<GEntry>, e: GEntry) -> ISet<GEntry> {
    if section.contains(bare(e.id)) {
        section.remove(bare(e.id)).insert(e)
    } else if lists_g(section, e.id) {
        section
    } else {
        section.insert(e)
    }
}

/// `without_id`: every entry but the id's.
pub open spec fn without(section: ISet<GEntry>, id: Seq<char>) -> ISet<GEntry> {
    ISet::new(|e: GEntry| section.contains(e) && e.id != id)
}

pub open spec fn bare(id: Seq<char>) -> GEntry {
    GEntry { id, replaces: None }
}

/// Adding an entry forgets nothing, and names the entry's rule.
broadcast proof fn lemma_with(section: ISet<GEntry>, e: GEntry, id: Seq<char>)
    requires
        section_names(section, id) || e.id == id,
    ensures
        #[trigger] section_names(with_entry(section, e), id),
{
    if section_names(section, id) {
        let held = choose|held: GEntry| #[trigger]
            section.contains(held) && (held.id == id || held.replaces == Some(id));
        assert(held == bare(e.id) || with_entry(section, e).contains(held));
        assert(section.contains(bare(e.id)) ==> with_entry(section, e).contains(e));
    } else if !lists_g(section, e.id) {
        assert(with_entry(section, e).contains(e));
    }
}

/// Taking an id out forgets that id, and what its own entry replaced.
broadcast proof fn lemma_without(section: ISet<GEntry>, out: Seq<char>, id: Seq<char>)
    requires
        section_names(section, id),
        id != out,
        !section.contains(GEntry { id: out, replaces: Some(id) }),
    ensures
        #[trigger] section_names(without(section, out), id),
{
    let held = choose|held: GEntry| #[trigger]
        section.contains(held) && (held.id == id || held.replaces == Some(id));
    assert(held == GEntry { id: held.id, replaces: held.replaces });
    assert(without(section, out).contains(held));
}

/// An entry replaces the rule.
pub open spec fn entry_replaces(s: GSlot, id: Seq<char>) -> bool {
    exists|e: GEntry| #[trigger] (s.displaced + s.duplicates).contains(e) && e.replaces == Some(id)
}

/// `after`, with every rule an entry of `before` replaced and nothing names
/// any more listed under `duplicates`.
pub open spec fn relisted(before: GSlot, after: GSlot) -> GSlot {
    GSlot {
        duplicates: after.duplicates + ISet::new(
            |e: GEntry| e.replaces is None && entry_replaces(before, e.id) && !known(after, e.id),
        ),
        ..after
    }
}

/// Relisting keeps every name, and names what an entry replaced.
broadcast proof fn lemma_relisted(before: GSlot, after: GSlot, id: Seq<char>)
    ensures
        #[trigger] known(relisted(before, after), id) == (known(after, id) || entry_replaces(
            before,
            id,
        )),
{
    let end = relisted(before, after);
    if section_names(after.duplicates, id) {
        let e = choose|e: GEntry| #[trigger]
            after.duplicates.contains(e) && (e.id == id || e.replaces == Some(id));
        assert(end.duplicates.contains(e));
    } else if !known(after, id) && entry_replaces(before, id) {
        assert(end.duplicates.contains(bare(id)));
    }
}

/// The record's binding is gone from it.
pub open spec fn unbinds(fate: Fate) -> bool {
    !(fate is Kept || fate is LeftToTheOpen || fate is Undecided)
}

/// The shard takes the record's binding.
pub open spec fn takes(fate: Fate) -> bool {
    fate is Moved || fate is Displaced
}

/// The ids once `fold::apply` has written the step.
pub open spec fn after_fold(s: GSlot, step: FoldStep) -> GSlot {
    relisted(s, written(s, step))
}

/// What the step does to each part of the two files, in one place.
pub open spec fn written(s: GSlot, step: FoldStep) -> GSlot {
    let own = s.bound->0;
    let binds = takes(step.fate) || step.fate is Confirmed;
    let displaced = if step.fate is Displaced {
        with_entry(s.displaced, GEntry { id: s.shard->0, replaces: s.shard_replaces })
    } else {
        s.displaced
    };
    let displaced = if binds {
        without(displaced, own)
    } else {
        displaced
    };
    let displaced = if step.release_shards {
        without(displaced, s.shard->0)
    } else {
        displaced
    };
    let duplicates = if step.fate is Duplicate {
        with_entry(s.duplicates, bare(own))
    } else {
        s.duplicates
    };
    let duplicates = if step.list_replaced {
        with_entry(duplicates, bare(s.bound_replaces->0))
    } else {
        duplicates
    };
    let duplicates = if binds {
        without(duplicates, own)
    } else {
        duplicates
    };
    let duplicates = if step.release_shards {
        without(duplicates, s.shard->0)
    } else {
        duplicates
    };
    let duplicates = if step.list_unfinished {
        with_entry(duplicates, bare(s.shard_replaces->0))
    } else {
        duplicates
    };
    GSlot {
        shard: if takes(step.fate) {
            s.bound
        } else {
            s.shard
        },
        shard_replaces: if takes(step.fate) {
            s.bound_replaces
        } else {
            s.shard_replaces
        },
        bound: if unbinds(step.fate) {
            None
        } else {
            s.bound
        },
        bound_replaces: if unbinds(step.fate) {
            None
        } else {
            s.bound_replaces
        },
        displaced,
        duplicates,
    }
}

/// Only a binding replaces a rule. What an entry says it replaces need not be
/// what a binding of the same rule says.
pub open spec fn wf(s: GSlot) -> bool {
    &&& s.shard is None ==> s.shard_replaces is None
    &&& s.bound is None ==> s.bound_replaces is None
    &&& bare_duplicates(s)
}

/// No entry of `duplicates` says what its rule replaces: every writer takes
/// that off, since a duplicate is only deleted.
pub open spec fn bare_duplicates(s: GSlot) -> bool {
    forall|e: GEntry| #[trigger] s.duplicates.contains(e) ==> e.replaces is None
}

/// A step with nothing else to do.
pub open spec fn just(fate: Fate) -> FoldStep {
    FoldStep { fate, list_replaced: false, list_unfinished: false, release_shards: false }
}

/// The step lists every rule a binding it takes away replaced, unless
/// something still names it.
pub open spec fn lists_enough(s: GSlot, step: FoldStep) -> bool {
    let fate = step.fate;
    &&& unbinds(fate) ==> s.bound is Some
    &&& fate is Moved ==> s.shard is None || s.bound_replaces == s.shard
    &&& fate is Displaced ==> s.shard is Some && s.shard != s.bound
    &&& fate is Confirmed ==> s.shard == s.bound
    &&& step.release_shards ==> fate is Duplicate && s.shard is Some && s.shard != s.bound
    &&& step.list_replaced ==> s.bound_replaces is Some && !shard_names(s, s.bound_replaces->0)
    &&& step.list_unfinished ==> takes(fate) && s.shard_replaces is Some && s.bound
        != s.shard_replaces
    &&& unbinds(fate) && !takes(fate) && !step.list_replaced ==> (s.bound_replaces matches Some(old)
        ==> shard_names(s, old) || lists_g(s.displaced, old))
    &&& takes(fate) && !step.list_unfinished ==> (s.shard_replaces matches Some(old) ==> {
        ||| !unnamed(s, old)
        ||| fate is Displaced && (!lists_g(s.displaced, s.shard->0) || says(
            s.displaced,
            s.shard->0,
            old,
        ))
    })
}

/// A step that lists enough forgets no rule but the address it drops, and
/// hands the cleanup no rule the shard binds.
pub open spec fn keeps_step(s: GSlot, step: FoldStep) -> bool {
    let after = after_fold(s, step);
    &&& forall|id: Seq<char>| #[trigger]
        known(s, id) ==> known(after, id) || (step.fate is Dropped && s.bound == Some(id))
    &&& (after.shard matches Some(id) ==> {
        &&& lists_g(after.displaced, id) ==> lists_g(s.displaced, id) && after.shard == s.shard
        &&& lists_g(after.duplicates, id) && !(step.fate is Duplicate && s.shard == s.bound)
            ==> lists_g(s.duplicates, id) && after.shard == s.shard
    })
}

pub open spec fn keeps_all(s: GSlot) -> bool {
    forall|step: FoldStep|
        #![trigger after_fold(s, step)]
        lists_enough(s, step) ==> keeps_step(s, step)
}

proof fn lemma_nothing_replaced(s: GSlot, after: GSlot)
    requires
        forall|e: GEntry| #[trigger]
            (s.displaced + s.duplicates).contains(e) ==> (e.replaces matches Some(old) ==> known(
                after,
                old,
            )),
    ensures
        relisted(s, after) == after,
{
    assert(relisted(s, after).duplicates =~= after.duplicates);
}

/// What an entry replaces is known.
proof fn lemma_known_entries(s: GSlot)
    ensures
        forall|e: GEntry| #[trigger]
            (s.displaced + s.duplicates).contains(e) ==> (e.replaces matches Some(old) ==> known(
                s,
                old,
            )),
{
    assert forall|e: GEntry| #[trigger]
        (s.displaced + s.duplicates).contains(e) && e.replaces is Some implies known(
        s,
        e.replaces->0,
    ) by {
        assert(s.displaced.contains(e) || s.duplicates.contains(e));
    }
}

proof fn lemma_fold(s: GSlot)
    ensures
        keeps_all(s),
        relisted(s, s) == s,
{
    lemma_known_entries(s);
    lemma_nothing_replaced(s, s);
    assert forall|step: FoldStep|
        #![trigger after_fold(s, step)]
        lists_enough(s, step) implies keeps_step(s, step) by {
        let mid = written(s, step);
        assert forall|id: Seq<char>| #[trigger] known(s, id) implies known(after_fold(s, step), id)
            || (step.fate is Dropped && s.bound == Some(id)) by {
            lemma_relisted(s, mid, id);
            if !entry_replaces(s, id) && !(step.fate is Dropped && s.bound == Some(id)) {
                lemma_written(s, step, id);
            }
        }
        if let Some(id) = after_fold(s, step).shard {
            let end = after_fold(s, step);
            if lists_g(end.displaced, id) {
                let e = choose|e: GEntry| #[trigger] end.displaced.contains(e) && e.id == id;
                assert(mid.displaced.contains(e));
                assert(s.displaced.contains(e));
            }
            if lists_g(end.duplicates, id) && !(step.fate is Duplicate && s.shard == s.bound) {
                let e = choose|e: GEntry| #[trigger] end.duplicates.contains(e) && e.id == id;
                assert(mid.duplicates.contains(e));
                assert(s.duplicates.contains(e));
            }
        }
    }
}

/// What the step writes keeps every name but those the lists' entries give
/// the rules they replace.
proof fn lemma_written(s: GSlot, step: FoldStep, id: Seq<char>)
    requires
        lists_enough(s, step),
        known(s, id),
        !entry_replaces(s, id),
        !(step.fate is Dropped && s.bound == Some(id)),
    ensures
        known(written(s, step), id),
{
    broadcast use {lemma_with, lemma_without};

    assert forall|e: GEntry|
        #![trigger s.displaced.contains(e)]
        #![trigger s.duplicates.contains(e)]
        s.displaced.contains(e) || s.duplicates.contains(e) implies e.replaces != Some(id) by {
        assert((s.displaced + s.duplicates).contains(e));
    }
    let (after, own) = (written(s, step), s.bound->0);
    if !shard_names(after, id) && after.bound != Some(id) && after.bound_replaces != Some(id) {
        let (listed, held) = (section_names(s.displaced, id), section_names(s.duplicates, id));
        match step.fate {
            Fate::Displaced => {
                let e = GEntry { id: s.shard->0, replaces: s.shard_replaces };
                let next = with_entry(s.displaced, e);
                if s.shard == Some(id) || listed {
                    assert(section_names(next, id));
                } else if s.shard_replaces == Some(id) && !step.list_unfinished && !held {
                    if lists_g(s.displaced, id) {
                        assert(listed);
                    }
                    assert(next.contains(e));
                    assert(section_names(next, id));
                }
                if section_names(next, id) {
                    assert(section_names(without(next, own), id));
                } else if held {
                    assert(section_names(without(s.duplicates, own), id));
                }
            },
            Fate::Moved | Fate::Confirmed => {
                if listed || lists_g(s.displaced, id) {
                    assert(section_names(s.displaced, id));
                    assert(section_names(without(s.displaced, own), id));
                } else if step.list_replaced && s.bound_replaces == Some(id) {
                    let next = with_entry(s.duplicates, bare(id));
                    assert(section_names(next, id));
                    assert(!next.contains(GEntry { id: own, replaces: Some(id) }));
                    assert(section_names(without(next, own), id));
                }
            },
            Fate::Duplicate => {
                let next = with_entry(s.duplicates, bare(own));
                if s.bound == Some(id) || held {
                    assert(section_names(next, id));
                }
                if lists_g(s.displaced, id) {
                    assert(listed);
                }
                if listed && step.release_shards {
                    assert(section_names(without(s.displaced, s.shard->0), id));
                }
                assert(!next.contains(GEntry { id: s.shard->0, replaces: Some(id) }));
            },
            _ => {
                if lists_g(s.displaced, id) {
                    assert(listed);
                }
            },
        }
    }
}

/// The merged binding is the rule production deploys.
pub open spec fn productions(s: GSlot, merge: Merge, deploys: Option<Said>) -> bool {
    if merge.sysdig || s.shard is None {
        deploys == Some(Said::Yes)
    } else {
        true
    }
}

/// Production took the shard's rule back while the record bound another.
pub open spec fn took_back(s: GSlot, merge: Merge) -> bool {
    merge.sysdig && lists_g(s.duplicates, s.shard->0) && s.bound_replaces != s.shard
}

/// The shard may take the record's binding.
pub open spec fn may_take(s: GSlot, merge: Merge, deploys: Option<Said>) -> bool {
    &&& merge.stored
    &&& s.bound is Some
    &&& s.shard != s.bound
    &&& productions(s, merge, deploys)
    &&& s.shard is None || (merge.confirmed && !took_back(s, merge))
}

/// What becomes of the record's binding, case by case.
pub open spec fn fate_of(s: GSlot, merge: Merge, deploys: Option<Said>) -> Fate {
    if s.bound is None {
        Fate::Kept
    } else if !merge.stored {
        if deploys == Some(Said::No) {
            Fate::Duplicate
        } else {
            Fate::Dropped
        }
    } else if s.shard is None {
        if deploys == Some(Said::Yes) {
            Fate::Moved
        } else {
            Fate::Kept
        }
    } else if s.shard == s.bound {
        Fate::Confirmed
    } else if merge.sysdig && deploys == Some(Said::Unread) {
        Fate::Undecided
    } else if !productions(s, merge, deploys) && merge.open {
        Fate::LeftToTheOpen
    } else if !may_take(s, merge, deploys) {
        Fate::Duplicate
    } else if s.bound_replaces == s.shard {
        Fate::Moved
    } else {
        Fate::Displaced
    }
}

/// The contract of the fold on one slot.
pub open spec fn fold_is(s: GSlot, merge: Merge, deploys: Option<Said>, step: FoldStep) -> bool {
    let after = after_fold(s, step);
    // Exactly what becomes of the binding, and only once what it depends on was
    // asked.
    &&& step.fate == fate_of(s, merge, deploys)
    &&& s.bound is Some && (!merge.stored || s.shard is None || (merge.sysdig && s.shard
        != s.bound))
        ==> deploys is Some
    // The shard takes the merged binding exactly when it may, and moves to
    // nothing else.
    &&& takes(step.fate) == may_take(s, merge, deploys)
    &&& after.shard == if may_take(s, merge, deploys) {
        s.bound
    } else {
        s.shard
    }
    // The shard's rule goes to the cleanup only when the shard stops naming it.
    &&& step.fate is Displaced ==> s.shard is Some && !shard_names(
        after,
        s.shard->0,
    )
    // Only an address production may deploy leaves without a trace.
    &&& step.fate is Dropped ==> !merge.stored && deploys is Some && !(
    deploys->0 is No)
    // An answer that cannot be read changes no stored id.
    &&& merge.stored && deploys == Some(Said::Unread) && s.shard != s.bound && (merge.sysdig
        || s.shard is None) ==> after
        == s
    // Only a binding can leave the record.
    &&& unbinds(step.fate)
        ==> s.bound is Some
    // The change that did not merge keeps its copy.
    &&& step.fate is LeftToTheOpen
        ==> merge.open
    // No id is forgotten. (A derived address replaces no rule.)
    &&& wf(s) && (merge.stored || s.bound_replaces is None) ==> {
        &&& wf(after)
        &&& forall|id: Seq<char>| #[trigger]
            known(s, id) ==> known(after, id) || (step.fate is Dropped && s.bound == Some(id))
    }
    // The cleanup is not handed the rule the shard binds.
    &&& merge.stored || s.bound_replaces is None ==> (after.shard matches Some(id) ==> {
        &&& lists_g(after.displaced, id) ==> lists_g(s.displaced, id) && after.shard == s.shard
        &&& lists_g(after.duplicates, id) && (merge.stored || s.shard != s.bound) ==> lists_g(
            s.duplicates,
            id,
        ) && after.shard == s.shard
    })
}

/// The slot of one name-keyed entry: neither file names a rule it replaces.
pub open spec fn named_slot(s: GSlot, held: Option<Seq<char>>, id: Seq<char>) -> bool {
    &&& s.shard == held
    &&& s.bound == Some(id)
    &&& s.shard_replaces is None
    &&& s.bound_replaces is None
    &&& forall|e: GEntry| #[trigger] (s.displaced + s.duplicates).contains(e) ==> e.replaces is None
}

/// The contract of the fold on one name-keyed entry.
pub open spec fn named_is(s: GSlot, merged_now: bool, fate: Fate) -> bool {
    let after = after_fold(
        s,
        FoldStep { fate, list_replaced: false, list_unfinished: false, release_shards: false },
    );
    // The state file takes the entry when it has none of its key, or the forge
    // says a change merged.
    &&& after.shard == if s.shard is None || merged_now {
        s.bound
    } else {
        s.shard
    }
    &&& takes(fate) == (after.shard != s.shard)
    &&& fate is Displaced ==> s.shard is Some
    &&& unbinds(fate) == (after.shard == s.bound)
    &&& fate is Moved || fate is Confirmed || fate is Displaced || fate is Kept
    &&& wf(s) ==> {
        &&& wf(after)
        &&& forall|id: Seq<char>| #[trigger] known(s, id) ==> known(after, id)
    }
}

/// Whether a copy of the id may be production's on a tenant that accepts
/// `RELEASE`: a derived address, a binding or the rule it replaces, or a YARA
/// file no shard binds; never the shard's own rule created again beside it.
pub open spec fn guarded(s: GSlot, id: Seq<char>, retired: Retired) -> bool {
    ||| retired.derived
    ||| retired.held is Duplicate && retired.harfanglab && s.shard is None
    ||| retired.held is Replaced
    ||| retired.held is Binding && !(retired.sysdig && retired.same_rule && s.shard is Some
        && s.bound_replaces == s.shard)
}

/// Another rule's file, production's shard, or this record's own binding holds
/// the id.
pub open spec fn owned(s: GSlot, id: Seq<char>, held: Held, elsewhere: Option<bool>) -> bool {
    shard_names(s, id) || (!(held is Binding) && s.bound == Some(id)) || elsewhere == Some(true)
}

/// The contract of the staging cleanup on one id: which of the four it is,
/// exactly.
pub open spec fn cleans(
    s: GSlot,
    id: Seq<char>,
    retired: Retired,
    answers: Answers,
    action: Action,
) -> bool {
    let release = answers.release == Some(true);
    let productions = release && guarded(s, id, retired) && answers.tip == Some(true);
    if owned(s, id, retired.held, answers.owned) {
        action == Action::Leave(Left::OwnedElsewhere)
    } else {
        &&& answers.owned == Some(false)
        &&& answers.release is Some
        &&& release && guarded(s, id, retired) ==> answers.tip is Some
        &&& action == if productions {
            Action::Leave(Left::Production)
        } else if release && s.shard_replaces is Some {
            Action::Leave(Left::Unfinished)
        } else {
            Action::Delete
        }
    }
}

/// The record forgets an id only when it was deleted, or left for a reason
/// that is not a failure, and nothing it replaces waits for the next run.
pub open spec fn forgets(action: Action, outcome: Option<Outcome>, replaced_kept: bool) -> bool {
    !replaced_kept && match action {
        Action::Leave(left) => !(left is Unfinished),
        Action::Delete => outcome == Some(Outcome::Deleted) || outcome == Some(Outcome::Left),
    }
}

// ---- The order of the retirements. ----
pub open spec fn in_range(replaces: Seq<Vec<usize>>) -> bool {
    forall|i: int, k: int|
        0 <= i < replaces.len() && 0 <= k < replaces[i]@.len() ==> #[trigger] replaces[i]@[k]
            < replaces.len()
}

/// Each rule that replaces none is before every one that replaces it.
pub open spec fn leaves_first(replaces: Seq<Vec<usize>>, order: Seq<usize>) -> bool {
    forall|p: int, k: int|
        0 <= p < order.len() && 0 <= k < replaces[order[p] as int]@.len() && replaces[(
        #[trigger] replaces[order[p] as int]@[k]) as int]@.len() == 0 ==> order.take(p).contains(
            replaces[order[p] as int]@[k],
        )
}

/// A retirement before `at` that `replaces` names is kept.
pub open spec fn waits(replaces: Seq<usize>, forgotten: Seq<bool>, at: int) -> bool {
    exists|k: int|
        0 <= k < replaces.len() && (#[trigger] replaces[k]) < at && !forgotten[replaces[k] as int]
}

/// What `settled` forgets, of retirements in the order `replaced_first` gives:
/// no entry while the retirement of a rule it alone may name is kept.
proof fn lemma_settled(ended: Seq<Ended>, forgotten: Seq<bool>, at: int, k: int)
    requires
        forgotten.len() == ended.len(),
        0 <= at < ended.len(),
        0 <= k < ended[at].replaces@.len(),
        ended[at].replaces@[k] < at,
        forgotten[at] == forgets(
            ended[at].action,
            ended[at].outcome,
            waits(ended[at].replaces@, forgotten, at),
        ),
        forgotten[at],
    ensures
        forgotten[ended[at].replaces@[k] as int],
{
}

/// `order` holds exactly the visited, once each, and what they need first.
spec fn visited(replaces: Seq<Vec<usize>>, state: Seq<Visit>, order: Seq<usize>) -> bool {
    &&& state.len() == replaces.len()
    &&& order.no_duplicates()
    &&& forall|p: int|
        0 <= p < order.len() ==> (#[trigger] order[p]) < state.len()
            && state[order[p] as int] is Done
    &&& forall|i: usize| i < state.len() && state[i as int] is Done ==> #[trigger] order.contains(i)
    &&& forall|i: int|
        0 <= i < state.len() && #[trigger] state[i] is Open ==> replaces[i]@.len() > 0
    &&& leaves_first(replaces, order)
}

/// Nothing visited is undone, and nothing is left open.
spec fn goes_on(was: Seq<Visit>, now: Seq<Visit>) -> bool {
    &&& was.len() == now.len()
    &&& forall|i: int| 0 <= i < was.len() && !(was[i] is Not) ==> #[trigger] now[i] == was[i]
    &&& forall|i: int| 0 <= i < was.len() && was[i] is Not ==> !(#[trigger] now[i] is Open)
}

spec fn waiting(state: Seq<Visit>) -> Set<int> {
    vstd::set_lib::set_int_range(0, state.len() as int).filter(|i: int| state[i] is Not)
}

proof fn lemma_no_more(was: Seq<Visit>, now: Seq<Visit>)
    requires
        goes_on(was, now),
    ensures
        waiting(now).len() <= waiting(was).len(),
{
    vstd::set_lib::lemma_int_range(0, was.len() as int);
    vstd::set_lib::lemma_len_subset(waiting(now), waiting(was));
}

proof fn lemma_fewer(was: Seq<Visit>, now: Seq<Visit>, at: int)
    requires
        0 <= at < was.len(),
        was[at] is Not,
        now == was.update(at, Visit::Open),
    ensures
        waiting(now).len() < waiting(was).len(),
{
    vstd::set_lib::lemma_int_range(0, was.len() as int);
    assert(waiting(now) =~= waiting(was).remove(at));
}

proof fn lemma_push(replaces: Seq<Vec<usize>>, state: Seq<Visit>, order: Seq<usize>, at: usize)
    requires
        visited(replaces, state, order),
        in_range(replaces),
        at < state.len(),
        !(state[at as int] is Done),
        forall|k: int|
            0 <= k < replaces[at as int]@.len() && replaces[(
            #[trigger] replaces[at as int]@[k]) as int]@.len() == 0
                ==> state[replaces[at as int]@[k] as int] is Done,
    ensures
        visited(replaces, state.update(at as int, Visit::Done), order.push(at)),
{
    let (now, next) = (state.update(at as int, Visit::Done), order.push(at));
    assert forall|i: usize| i < now.len() && now[i as int] is Done implies #[trigger] next.contains(
        i,
    ) by {
        if i == at {
            assert(next[order.len() as int] == at);
        } else {
            assert(order.contains(i));
            let p = choose|p: int| 0 <= p < order.len() && order[p] == i;
            assert(next[p] == i);
        }
    }
    assert forall|p: int, k: int|
        0 <= p < next.len() && 0 <= k < replaces[next[p] as int]@.len() && replaces[(
        #[trigger] replaces[next[p] as int]@[k]) as int]@.len() == 0 implies next.take(p).contains(
        replaces[next[p] as int]@[k],
    ) by {
        let old = replaces[next[p] as int]@[k];
        assert(next.take(p) =~= order.take(p));
        if p < order.len() {
            assert(next[p] == order[p]);
            assert(order.take(p).contains(replaces[order[p] as int]@[k]));
        } else {
            assert(order.take(p) =~= order);
            assert(state[old as int] is Done);
        }
    }
}

proof fn lemma_whole(replaces: Seq<Vec<usize>>, state: Seq<Visit>, order: Seq<usize>)
    requires
        visited(replaces, state, order),
        forall|i: int| 0 <= i < state.len() ==> #[trigger] state[i] is Done,
        state.len() <= usize::MAX,
    ensures
        order.len() == replaces.len(),
        forall|i: usize| i < replaces.len() ==> #[trigger] order.contains(i),
{
    let all = vstd::set_lib::set_int_range(0, state.len() as int);
    vstd::set_lib::lemma_int_range(0, state.len() as int);
    let at = order.map_values(|i: usize| i as int);
    assert(at.no_duplicates());
    at.unique_seq_to_set();
    assert(at.to_set() =~= all) by {
        assert forall|i: int| #[trigger] all.contains(i) implies at.to_set().contains(i) by {
            assert(state[i] is Done);
            assert(order.contains(i as usize));
            let p = choose|p: int| 0 <= p < order.len() && order[p] == i as usize;
            assert(at[p] == i);
        }
    }
}

// ---- Any history: the theorem. ----
/// Why an id is no longer kept: the only four reasons.
#[expect(dead_code, reason = "a ghost type of the proof: a normal build erases its uses")]
pub ghost enum Why {
    /// This run deleted the rule, or found it gone.
    Deleted,
    /// The rule or address is production's: the tip deploys it.
    Productions,
    /// Another rule's shard or record holds it.
    Elsewhere,
    /// The tenant's rule failed the marker check: opentide does not own it.
    NotOurs,
}

/// A slot, and every id a run ended or left, with its reason. A binding or an
/// entry that replaced the rule may name it for one step more.
#[expect(dead_code, reason = "a ghost type of the proof: a normal build erases its uses")]
pub ghost struct World {
    pub s: GSlot,
    pub gone: ISet<(Seq<char>, Why)>,
}

pub open spec fn is_gone(gone: ISet<(Seq<char>, Why)>, id: Seq<char>) -> bool {
    exists|why: Why| #[trigger] gone.contains((id, why))
}

/// What `hands_over` answers.
pub open spec fn handed(
    shard: Option<Seq<char>>,
    id: Seq<char>,
    held: Held,
    sysdig: bool,
    action: Action,
) -> bool {
    sysdig && (held is Binding || held is Replaced) && action == Action::Leave(Left::Production)
        && shard != Some(id)
}

/// One step on a slot.
#[expect(dead_code, reason = "a ghost type of the proof: a normal build erases its uses")]
pub ghost enum Step {
    /// A production push folds a merged binding: what `fold_slot` decides.
    Fold { merge: Merge, deploys: Option<Said>, step: FoldStep },
    /// The same push folds a name-keyed entry: what `fold_named` decides.
    Named { merged_now: bool, fate: Fate },
    /// The staging cleanup of a closed change retires one id: what `clean`,
    /// `hands_over` and `settles` decide.
    Retire {
        id: Seq<char>,
        retired: Retired,
        answers: Answers,
        action: Action,
        outcome: Option<Outcome>,
        replaced_kept: bool,
        /// The rules another rule's shard or record holds, which
        /// `retire::plan` leaves out.
        elsewhere: ISet<Seq<char>>,
    },
    /// A pull request's Sysdig run writes the record (`inflight_sysdig`,
    /// `leave_older`, `inflight_released`): it binds `bound`, with `pending`
    /// still to retire, having `ended` rules on the tenant.
    Records {
        bound: Option<Seq<char>>,
        replaces: Option<Seq<char>>,
        pending: Option<Seq<char>>,
        ended: ISet<(Seq<char>, Why)>,
    },
    /// Production's Sysdig run writes the shard (`record_sysdig`).
    Binds { id: Seq<char>, replaces: Option<Seq<char>>, ended: ISet<(Seq<char>, Why)> },
    /// Any other write of a deploy run leaves the slot `after`, having dropped
    /// `dropped`; `persists` for production's, which may write the shard.
    /// ASSUMED to meet `run_keeps` (#4597): the writers of the platforms other
    /// than Sysdig, the deletes, and a replay as a whole.
    Run { after: GSlot, dropped: ISet<(Seq<char>, Why)>, persists: bool },
}

/// The ids once `retire::settle` and `retire::list_guarded` wrote one
/// retirement.
pub open spec fn after_retire(
    s: GSlot,
    id: Seq<char>,
    retired: Retired,
    action: Action,
    outcome: Option<Outcome>,
    replaced_kept: bool,
    elsewhere: ISet<Seq<char>>,
) -> GSlot {
    let unbound = if retired.held is Binding {
        GSlot { bound: None, bound_replaces: None, ..s }
    } else {
        s
    };
    if handed(s.shard, id, retired.held, retired.sysdig, action) {
        GSlot {
            duplicates: with_entry(s.duplicates, bare(id)) + pending(
                s,
                id,
                retired.held,
                elsewhere,
            ),
            ..unbound
        }
    } else if forgets(action, outcome, replaced_kept) {
        GSlot {
            displaced: without(s.displaced, id),
            duplicates: without(s.duplicates, id),
            ..unbound
        }
    } else {
        s
    }
}

/// The rule `r` is named only as what the retired binding or entry replaces.
pub open spec fn replaced_by(s: GSlot, id: Seq<char>, held: Held, r: Seq<char>) -> bool {
    ||| held is Binding && s.bound_replaces == Some(r)
    ||| s.displaced.contains(GEntry { id, replaces: Some(r) })
    ||| s.duplicates.contains(GEntry { id, replaces: Some(r) })
}

/// The rules a binding handed over was still replacing, which the same plan
/// retires: `list_guarded` lists each beside it, for its retire may fail.
pub open spec fn pending(s: GSlot, id: Seq<char>, held: Held, elsewhere: ISet<Seq<char>>) -> ISet<
    GEntry,
> {
    ISet::new(
        |e: GEntry|
            {
                &&& e.replaces is None
                &&& e.id != id
                &&& replaced_by(s, id, held, e.id)
                &&& !shard_names(s, e.id)
                &&& s.bound != Some(e.id)
                &&& !lists_g(s.displaced, e.id)
                &&& !lists_g(s.duplicates, e.id)
                &&& !elsewhere.contains(e.id)
            },
    )
}

/// The ids one retirement ends: its own, unless it is handed over, once it
/// was deleted or left for good, whatever still names it; and those it
/// replaced that another rule holds.
pub open spec fn retires(
    s: GSlot,
    after: GSlot,
    id: Seq<char>,
    retired: Retired,
    action: Action,
    outcome: Option<Outcome>,
    elsewhere: ISet<Seq<char>>,
) -> ISet<(Seq<char>, Why)> {
    ISet::new(
        |gone: (Seq<char>, Why)|
            {
                ||| gone == (id, why(action, outcome)) && forgets(action, outcome, false)
                    && !handed(s.shard, id, retired.held, retired.sysdig, action)
                ||| gone.1 is Elsewhere && elsewhere.contains(gone.0) && replaced_by(
                    s,
                    id,
                    retired.held,
                    gone.0,
                ) && !known(after, gone.0)
            },
    )
}

pub open spec fn why(action: Action, outcome: Option<Outcome>) -> Why {
    match action {
        Action::Leave(Left::Production) => Why::Productions,
        Action::Leave(_) => Why::Elsewhere,
        Action::Delete => if outcome == Some(Outcome::Deleted) {
            Why::Deleted
        } else {
            Why::NotOurs
        },
    }
}

/// The ids once a pull request's Sysdig run wrote the record: what
/// `write::left_listed`, `write::take_displaced` and the binding after them do.
pub open spec fn after_record(
    s: GSlot,
    bound: Option<Seq<char>>,
    replaces: Option<Seq<char>>,
    pending: Option<Seq<char>>,
    ended: ISet<(Seq<char>, Why)>,
) -> GSlot {
    let next = GSlot { bound, bound_replaces: replaces, ..s };
    let left = |id: Seq<char>|
        s.bound == Some(id) || s.bound_replaces == Some(id) || pending == Some(id);
    let listed = GSlot {
        duplicates: ISet::new(
            |e: GEntry|
                if s.duplicates.contains(e) {
                    !in_use(next, e.id)
                } else {
                    e.replaces is None && left(e.id) && left_over(next, e.id, is_gone(ended, e.id))
                        && !lists_g(s.duplicates, e.id)
                },
        ),
        ..next
    };
    GSlot {
        displaced: match bound {
            Some(id) if lists_g(s.displaced, id) => taken_out(listed, id, replaces),
            _ => s.displaced,
        },
        ..listed
    }
}

/// `displaced` once a run binds *id* again: without its entry, and with
/// the rule that entry was replacing when nothing else names it.
pub open spec fn taken_out(s: GSlot, id: Seq<char>, replaces: Option<Seq<char>>) -> ISet<GEntry> {
    ISet::new(
        |e: GEntry|
            {
                ||| s.displaced.contains(e) && e.id != id
                ||| e == bare(e.id) && s.displaced.contains(GEntry { id, replaces: Some(e.id) })
                    && relists(s, id, replaces, e.id)
            },
    )
}

/// The ids once production's Sysdig run wrote the shard, then the record.
pub open spec fn after_bind(s: GSlot, id: Seq<char>, replaces: Option<Seq<char>>) -> GSlot {
    let step = taken_back(s, id);
    let released = s.shard != Some(id) && (lists_g(s.duplicates, id) || lists_g(s.displaced, id));
    GSlot {
        shard: Some(id),
        shard_replaces: replaces,
        bound: if released && step.unbinds {
            None
        } else {
            s.bound
        },
        bound_replaces: if released && step.unbinds {
            None
        } else {
            s.bound_replaces
        },
        displaced: if released {
            taken_out(s, id, replaces)
        } else {
            s.displaced
        },
        duplicates: if released && step.unlists {
            without(s.duplicates, id)
        } else {
            s.duplicates
        },
    }
}

/// Nothing the record knew is forgotten but what the run ended, and the
/// shard is not written.
proof fn lemma_record(
    s: GSlot,
    bound: Option<Seq<char>>,
    replaces: Option<Seq<char>>,
    pending: Option<Seq<char>>,
    ended: ISet<(Seq<char>, Why)>,
)
    requires
        wf(s),
        bound is None ==> replaces is None,
    ensures
        ({
            let after = after_record(s, bound, replaces, pending, ended);
            &&& wf(after)
            &&& forall|id: Seq<char>| #[trigger]
                known(s, id) || pending == Some(id) ==> known(after, id) || is_gone(ended, id)
        }),
{
    let after = after_record(s, bound, replaces, pending, ended);
    assert forall|id: Seq<char>| #[trigger] known(s, id) || pending == Some(id) implies known(
        after,
        id,
    ) || is_gone(ended, id) by {
        if !in_use(after, id) && !is_gone(ended, id) {
            if section_names(s.displaced, id) {
                let e = choose|e: GEntry| #[trigger]
                    s.displaced.contains(e) && (e.id == id || e.replaces == Some(id));
                if lists_g(s.displaced, id) {
                    let own = choose|e: GEntry| #[trigger] s.displaced.contains(e) && e.id == id;
                    assert(after.displaced.contains(own));
                } else if after.displaced.contains(e) {
                } else if lists_g(after.duplicates, id) {
                    let own = choose|e: GEntry| #[trigger]
                        after.duplicates.contains(e) && e.id == id;
                    assert(section_names(after.duplicates, id));
                } else {
                    assert(e == GEntry { id: bound->0, replaces: Some(id) });
                    assert(after.displaced.contains(bare(id)));
                }
            } else if lists_g(s.displaced, id) {
                assert(section_names(s.displaced, id));
            } else if section_names(s.duplicates, id) {
                let e = choose|e: GEntry| #[trigger]
                    s.duplicates.contains(e) && (e.id == id || e.replaces == Some(id));
                assert(after.duplicates.contains(e));
            } else {
                assert(!lists_g(s.duplicates, id));
                assert(after.duplicates.contains(bare(id)));
            }
        }
    }
}

/// Production's binding forgets nothing but the rules the shard's former
/// binding named, and the one the record's replaced when it goes with it.
proof fn lemma_bind(s: GSlot, id: Seq<char>, replaces: Option<Seq<char>>)
    requires
        wf(s),
    ensures
        wf(after_bind(s, id, replaces)),
        forall|old: Seq<char>| #[trigger]
            known(s, old) ==> known(after_bind(s, id, replaces), old) || shard_names(s, old)
                || s.bound_replaces == Some(old),
{
    let after = after_bind(s, id, replaces);
    assert forall|old: Seq<char>| #[trigger] known(s, old) implies known(after, old) || shard_names(
        s,
        old,
    ) || s.bound_replaces == Some(old) by {
        if lists_g(s.duplicates, old) && old != id {
            let e = choose|e: GEntry| #[trigger] s.duplicates.contains(e) && e.id == old;
            assert(after.duplicates.contains(e));
        } else if section_names(s.displaced, old) && old != id {
            let e = choose|e: GEntry| #[trigger]
                s.displaced.contains(e) && (e.id == old || e.replaces == Some(old));
            if lists_g(s.displaced, old) {
                let own = choose|e: GEntry| #[trigger] s.displaced.contains(e) && e.id == old;
                assert(after.displaced.contains(own));
            } else if e.id != id {
                assert(after.displaced.contains(e));
            } else {
                assert(e == GEntry { id, replaces: Some(old) });
                assert(replaces == Some(old) || after.displaced.contains(bare(old))
                    || after.displaced == s.displaced);
            }
        } else if section_names(s.duplicates, old) && old != id {
            let e = choose|e: GEntry| #[trigger]
                s.duplicates.contains(e) && (e.id == old || e.replaces == Some(old));
            assert(after.duplicates.contains(e));
        }
    }
}

/// What a deploy run must keep. A run that does not persist state (a pull
/// request's) neither moves the shard nor deletes a rule it names.
pub open spec fn run_keeps(
    s: GSlot,
    after: GSlot,
    dropped: ISet<(Seq<char>, Why)>,
    persists: bool,
) -> bool {
    &&& wf(after)
    &&& forall|id: Seq<char>| #[trigger] known(s, id) ==> known(after, id) || is_gone(dropped, id)
    &&& !persists ==> {
        &&& after.shard == s.shard
        &&& after.shard_replaces == s.shard_replaces
        &&& forall|id: Seq<char>| #[trigger]
            dropped.contains((id, Why::Deleted)) ==> !shard_names(s, id)
    }
}

/// Of the rules a run ended, those nothing names once it recorded.
pub open spec fn no_more(ended: ISet<(Seq<char>, Why)>, after: GSlot) -> ISet<(Seq<char>, Why)> {
    ISet::new(|gone: (Seq<char>, Why)| ended.contains(gone) && !known(after, gone.0))
}

pub open spec fn next(w: World, step: Step) -> World {
    match step {
        Step::Fold { step, .. } => World {
            s: after_fold(w.s, step),
            gone: if step.fate is Dropped {
                w.gone.insert((w.s.bound->0, Why::Productions))
            } else {
                w.gone
            },
        },
        Step::Named { fate, .. } => World {
            s: after_fold(
                w.s,
                FoldStep {
                    fate,
                    list_replaced: false,
                    list_unfinished: false,
                    release_shards: false,
                },
            ),
            ..w
        },
        Step::Retire { id, retired, action, outcome, replaced_kept, elsewhere, .. } => {
            let after = after_retire(w.s, id, retired, action, outcome, replaced_kept, elsewhere);
            World {
                s: after,
                gone: w.gone.union(retires(w.s, after, id, retired, action, outcome, elsewhere)),
            }
        },
        Step::Records { bound, replaces, pending, ended } => {
            let after = after_record(w.s, bound, replaces, pending, ended);
            World { s: after, gone: w.gone.union(no_more(ended, after)) }
        },
        Step::Binds { id, replaces, ended } => {
            let after = after_bind(w.s, id, replaces);
            World { s: after, gone: w.gone.union(no_more(ended, after)) }
        },
        Step::Run { after, dropped, .. } => World { s: after, gone: w.gone.union(dropped) },
    }
}

/// Whether the step can be taken: the decisions are the contracts of the
/// functions that ship.
pub open spec fn can(w: World, step: Step) -> bool {
    match step {
        Step::Fold { merge, deploys, step } => {
            &&& fold_is(
                w.s,
                merge,
                deploys,
                step,
            )
            // Only a Sysdig binding, which is stored, names a rule it replaces.
            &&& !merge.stored ==> w.s.bound_replaces is None
        },
        Step::Named { merged_now, fate } => {
            &&& w.s.bound is Some
            &&& named_slot(w.s, w.s.shard, w.s.bound->0)
            &&& named_is(w.s, merged_now, fate)
        },
        Step::Retire { id, retired, answers, action, outcome, replaced_kept, elsewhere } => {
            let after = after_retire(w.s, id, retired, action, outcome, replaced_kept, elsewhere);
            &&& cleans(w.s, id, retired, answers, action)
            &&& retired.held is Binding ==> w.s.bound == Some(
                id,
            )
            // ASSUMED of `retire::plan` (held by its tests): it retires the
            // rule a forgotten entry replaces first, or leaves it out because
            // another rule holds it. A rule that replaces none comes before
            // the entry by `replaced_first`, and the entry waits for it by
            // `lemma_settled`. One handed over needs no such thing.
            &&& !handed(w.s.shard, id, retired.held, retired.sysdig, action) ==> forall|
                r: Seq<char>,
            | #[trigger]
                replaced_by(w.s, id, retired.held, r) ==> known(after, r) || is_gone(w.gone, r) || r
                    == id || elsewhere.contains(r)
        },
        Step::Records { bound, replaces, .. } => bound is None ==> replaces is None,
        Step::Binds { id, replaces, ended } => {
            // ASSUMED of the run (the connector's replacement): it ended the
            // rules it stops naming, the shard's former and what that one or
            // the record's binding of it replaced.
            forall|old: Seq<char>| #[trigger]
                known(w.s, old) && (shard_names(w.s, old) || w.s.bound_replaces == Some(old))
                    ==> known(after_bind(w.s, id, replaces), old) || is_gone(ended, old)
        },
        Step::Run { after, dropped, persists } => run_keeps(w.s, after, dropped, persists),
    }
}

pub open spec fn run(w: World, steps: Seq<Step>) -> World
    decreases steps.len(),
{
    if steps.len() == 0 {
        w
    } else {
        next(run(w, steps.drop_last()), steps.last())
    }
}

pub open spec fn all_can(w: World, steps: Seq<Step>) -> bool
    decreases steps.len(),
{
    steps.len() == 0 || (all_can(w, steps.drop_last()) && can(
        run(w, steps.drop_last()),
        steps.last(),
    ))
}

/// Every id known before is known after, or gone for a reason, and what was
/// gone stays recorded.
pub open spec fn conserved(before: World, after: World) -> bool {
    &&& forall|id: Seq<char>| #[trigger]
        known(before.s, id) ==> known(after.s, id) || is_gone(after.gone, id)
    &&& before.gone.subset_of(after.gone)
}

/// What one step may do to production's rule.
pub open spec fn production_kept(w: World, step: Step) -> bool {
    let after = next(w, step);
    match step {
        // A production run may do either.
        Step::Run { persists: true, .. } | Step::Binds { .. } => true,
        // The fold deletes nothing, and moves the shard only to the rule the
        // merged record binds, which production deploys.
        Step::Fold { merge, deploys, .. } => {
            &&& after.s.shard != w.s.shard ==> after.s.shard == w.s.bound && may_take(
                w.s,
                merge,
                deploys,
            )
            &&& forall|id: Seq<char>| #[trigger]
                after.gone.contains((id, Why::Deleted)) ==> w.gone.contains((id, Why::Deleted))
        },
        Step::Named { merged_now, .. } => {
            &&& after.s.shard != w.s.shard ==> after.s.shard == w.s.bound && (w.s.shard is None
                || merged_now)
            &&& after.gone == w.gone
        },
        // A pull request's run and the cleanup do neither.
        _ => {
            &&& after.s.shard == w.s.shard
            &&& after.s.shard_replaces == w.s.shard_replaces
            &&& forall|id: Seq<char>| #[trigger]
                after.gone.contains((id, Why::Deleted)) && !w.gone.contains((id, Why::Deleted))
                    ==> !shard_names(w.s, id)
        },
    }
}

proof fn lemma_ended(w: World, ended: ISet<(Seq<char>, Why)>, after: World)
    requires
        after.gone == w.gone.union(no_more(ended, after.s)),
        forall|id: Seq<char>| #[trigger]
            known(w.s, id) ==> known(after.s, id) || is_gone(ended, id),
    ensures
        conserved(w, after),
{
    assert forall|id: Seq<char>| #[trigger] known(w.s, id) implies known(after.s, id) || is_gone(
        after.gone,
        id,
    ) by {
        if !known(after.s, id) {
            let y = choose|y: Why| #[trigger] ended.contains((id, y));
            assert(after.gone.contains((id, y)));
        }
    }
}

/// A binding or a replaced rule handed to the cleanup's list takes no name out
/// of the record, but of a rule another one holds.
proof fn lemma_handed(
    s: GSlot,
    id: Seq<char>,
    held: Held,
    elsewhere: ISet<Seq<char>>,
    after: GSlot,
    r: Seq<char>,
)
    requires
        known(s, r),
        after.shard == s.shard,
        after.shard_replaces == s.shard_replaces,
        after.displaced == s.displaced,
        after.duplicates == with_entry(s.duplicates, bare(id)) + pending(s, id, held, elsewhere),
        held is Binding ==> s.bound == Some(id),
        !(held is Binding) ==> after.bound == s.bound && after.bound_replaces == s.bound_replaces,
    ensures
        known(after, r) || (elsewhere.contains(r) && replaced_by(s, id, held, r)),
{
    let listed = with_entry(s.duplicates, bare(id));
    if section_names(s.duplicates, r) || r == id {
        lemma_with(s.duplicates, bare(id), r);
        let e = choose|e: GEntry| #[trigger]
            listed.contains(e) && (e.id == r || e.replaces == Some(r));
        assert(after.duplicates.contains(e));
    } else if !known(after, r) {
        assert(held is Binding && s.bound_replaces == Some(r));
        if lists_g(s.displaced, r) {
            assert(section_names(s.displaced, r));
        } else if lists_g(s.duplicates, r) {
            assert(section_names(s.duplicates, r));
        } else if !elsewhere.contains(r) {
            assert(after.duplicates.contains(bare(r)));
        }
    }
}

proof fn step_is_safe(w: World, step: Step)
    requires
        wf(w.s),
        can(w, step),
    ensures
        wf(next(w, step).s),
        conserved(w, next(w, step)),
        production_kept(w, step),
{
    let after = next(w, step);
    match step {
        Step::Fold { step, .. } => {
            if step.fate is Dropped {
                assert(after.gone.contains((w.s.bound->0, Why::Productions)));
            }
        },
        Step::Named { .. } => {},
        Step::Retire { id, retired, action, outcome, elsewhere, .. } => {
            assert forall|r: Seq<char>| #[trigger] known(w.s, r) implies known(after.s, r)
                || is_gone(after.gone, r) by {
                if handed(w.s.shard, id, retired.held, retired.sysdig, action) {
                    lemma_handed(w.s, id, retired.held, elsewhere, after.s, r);
                    if !known(after.s, r) {
                        assert(after.gone.contains((r, Why::Elsewhere)));
                    }
                } else if r == id {
                    if !known(after.s, id) {
                        assert(after.gone.contains((id, why(action, outcome))));
                    }
                } else if !known(after.s, r) {
                    assert(replaced_by(w.s, id, retired.held, r)) by {
                        if section_names(w.s.displaced, r) {
                            let e = choose|e: GEntry| #[trigger]
                                w.s.displaced.contains(e) && (e.id == r || e.replaces == Some(r));
                            assert(after.s.displaced.contains(e) || e.id == id);
                            assert(e == GEntry { id: e.id, replaces: e.replaces });
                        }
                        if section_names(w.s.duplicates, r) {
                            let e = choose|e: GEntry| #[trigger]
                                w.s.duplicates.contains(e) && (e.id == r || e.replaces == Some(r));
                            assert(after.s.duplicates.contains(e) || e.id == id);
                            assert(e == GEntry { id: e.id, replaces: e.replaces });
                        }
                    }
                    if elsewhere.contains(r) {
                        assert(after.gone.contains((r, Why::Elsewhere)));
                    } else {
                        let y = choose|y: Why| #[trigger] w.gone.contains((r, y));
                        assert(after.gone.contains((r, y)));
                    }
                }
            }
        },
        Step::Records { bound, replaces, pending, ended } => {
            lemma_record(w.s, bound, replaces, pending, ended);
            lemma_ended(w, ended, after);
        },
        Step::Binds { id, replaces, ended } => {
            lemma_bind(w.s, id, replaces);
            lemma_ended(w, ended, after);
        },
        Step::Run { dropped, .. } => {
            assert forall|id: Seq<char>| #[trigger] known(w.s, id) implies known(after.s, id)
                || is_gone(after.gone, id) by {
                if !known(after.s, id) {
                    let y = choose|y: Why| #[trigger] dropped.contains((id, y));
                    assert(after.gone.contains((id, y)));
                }
            }
        },
    }
}

/// The cleanup's retirement of a Sysdig rule no shard binds, on a tenant that
/// takes no `RELEASE`, whose delete worked.
pub open spec fn deleted(id: Seq<char>, held: Held) -> Step {
    Step::Retire {
        id,
        retired: Retired {
            held,
            sysdig: true,
            harfanglab: false,
            derived: false,
            same_rule: false,
            named: true,
        },
        answers: Answers { owned: Some(false), release: Some(false), tip: None },
        action: Action::Delete,
        outcome: Some(Outcome::Deleted),
        replaced_kept: false,
        elsewhere: ISet::empty(),
    }
}

/// `any_history` speaks of the plainest cleanup there is: a closed change that
/// renamed a rule has both copies deleted, the replaced one first, and the
/// record then names neither.
pub proof fn a_closed_rename_can_be_cleaned_up(new: Seq<char>, old: Seq<char>)
    requires
        new != old,
    ensures
        ({
            let w = World {
                s: GSlot {
                    shard: None,
                    shard_replaces: None,
                    bound: Some(new),
                    bound_replaces: Some(old),
                    displaced: ISet::empty(),
                    duplicates: ISet::empty(),
                },
                gone: ISet::empty(),
            };
            let steps = seq![deleted(old, Held::Replaced), deleted(new, Held::Binding)];
            let end = run(w, steps);
            &&& wf(w.s)
            &&& all_can(w, steps)
            &&& !known(end.s, new) && !known(end.s, old)
            &&& end.gone.contains((new, Why::Deleted)) && end.gone.contains((old, Why::Deleted))
        }),
{
    let w = World {
        s: GSlot {
            shard: None,
            shard_replaces: None,
            bound: Some(new),
            bound_replaces: Some(old),
            displaced: ISet::empty(),
            duplicates: ISet::empty(),
        },
        gone: ISet::empty(),
    };
    let (first, second) = (deleted(old, Held::Replaced), deleted(new, Held::Binding));
    let steps = seq![first, second];
    assert(steps.drop_last() =~= seq![first]);
    assert(seq![first].drop_last() =~= Seq::<Step>::empty());
    reveal_with_fuel(run, 3);
    reveal_with_fuel(all_can, 3);
    let mid = next(w, first);
    assert(mid.gone.contains((old, Why::Deleted)));
    assert(can(w, first));
    assert(can(mid, second));
}

/// However many runs, merges and closes, of however many changes, in whatever
/// order: every id known after any of them is known at the end, or gone for
/// one of the four reasons, given by the step that ended it; and no step but a production run's deletes
/// production's rule or moves the shard, but for the fold, to the rule the
/// merged record binds and production deploys.
pub proof fn any_history(w: World, steps: Seq<Step>, at: int)
    requires
        wf(w.s),
        all_can(w, steps),
        0 <= at <= steps.len(),
    ensures
        wf(run(w, steps).s),
        conserved(run(w, steps.take(at)), run(w, steps)),
        at < steps.len() ==> production_kept(run(w, steps.take(at)), steps[at]),
    decreases steps.len(),
{
    if at == steps.len() {
        assert(steps.take(at) =~= steps);
        if at > 0 {
            any_history(w, steps.drop_last(), at - 1);
            step_is_safe(run(w, steps.drop_last()), steps.last());
        }
    } else {
        let before = steps.drop_last();
        any_history(w, before, at);
        assert(before.take(at) =~= steps.take(at));
        let (from, mid, end) = (run(w, steps.take(at)), run(w, before), run(w, steps));
        step_is_safe(mid, steps.last());
        if at == steps.len() - 1 {
            assert(steps.take(at) =~= before);
        }
        assert forall|id: Seq<char>| #[trigger] known(from.s, id) implies known(end.s, id)
            || is_gone(end.gone, id) by {
            if !known(mid.s, id) {
                let y = choose|y: Why| #[trigger] mid.gone.contains((id, y));
                assert(end.gone.contains((id, y)));
            }
        }
    }
}

} // verus!

#[cfg(test)]
#[path = "slot_tests.rs"]
mod tests;
