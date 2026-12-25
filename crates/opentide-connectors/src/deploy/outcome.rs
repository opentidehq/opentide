//! What a deploy of one rule came to (#2514): the one model every platform's
//! sender reads, in place of a `match` on the `Result` of
//! [`Deployer::deploy`](crate::connector::Deployer::deploy) each repeats.
//!
//! [`settle`] sorts the result into a [`RuleOutcome`]: the rule deployed (what
//! was applied, and the change that makes to deployment state), the tenant's
//! refusal to recreate it, the rule failed (with the change a partial deploy
//! left), the tenant failed, or the run was interrupted. The caller renders
//! the outcome (log lines, result row, exit code) and applies its
//! [`StateChange`]; it reads nothing else of the result.
//!
//! These types are internal to the command line and the tenant driver: they
//! are not re-exported through `opentide`, so they carry no stability
//! promise, and they are exhaustive on purpose (a sender that matches one
//! fails to build when a variant is added instead of dropping it).
//!
//! # Rendering rules the model fixes
//!
//! - A rule failure is one row: its [`failures`] (the first, then the
//!   rule's further ones), each as a code-prefixed text.
//! - An interrupt stops the run. Where a platform's sender renders it as its
//!   tenant failure today (Graylog's `*_tenant_deployment_failed`) and where as
//!   `interrupted` (Elastic) differs; unifying them is a snapshot-reviewed
//!   change of its own (#2514).
//! - A [`DeployError`] of `Rule` scope that carries a cancelled connector
//!   error is a rule failure, as the scope wins (`settle` checks it first).

use opentide_schema::platforms::{ExternalId, Platform, PlatformId};

#[cfg(verus_keep_ghost)]
use opentide_spec::std_specs::trimmed;
#[cfg(verus_keep_ghost)]
use opentide_spec::{decimal, digit_value, is_digit};
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

use crate::connector::{DeployError, DeployFailure, DeployOutcome, DeployScope, Operation};
#[cfg(verus_keep_ghost)]
use crate::connector::{
    RULE_KEPT, RULE_UNCHANGED, events_of, found_gone, operation_of, raised, waiting,
};

/// The id a platform gives a rule, in the type deployment state keeps it in.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RemoteId {
    /// A text (a UUID, a Graylog definition id, an Exabeam rule id).
    Text(String),
    /// A number (a SentinelOne rule id, a Sysdig rule id).
    Int(i64),
}

/// The type of the id a platform's deployment state keeps for a rule.
#[verus_verify]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum IdKind {
    /// Nothing: the platform addresses a rule by its UUID (Sentinel,
    /// Defender, Splunk, Carbon Black Cloud, HarfangLab) or by its own id
    /// without recording one (Elastic).
    Nothing,
    /// The id as text.
    Text,
    /// The id as a number; one that is not a number is the sender's error.
    Number,
    /// The id as a number when it is one, otherwise as text. No built-in
    /// platform's state schema keeps this since `keeps` reads the schema
    /// (#3174); the proved table still names it.
    NumberOrText,
}

/// What a platform's deployment state keeps for a rule, and what an answer
/// without an id means there.
#[verus_verify]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Keeps {
    /// The type of the id, or nothing.
    pub id: IdKind,
    /// A deploy that is not a create and answers without an id says the rule
    /// is gone from the tenant (a Graylog definition lost, a Sysdig rule
    /// deleted under it): forget its id. Where it is `false`, such an answer
    /// leaves the state as it is (CrowdStrike, SentinelOne, platform plugins).
    pub gone_without_id: bool,
}

/// `text` read as a decimal id (`decimal_id`): `None` for a sign (`+42`,
/// `-5`, which `str::parse::<i64>` takes), a blank, any other byte, an empty
/// text or a value past `i64::MAX` (#2940, the trap of #2592).
#[expect(
    clippy::len_zero,
    clippy::manual_range_contains,
    clippy::cast_lossless,
    reason = "Verus reasons about `len`, comparisons and `as`, not `is_empty`, `RangeInclusive::contains` or `From`"
)]
#[verus_spec(r =>
    ensures
        r is Some <==> decimal_id(text@),
        r is Some ==> r->Some_0 == decimal(text@),
)]
pub fn parse_decimal(text: &[u8]) -> Option<i64> {
    if text.len() == 0 {
        return None;
    }
    let mut acc: i64 = 0;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= text@.len(),
            all_digits(text@.take(i as int)),
            acc as int == decimal(text@.take(i as int)),
            0 <= acc,
        decreases text@.len() - i,
    ))]
    while i < text.len() {
        let b = text[i];
        if b < 48 || b > 57 {
            proof! {
                assert(!is_digit(text@[i as int]));
            }
            return None;
        }
        let d = (b - 48) as i64;
        proof! {
            assert(text@.take(i as int + 1).drop_last() =~= text@.take(i as int));
            assert(all_digits(text@.take(i as int + 1))) by {
                assert forall|k: int| 0 <= k < i as int + 1 implies is_digit(
                    #[trigger] text@.take(i as int + 1)[k],
                ) by {
                    if k < i {
                        assert(text@.take(i as int + 1)[k] == text@.take(i as int)[k]);
                    }
                }
            }
        }
        if acc > (i64::MAX - d) / 10 {
            proof! {
                assert(acc * 10 + d > i64::MAX) by (nonlinear_arith)
                    requires
                        acc > (i64::MAX - d) / 10,
                        0 <= d <= 9,
                ;
                if all_digits(text@) {
                    lemma_decimal_grows(text@, i as int + 1, text@.len() as int);
                    assert(text@.take(text@.len() as int) =~= text@);
                }
            }
            return None;
        }
        proof! {
            assert(acc * 10 + d <= i64::MAX) by (nonlinear_arith)
                requires
                    acc <= (i64::MAX - d) / 10,
                    0 <= d <= 9,
            ;
        }
        acc = acc * 10 + d;
        i += 1;
    }
    proof! {
        assert(text@.take(text@.len() as int) =~= text@);
    }
    Some(acc)
}

/// What a settled deploy does to the id deployment state holds, before the
/// id's text is attached ([`StateChange`]).
#[verus_verify]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Decision {
    /// No write.
    Nothing,
    /// Forget the id.
    Forget,
    /// The id the state holds still names the rule.
    Keep,
    /// Record the id as text.
    RecordText,
    /// Record the id as this number.
    RecordInt(i64),
    /// A create answered without a usable id.
    NoId,
    /// The id is not a number, for a platform that keeps numbers.
    NotANumber,
}

/// What a deploy reported, as the decision reads it.
#[verus_verify]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Did {
    /// A create.
    Create,
    /// A delete.
    Delete,
    /// An update or a disable.
    Other,
}

/// What the connector said a deploy did to the stored id (#2939), as the
/// decision reads it: [`IdChange`], or `Answer` for a deploy that says
/// nothing but its answered id (a plugin's, another platform's, a
/// partial's).
#[verus_verify]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Said {
    /// Only the id the deploy answered.
    Answer,
    /// The stored id still names the rule.
    Keep,
    /// The tenant gave the rule the id `remote` holds.
    Record,
    /// The rule is gone: forget its id.
    Forget,
    /// Production's rule was kept, whatever was asked of it
    /// (`DeployOutcome::kept`, #4725): its id is not forgotten.
    Kept,
}

/// The decision table (#2940), for a deploy that succeeded or, with
/// `partial`, one that failed after doing `remote`: `remote` the id it
/// answered, `stored` the id the state holds, `rule_missing` whether a
/// partial says the tenant lost the rule.
///
/// Proved:
/// - a platform that keeps no id is never written to;
/// - an id is recorded only when the deploy answered one (not blank) other
///   than the stored id; as a number only on a platform that keeps numbers,
///   and then exactly its decimal value; as text never on a platform that
///   keeps only numbers;
/// - an id is forgotten only on a delete, on a non-create answered without
///   an id where the platform reads that as gone, or on a partial that says
///   the rule is missing;
/// - `NoId` only for a create answered without an id, a connector's
///   `Record` of a blank id, or its `Keep` or `Forget` on a create (nothing
///   is stored to keep or forget); `NotANumber` only on a platform that keeps
///   numbers, for an id that is not a decimal id;
/// - what a by-id connector said is followed (#2939): its `Forget` forgets
///   (on a create, where nothing is stored, `NoId`), its `Record` is never a
///   forget;
/// - an id is recorded (or refused as `NotANumber`) exactly when the answer
///   says so: a partial that did not lose the rule, or anything but a delete
///   whose connector said `Record` or nothing but its answer, with a new id;
/// - `Keep` exactly for a rule kept for production (a delete's included), a
///   connector's `Keep` on anything but a create, the stored id answered
///   again by anything but a delete or a partial, and a non-create answered without an id where the platform does
///   not read that as gone; `Nothing` exactly on a platform that keeps no id
///   and for a partial with no new id;
/// - and nothing it should write is dropped: any other delete always forgets, a
///   partial that says the rule is missing always forgets, a create answered
///   without an id is always `NoId`, and so are a connector's `Record` of a
///   blank id and its `Keep` on a create, and a non-create answered without
///   an id where the platform reads that as gone always forgets.
#[verus_spec(r =>
    ensures
        keeps.id == IdKind::Nothing ==> r == Decision::Nothing,
        r matches Decision::RecordInt(n) ==> answered(remote) && !same_id(remote, stored) && (
        keeps.id == IdKind::Number || keeps.id == IdKind::NumberOrText) && decimal_id(
            remote->Some_0.spec_bytes(),
        ) && n == decimal(remote->Some_0.spec_bytes()),
        r == Decision::RecordText ==> answered(remote) && !same_id(remote, stored) && (keeps.id
            == IdKind::Text || (keeps.id == IdKind::NumberOrText && !decimal_id(
            remote->Some_0.spec_bytes(),
        ))),
        r == Decision::Forget ==> (!partial && did == Did::Delete && said != Said::Kept) || (!partial && said
            == Said::Answer && !answered(remote) && did != Did::Create && keeps.gone_without_id)
            || (!partial && said == Said::Forget && did != Did::Create) || (partial
            && rule_missing),
        r == Decision::NoId ==> !partial && did != Did::Delete && ((!answered(remote) && (did
            == Did::Create || said == Said::Record)) || (did == Did::Create && (said == Said::Keep
            || said == Said::Forget))),
        !partial && said == Said::Record && did != Did::Delete ==> r != Decision::Forget,
        keeps.id != IdKind::Nothing && !partial && said == Said::Forget ==> (r == Decision::Forget
            || (did == Did::Create && r == Decision::NoId)),
        r == Decision::NotANumber ==> keeps.id == IdKind::Number && answered(remote) && !same_id(
            remote,
            stored,
        ) && !decimal_id(remote->Some_0.spec_bytes()),
        r == Decision::Nothing <==> keeps.id == IdKind::Nothing || (partial && !rule_missing && !(
        answered(remote) && !same_id(remote, stored))),
        r == Decision::Keep <==> keeps.id != IdKind::Nothing && !partial && (said == Said::Kept || (did
            != Did::Delete && ((said == Said::Keep && did != Did::Create) || ((said == Said::Answer
            || said == Said::Record) && answered(remote) && same_id(remote, stored)) || (said
            == Said::Answer && !answered(remote) && did != Did::Create && !keeps.gone_without_id)))),
        keeps.id != IdKind::Nothing && !partial && said == Said::Kept ==> r == Decision::Keep,
        keeps.id != IdKind::Nothing && !partial && did == Did::Delete && said != Said::Kept ==> r
            == Decision::Forget,
        keeps.id != IdKind::Nothing && partial && rule_missing ==> r == Decision::Forget,
        keeps.id != IdKind::Nothing && !partial && did == Did::Create && said == Said::Answer
            && !answered(remote) ==> r == Decision::NoId,
        keeps.id != IdKind::Nothing && !partial && did != Did::Create && said == Said::Answer
            && !answered(remote) && keeps.gone_without_id ==> r == Decision::Forget,
        keeps.id != IdKind::Nothing && !partial && did != Did::Delete && said == Said::Record
            && !answered(remote) ==> r == Decision::NoId,
        keeps.id != IdKind::Nothing && !partial && did == Did::Create && said == Said::Keep ==> r
            == Decision::NoId,
        (r is RecordInt || r == Decision::RecordText || r == Decision::NotANumber) <==> keeps.id
            != IdKind::Nothing && !(partial && rule_missing) && (partial || (did != Did::Delete && (
        said == Said::Answer || said == Said::Record))) && answered(remote) && !same_id(
            remote,
            stored,
        ),
)]
pub fn decide(
    keeps: Keeps,
    did: Did,
    said: Said,
    remote: Option<&str>,
    stored: Option<&str>,
    partial: bool,
    rule_missing: bool,
) -> Decision {
    if let IdKind::Nothing = keeps.id {
        return Decision::Nothing;
    }
    // The id answered, when it is one: not blank. (Not `Option::filter`:
    // the proof would need the closure's spec.)
    let blank = match remote {
        Some(text) => text.trim().is_empty(),
        None => false,
    };
    let id = if blank { None } else { remote };
    let same = match (id, stored) {
        (Some(a), Some(b)) => a == b,
        _ => false,
    };
    if partial {
        if rule_missing {
            return Decision::Forget;
        }
        return match id {
            Some(text) if !same => recorded(keeps.id, text.as_bytes()),
            _ => Decision::Nothing,
        };
    }
    if let Said::Kept = said {
        return Decision::Keep;
    }
    if let Did::Delete = did {
        return Decision::Forget;
    }
    match (said, did, id) {
        // A forget or a keep on a create has nothing to act on: loud.
        (Said::Forget | Said::Keep, Did::Create, _) => Decision::NoId,
        (Said::Forget, _, _) => Decision::Forget,
        (Said::Keep | Said::Kept, _, _) => Decision::Keep,
        // A `Record` of no id is a create that gave none, whatever the
        // operation (#2939): never a forget.
        (Said::Record | Said::Answer, Did::Create, None) | (Said::Record, _, None) => {
            Decision::NoId
        }
        (Said::Answer, _, None) => {
            if keeps.gone_without_id {
                Decision::Forget
            } else {
                Decision::Keep
            }
        }
        (_, _, Some(_)) if same => Decision::Keep,
        (_, _, Some(text)) => recorded(keeps.id, text.as_bytes()),
    }
}

/// An id other than the stored one, in the type `kind` keeps.
#[verus_spec(r =>
    requires
        kind != IdKind::Nothing,
    ensures
        r matches Decision::RecordInt(n) ==> (kind == IdKind::Number || kind
            == IdKind::NumberOrText) && decimal_id(id@) && n == decimal(id@),
        r == Decision::RecordText ==> kind == IdKind::Text || (kind == IdKind::NumberOrText
            && !decimal_id(id@)),
        r == Decision::NotANumber ==> kind == IdKind::Number && !decimal_id(id@),
        r == Decision::RecordText || r == Decision::NotANumber || r is RecordInt,
)]
fn recorded(kind: IdKind, id: &[u8]) -> Decision {
    match (kind, parse_decimal(id)) {
        (IdKind::Number, None) => Decision::NotANumber,
        (IdKind::Number | IdKind::NumberOrText, Some(number)) => Decision::RecordInt(number),
        _ => Decision::RecordText,
    }
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

/// Whether `done` says it wrote nothing: the tenant held the rule already, or
/// production's rule was kept.
pub open spec fn wrote_nothing(done: DeployOutcome) -> bool {
    raised(events_of(done), RULE_UNCHANGED@) || raised(events_of(done), RULE_KEPT@)
}

/// Whether `done` answers that it did `wanted`, and wrote.
pub open spec fn took(done: DeployOutcome, wanted: Operation) -> bool {
    operation_of(done) == wanted && !wrote_nothing(done)
}

/// Whether the vendor's own answer says there is no such rule: its `404`,
/// and not one for a route it does not have.
spec fn no_such_rule(failed: Failed) -> bool {
    failed.status == Some(404u16) && !failed.route_missing
}

/// Whether every byte of `s` is an ASCII digit.
pub open spec fn all_digits(s: Seq<u8>) -> bool {
    forall|i: int| 0 <= i < s.len() ==> is_digit(#[trigger] s[i])
}

/// Whether `s` is a decimal id an `i64` holds: one or more ASCII digits and
/// nothing else (no sign, no blank), at most `i64::MAX`.
pub open spec fn decimal_id(s: Seq<u8>) -> bool {
    s.len() > 0 && all_digits(s) && decimal(s) <= i64::MAX
}

/// Digits only: a longer prefix reads at least as much.
proof fn lemma_decimal_grows(s: Seq<u8>, i: int, j: int)
    requires
        all_digits(s),
        0 <= i <= j <= s.len(),
    ensures
        0 <= decimal(s.take(i)) <= decimal(s.take(j)),
    decreases j - i,
{
    if i < j {
        assert(s.take(j).drop_last() =~= s.take(j - 1));
        lemma_decimal_grows(s, i, j - 1);
        assert(is_digit(s[j - 1]));
    }
}

/// Whether `text` is blank: nothing but white space (`str::trim` leaves
/// nothing).
pub open spec fn blank(text: Seq<char>) -> bool {
    trimmed(text).len() == 0
}

/// Whether a deploy answered an id: some text that is not blank.
pub open spec fn answered(remote: Option<&str>) -> bool {
    remote is Some && !blank(remote->Some_0@)
}

/// Whether the id answered is the one the state holds.
pub open spec fn same_id(remote: Option<&str>, stored: Option<&str>) -> bool {
    remote is Some && stored is Some && remote->Some_0@ == stored->Some_0@
}

} // verus!

/// What the deployment state of *platform* keeps: the one table, so a sender
/// cannot record an id for a platform that keeps none, or in another type.
/// The id's type is the state schema's (`Platform::external_id`, which
/// `normalise_external_id` holds a record to), so the two cannot disagree
/// (#3174).
#[must_use]
pub const fn keeps(platform: PlatformId) -> Keeps {
    let id = match Platform::of(platform).external_id {
        ExternalId::None => IdKind::Nothing,
        ExternalId::Int => IdKind::Number,
        ExternalId::Text { .. } => IdKind::Text,
    };
    let gone_without_id = match platform {
        PlatformId::Graylog
        | PlatformId::Bitdefender
        | PlatformId::GoogleSecops
        | PlatformId::Exabeam
        | PlatformId::Datadog
        | PlatformId::Rapid7
        | PlatformId::Sysdig => true,
        PlatformId::Sentinel
        | PlatformId::MicrosoftDefender
        | PlatformId::Splunk
        | PlatformId::CarbonBlackCloud
        | PlatformId::Harfanglab
        | PlatformId::Elastic
        | PlatformId::Crowdstrike
        | PlatformId::SentinelOne => false,
    };
    Keeps {
        id,
        gone_without_id,
    }
}

/// What a deploy does to the id deployment state holds for the rule.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum StateChange {
    /// The platform keeps no ids, or the deploy leaves the state as it is.
    None,
    /// The rule is gone from the tenant: forget its id.
    Forget,
    /// The tenant gave the rule an id the state does not hold (a create, or a
    /// rule it created again): record it.
    Record(RemoteId),
    /// Nothing to change: the id the state holds still names the rule.
    Keep,
    /// A create answered without a usable id (none, or blank): the rule
    /// cannot be updated or deleted later. The sender's error, in its words.
    NoId,
    /// A create answered an id that is not a number, for a platform that keeps
    /// numbers.
    NotANumber(String),
    /// A pull or merge request run took back the rule the shard binds from a
    /// rule of its own the inflight id record binds (sysdig-1.1 1.28): its
    /// change leaves that binding's list, and the binding goes once no change
    /// is left. The shard is not written.
    Release,
}

/// What a by-id connector (Datadog, Bitdefender, Exabeam, Graylog, Sysdig,
/// Google SecOps) says a deploy did to the id deployment state holds for the
/// rule (#2939): the one enum they share, carried on the [`DeployOutcome`]
/// so that [`StateChange::of`] reads what was meant, not an id decoded back.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum IdChange {
    /// Nothing changes: the stored id still names the rule.
    Keep,
    /// Record the id the tenant gave the rule (`record_created`).
    Record(String),
    /// Forget the rule's id (`record_deleted`).
    Forget,
}

impl IdChange {
    /// The outcome's `remote_id` for this change, as an SDK or plugin reads
    /// it: the id recorded, the stored `rule_id` kept, none once forgotten.
    #[must_use]
    pub fn remote_id(&self, rule_id: &str) -> Option<String> {
        match self {
            Self::Keep => Some(rule_id.to_owned()),
            Self::Record(id) => Some(id.clone()),
            Self::Forget => None,
        }
    }
}

/// What a deploy applied to the rule, as data (not parsed back from event
/// names).
#[verus_verify]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Applied {
    /// The tenant did not have the rule; it does.
    Created,
    /// The tenant had the rule; it holds the new one.
    Updated,
    /// The tenant already held the rule as requested, or production's rule was
    /// kept: nothing was written.
    Unchanged,
    /// The rule is disabled on the tenant.
    Disabled,
    /// The rule is deleted from the tenant.
    Deleted,
    /// A deletion found the rule gone already, by the tenant's own "no such
    /// rule" ([`DeployOutcome::gone`]): nothing was deleted.
    Gone,
}

impl Applied {
    /// What *done* applied. A platform's `upsert` (Elastic, Sentinel,
    /// Defender: the plan does not know whether the tenant has the rule) is an
    /// update by its operation and reads as what the tenant did, from the
    /// event the deploy raised ([`created_or_updated`]): the hint the sender
    /// shows as the row's action.
    #[must_use]
    pub fn of(done: &DeployOutcome) -> Self {
        applied(done, created_or_updated(done))
    }
}

/// What *done*, a deploy that did not fail, applied: *hint* what its events
/// say an update did ([`created_or_updated`]).
///
/// Proved, for every outcome, from the operation it answers and its events:
/// - [`Applied::Unchanged`] exactly when it says the tenant held the rule
///   already or that production's rule was kept (`wrote_nothing`);
/// - [`Applied::Deleted`] exactly for a delete the vendor took (`took`, and
///   not found gone), [`Applied::Gone`] exactly for one that found the rule
///   gone (`found_gone`: never when it acted on an adopted rule, #4385): no
///   delete is reported that was not made, and none that was is dropped;
/// - a write that is not a delete is reported as what it was (`Created`,
///   `Updated`, `Disabled`).
#[verus_spec(r =>
    ensures
        r == Applied::Unchanged <==> wrote_nothing(*done),
        r == Applied::Deleted <==> took(*done, Operation::Delete) && !found_gone(events_of(*done)),
        r == Applied::Gone <==> took(*done, Operation::Delete) && found_gone(events_of(*done)),
        r == Applied::Disabled <==> took(*done, Operation::Disable),
        r == Applied::Created <==> took(*done, Operation::Create) || (took(
            *done,
            Operation::Update,
        ) && hint == Some(Applied::Created)),
        r == Applied::Updated <==> took(*done, Operation::Update) && hint != Some(
            Applied::Created,
        ),
)]
fn applied(done: &DeployOutcome, hint: Option<Applied>) -> Applied {
    if done.unchanged() || done.kept() {
        return Applied::Unchanged;
    }
    match (done.operation, hint) {
        (Operation::Delete, _) => {
            if done.gone() {
                Applied::Gone
            } else {
                Applied::Deleted
            }
        }
        (Operation::Create, _) | (Operation::Update, Some(Applied::Created)) => Applied::Created,
        (Operation::Disable, _) => Applied::Disabled,
        (Operation::Update, _) => Applied::Updated,
    }
}

/// Why a deploy that did not fail wrote nothing on the tenant, so its row is
/// `skipped`, never deployed, disabled or deleted.
#[verus_verify]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Unwritten {
    /// A deletion found the rule gone already ([`Applied::Gone`]).
    Gone,
    /// The rule waits for another open change ([`DeployOutcome::waits`]).
    Waits,
    /// The run kept the rule deployment state binds (row 3c, #4549).
    Kept,
}

/// Why the row of *done*, a deploy that did not fail, is `skipped`:
/// *applied* what it applied ([`Applied::of`]). `None`: the row is what was
/// applied.
///
/// Proved: `None` exactly when the rule was not gone and the deploy neither
/// waits nor kept the rule. So a kept disable is never counted as disabled
/// (#4591), and a write is never reported as skipped.
#[must_use]
#[verus_spec(r =>
    ensures
        r is None <==> applied != Applied::Gone && !waiting(*done) && !raised(
            events_of(*done),
            RULE_KEPT@,
        ),
        r == Some(Unwritten::Kept) <==> raised(events_of(*done), RULE_KEPT@),
        r == Some(Unwritten::Waits) <==> waiting(*done) && !raised(events_of(*done), RULE_KEPT@),
)]
pub fn unwritten(applied: Applied, done: &DeployOutcome) -> Option<Unwritten> {
    if done.kept() {
        Some(Unwritten::Kept)
    } else if done.waits().is_some() {
        Some(Unwritten::Waits)
    } else if let Applied::Gone = applied {
        Some(Unwritten::Gone)
    } else {
        None
    }
}

/// What an `upsert` did, from its events: a create after the tenant did not
/// have the rule (Kibana's `elastic_rule_created`, ARM's, Graph's, and a
/// Datadog or Sysdig update that created its lost rule again), or an update (an
/// Elastic rule created again); `None` when it raised none. Sysdig raises its
/// created event for a replacement too (a rename, the old rule still on the
/// tenant), so it says a create only beside `sysdig_rule_recreated`.
pub fn created_or_updated(done: &DeployOutcome) -> Option<Applied> {
    use crate::{microsoft_defender, sentinel};
    done.events
        .iter()
        .find_map(|event| match event.name.as_str() {
            "elastic_rule_created" => Some(Applied::Created),
            "elastic_rule_updated" | "elastic_rule_recreated" => Some(Applied::Updated),
            sentinel::RULE_CREATED | microsoft_defender::RULE_CREATED => Some(Applied::Created),
            sentinel::RULE_UPDATED | microsoft_defender::RULE_UPDATED => Some(Applied::Updated),
            // An update whose rule the tenant had lost, created again: the
            // created rule's event, which a recreate raises after its
            // `datadog_rule_recreated` (#3415) or `sysdig_rule_recreated`
            // (#3455) warning.
            crate::datadog::RULE_CREATED => Some(Applied::Created),
            crate::sysdig::RULE_CREATED
                if done
                    .warnings
                    .iter()
                    .any(|warning| warning.code == crate::sysdig::RULE_RECREATED) =>
            {
                Some(Applied::Created)
            }
            _ => None,
        })
}

/// What a sender knows of a rule before it deploys it, and settles with.
#[derive(Clone, Copy, Debug)]
pub struct Plan<'a> {
    /// The id the state held for the rule.
    pub stored: Option<&'a str>,
    /// What the platform's state keeps ([`keeps`]).
    pub keeps: Keeps,
    /// The refusal the request carries (`refusing_recreate`): a failure of
    /// this code is [`RuleOutcome::Refused`].
    pub refusal: Option<&'a DeployFailure>,
    /// A deletion the tenant answered `404` to is [`RuleOutcome::Absent`], not
    /// a failure (Defender: a rule deployed under the bare uuid by an earlier
    /// opentide may still run there, #1886).
    pub absent_on_not_found: bool,
}

impl StateChange {
    /// The change *done* makes under *plan*: a delete forgets; with an id
    /// other than the stored one the id is recorded in the type the platform
    /// keeps; a create without a usable id is [`StateChange::NoId`]; any
    /// other deploy without one leaves the state as it is.
    #[must_use]
    pub fn of(done: &DeployOutcome, plan: &Plan<'_>) -> Self {
        let did = match done.operation {
            Operation::Create => Did::Create,
            Operation::Delete => Did::Delete,
            Operation::Update | Operation::Disable => Did::Other,
        };
        Self::decided(done, plan, did, false, false)
    }

    /// The change [`decide`] makes of *done*'s id under *plan*.
    fn decided(
        done: &DeployOutcome,
        plan: &Plan<'_>,
        did: Did,
        partial: bool,
        rule_missing: bool,
    ) -> Self {
        // What a by-id connector said it did (#2939), else its `remote_id`
        // (a plugin's, another platform's, a partial's).
        if done.released && !partial {
            return Self::Release;
        }
        let (said, id) = match done.id_change.as_ref().filter(|_| !partial) {
            // A Sysdig rule another open change also lists, left as it is with
            // its binding (sysdig-1.1 1.29).
            Some(IdChange::Keep) if done.waits().is_some() => return Self::None,
            Some(IdChange::Keep) if done.kept() => (Said::Kept, None),
            Some(IdChange::Keep) => (Said::Keep, None),
            Some(IdChange::Record(id)) => (Said::Record, Some(id.as_str())),
            Some(IdChange::Forget) => (Said::Forget, None),
            None => (Said::Answer, done.remote_id.as_deref()),
        };
        let decision = decide(
            plan.keeps,
            did,
            said,
            id,
            plan.stored,
            partial,
            rule_missing,
        );
        let text = || id.unwrap_or_default().to_owned();
        match decision {
            Decision::Nothing => Self::None,
            Decision::Forget => Self::Forget,
            Decision::Keep => Self::Keep,
            Decision::RecordText => Self::Record(RemoteId::Text(text())),
            Decision::RecordInt(number) => Self::Record(RemoteId::Int(number)),
            Decision::NoId => Self::NoId,
            Decision::NotANumber => Self::NotANumber(text()),
        }
    }

    /// The change a deploy that *failed* leaves, from what it did before
    /// ([`DeployError::partial`]): an id the tenant gave the rule is recorded
    /// (a Sysdig rule created, then refused its runtime policies); a rule to
    /// retire that the tenant had lost is forgotten (Google SecOps's
    /// `RULE_MISSING` warning, raised before the failure that followed it), and
    /// so is a CrowdStrike rule deleted to be created again whose create
    /// failed (`RULE_DELETED`, #3580), and so is a rule to disable whose
    /// recorded rule is gone and that no rule carries the marker of
    /// ([`crate::deploy::adopt::MISSING`], #4228); a partial without any of
    /// them says nothing about the rule, so the state stays as it is.
    #[must_use]
    pub fn of_partial(partial: &DeployOutcome, plan: &Plan<'_>) -> Self {
        let rule_missing = partial.warnings.iter().any(|warning| {
            matches!(
                warning.code.as_str(),
                crate::google_secops::deploy::RULE_MISSING
                    | crate::crowdstrike::RULE_DELETED
                    | crate::deploy::adopt::MISSING
            )
        });
        Self::decided(partial, plan, Did::Other, true, rule_missing)
    }
}

/// How one rule's deploy ended.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug)]
pub enum RuleOutcome {
    /// The tenant took the rule.
    Done {
        /// What the deploy did, with its warnings and events.
        done: DeployOutcome,
        /// What it applied.
        applied: Applied,
        /// The change to the id the state holds.
        state: StateChange,
    },
    /// The tenant refused to recreate the rule ([`Plan::refusal`]): the rule
    /// fails with the refusal's code, whatever else the deploy raised.
    Refused {
        /// The failure, the refusal's code first.
        error: DeployError,
        /// The change a partial deploy left.
        state: StateChange,
    },
    /// The rule failed; the tenant's other rules can still deploy.
    RuleFailed {
        /// The failure and the rule's further ones ([`failures`]).
        error: DeployError,
        /// The change a partial deploy left ([`StateChange::None`] or
        /// [`StateChange::Keep`] when it did nothing the state holds).
        state: StateChange,
    },
    /// A deletion found no rule on the tenant ([`Plan::absent_on_not_found`]):
    /// nothing was deleted, and nothing failed.
    Absent(DeployError),
    /// The tenant cannot take any rule: its other rules are not attempted.
    TenantFailed {
        /// The tenant's failure.
        error: DeployError,
        /// The change a partial deploy left (#3484): the id of a rule the
        /// tenant created before it failed is recorded, so the next deploy
        /// updates that rule instead of creating another.
        state: StateChange,
    },
    /// The run was interrupted (Ctrl-C, a cancelled MCP call).
    Interrupted {
        /// The interruption.
        error: DeployError,
        /// The change a partial deploy left, as for
        /// [`RuleOutcome::TenantFailed`].
        state: StateChange,
    },
}

impl RuleOutcome {
    /// The change this outcome makes to deployment state.
    #[must_use]
    pub const fn state(&self) -> &StateChange {
        const NONE: StateChange = StateChange::None;
        match self {
            Self::Done { state, .. }
            | Self::Refused { state, .. }
            | Self::RuleFailed { state, .. }
            | Self::TenantFailed { state, .. }
            | Self::Interrupted { state, .. } => state,
            Self::Absent(_) => &NONE,
        }
    }
}

/// A rule's failures in order: the first, then its further ones.
pub fn failures(error: &DeployError) -> impl Iterator<Item = &DeployFailure> {
    std::iter::once(&error.failure).chain(&error.more)
}

/// A deploy's failure, as [`failed_as`] reads it.
#[verus_verify]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Failed {
    /// The HTTP status the vendor answered with, when it answered.
    status: Option<u16>,
    /// The vendor has no such route (`ROUTE_NOT_FOUND`): its `404` says
    /// nothing of the rule.
    route_missing: bool,
    /// The failure is the refusal the request carried ([`Plan::refusal`]).
    refused: bool,
    /// The run was interrupted.
    interrupted: bool,
    /// What the failure stops.
    scope: DeployScope,
}

impl Failed {
    /// *error* as [`failed_as`] reads it, *refusal* the one the request carried.
    fn of(error: &DeployError, refusal: Option<&DeployFailure>) -> Self {
        Self {
            status: error.failure.status,
            route_missing: error.failure.code == crate::microsoft_defender::ROUTE_NOT_FOUND,
            refused: refusal.is_some_and(|refusal| refusal.code == error.failure.code),
            interrupted: error.is_interrupted(),
            scope: error.scope,
        }
    }
}

/// Whether a deploy that failed found no such rule, where that is no failure:
/// *absent_on_not_found* whether a `404` for the rule says there is nothing to
/// delete ([`Plan::absent_on_not_found`]).
#[verus_spec(r =>
    ensures
        r <==> absent_on_not_found && no_such_rule(failed),
)]
fn absent(failed: Failed, absent_on_not_found: bool) -> bool {
    let not_found = match failed.status {
        Some(status) => status == 404,
        None => false,
    };
    absent_on_not_found && not_found && !failed.route_missing
}

/// How a deploy that failed ended: *failed* what it says of *error*, *state*
/// the change it left.
///
/// Proved, for every failure: it is never [`RuleOutcome::Done`];
/// [`RuleOutcome::Absent`], the one ending that is no failure, exactly when
/// the caller allows it and the vendor's own answer says there is no such rule
/// (`no_such_rule`); every other failure is one, the rule's exactly when its
/// scope is the rule (the refusal's exactly when it is that) and the tenant's
/// otherwise (the interrupt's exactly when it is one); and each carries the
/// error and the state change it was given.
#[verus_spec(r =>
    ensures
        r == (if absent_on_not_found && no_such_rule(failed) {
            RuleOutcome::Absent(error)
        } else if failed.scope == DeployScope::Rule && failed.refused {
            RuleOutcome::Refused { error, state }
        } else if failed.scope == DeployScope::Rule {
            RuleOutcome::RuleFailed { error, state }
        } else if failed.interrupted {
            RuleOutcome::Interrupted { error, state }
        } else {
            RuleOutcome::TenantFailed { error, state }
        }),
)]
fn failed_as(
    failed: Failed,
    absent_on_not_found: bool,
    error: DeployError,
    state: StateChange,
) -> RuleOutcome {
    if absent(failed, absent_on_not_found) {
        return RuleOutcome::Absent(error);
    }
    match failed.scope {
        DeployScope::Rule if failed.refused => RuleOutcome::Refused { error, state },
        DeployScope::Rule => RuleOutcome::RuleFailed { error, state },
        DeployScope::Tenant if failed.interrupted => RuleOutcome::Interrupted { error, state },
        DeployScope::Tenant => RuleOutcome::TenantFailed { error, state },
    }
}

/// Sorts a deploy's result into its [`RuleOutcome`] under *plan*.
#[must_use]
pub fn settle(deployed: Result<DeployOutcome, DeployError>, plan: &Plan<'_>) -> RuleOutcome {
    let error = match deployed {
        Ok(done) => {
            return RuleOutcome::Done {
                applied: Applied::of(&done),
                state: StateChange::of(&done, plan),
                done,
            };
        }
        Err(error) => error,
    };
    let state = partial_state(&error, plan);
    failed_as(
        Failed::of(&error, plan.refusal),
        plan.absent_on_not_found,
        error,
        state,
    )
}

/// The change *error*'s partial deploy leaves ([`StateChange::of_partial`]),
/// whatever the failure's scope: a rule the tenant created before failing is
/// recorded (#3484).
fn partial_state(error: &DeployError, plan: &Plan<'_>) -> StateChange {
    error
        .partial
        .as_deref()
        .map_or(StateChange::None, |partial| {
            StateChange::of_partial(partial, plan)
        })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ConnectorError;

    fn done(id: Option<&str>, operation: Operation) -> DeployOutcome {
        DeployOutcome::new(id.map(str::to_owned), operation)
    }

    fn kept(id: IdKind) -> Keeps {
        Keeps {
            id,
            gone_without_id: false,
        }
    }

    fn plan(stored: Option<&str>, keeps: Keeps) -> Plan<'_> {
        Plan {
            stored,
            keeps,
            refusal: None,
            absent_on_not_found: false,
        }
    }

    fn change(id: Option<&str>, operation: Operation, stored: Option<&str>) -> StateChange {
        StateChange::of(&done(id, operation), &plan(stored, kept(IdKind::Text)))
    }

    #[test]
    fn a_delete_forgets_a_new_id_records_and_the_same_id_keeps() {
        assert_eq!(
            change(None, Operation::Delete, Some("a")),
            StateChange::Forget
        );
        // A delete forgets with no stored id too.
        assert_eq!(change(None, Operation::Delete, None), StateChange::Forget);
        assert_eq!(
            change(Some("b"), Operation::Create, None),
            StateChange::Record(RemoteId::Text("b".into()))
        );
        // A rule the tenant created again under a new id.
        assert_eq!(
            change(Some("b"), Operation::Update, Some("a")),
            StateChange::Record(RemoteId::Text("b".into()))
        );
        assert_eq!(
            change(Some("a"), Operation::Update, Some("a")),
            StateChange::Keep
        );
        assert_eq!(
            change(Some("a"), Operation::Disable, Some("a")),
            StateChange::Keep
        );
    }

    /// A delete that kept production's rule (#4725): nothing was written, so
    /// the row is `skipped`, never deleted, and the id is not forgotten.
    #[test]
    fn a_kept_delete_is_unchanged_keeps_its_id_and_skips_its_row() {
        use crate::connector::{DeployEvent, RULE_KEPT};
        let done = DeployOutcome::with_id_change(IdChange::Keep, "7", Operation::Delete)
            .with_events(vec![DeployEvent::new(RULE_KEPT)]);
        let plan = plan(Some("7"), kept(IdKind::Number));
        assert_eq!(StateChange::of(&done, &plan), StateChange::Keep);
        assert_eq!(Applied::of(&done), Applied::Unchanged);
        assert_eq!(unwritten(Applied::of(&done), &done), Some(Unwritten::Kept));
    }

    #[test]
    fn an_answer_without_an_id_is_an_error_for_a_create_and_no_change_otherwise() {
        assert_eq!(change(None, Operation::Create, None), StateChange::NoId);
        assert_eq!(
            change(Some("  "), Operation::Create, None),
            StateChange::NoId
        );
        assert_eq!(
            change(None, Operation::Update, Some("a")),
            StateChange::Keep
        );
        assert_eq!(
            change(Some(""), Operation::Disable, Some("a")),
            StateChange::Keep
        );
    }

    #[test]
    fn an_answer_without_an_id_forgets_where_the_platform_says_the_rule_is_gone() {
        let gone = Keeps {
            id: IdKind::Text,
            gone_without_id: true,
        };
        let of =
            |keeps, operation| StateChange::of(&done(None, operation), &plan(Some("a"), keeps));
        assert_eq!(of(gone, Operation::Disable), StateChange::Forget);
        assert_eq!(of(gone, Operation::Update), StateChange::Forget);
        assert_eq!(of(kept(IdKind::Text), Operation::Update), StateChange::Keep);
        // A create without an id is the sender's error either way.
        assert_eq!(of(gone, Operation::Create), StateChange::NoId);
    }

    #[test]
    fn the_id_is_recorded_in_the_type_the_platform_keeps() {
        let of = |id, keeps| {
            StateChange::of(&done(Some(id), Operation::Create), &plan(None, kept(keeps)))
        };
        assert_eq!(
            of("7", IdKind::Number),
            StateChange::Record(RemoteId::Int(7))
        );
        assert_eq!(of("x", IdKind::Number), StateChange::NotANumber("x".into()));
        assert_eq!(
            of("7", IdKind::NumberOrText),
            StateChange::Record(RemoteId::Int(7))
        );
        assert_eq!(
            of("x", IdKind::NumberOrText),
            StateChange::Record(RemoteId::Text("x".into()))
        );
        assert_eq!(
            of("7", IdKind::Text),
            StateChange::Record(RemoteId::Text("7".into()))
        );
        // A platform that keeps nothing changes nothing, whatever it answers.
        assert_eq!(of("7", IdKind::Nothing), StateChange::None);
        assert_eq!(
            StateChange::of(
                &done(None, Operation::Delete),
                &plan(Some("a"), kept(IdKind::Nothing))
            ),
            StateChange::None
        );
    }

    #[test]
    fn the_platforms_that_address_a_rule_by_uuid_keep_no_id() {
        assert_eq!(keeps(PlatformId::Sentinel).id, IdKind::Nothing);
        assert_eq!(keeps(PlatformId::SentinelOne).id, IdKind::Number);
        assert_eq!(keeps(PlatformId::Sysdig).id, IdKind::Number);
        assert_eq!(keeps(PlatformId::Graylog).id, IdKind::Text);
    }

    /// #3174: what the decision records for a platform is what its state
    /// schema keeps. A number only where the state takes it as a number, text
    /// only where it keeps text, nothing where it keeps none: Sysdig's state
    /// keeps numbers only, so a signed id there is `NotANumber`, not a text
    /// record the state write then refuses. Every record is handed to the
    /// state's own write check (`normalise_external_id`): it is accepted, or,
    /// for a platform whose ids have a pattern, refused for that pattern
    /// only; one id of each pattern's shape is among the ids, so each
    /// patterned platform has a record the state accepts.
    #[test]
    fn what_the_decision_records_is_what_the_state_schema_keeps() {
        use opentide_schema::platforms::external_id_kind;
        use opentide_workspace::state::shard::{self, normalise_external_id};
        let shaped = [
            "0123456789abcdef01234567",
            "cfc80c6b-f918-42ed-8d5c-9518c13586c1",
            "ru_cfc80c6b-f918-42ed-8d5c-9518c13586c1",
        ];
        for platform in PlatformId::ALL {
            let name = platform.as_str();
            let kind = external_id_kind(name);
            let mut accepted = false;
            for id in ["0", "42", "007", "+42", "-5", "x"].iter().chain(&shaped) {
                let change = StateChange::of(
                    &done(Some(id), Operation::Create),
                    &plan(None, keeps(platform)),
                );
                match &change {
                    StateChange::Record(RemoteId::Int(number)) => {
                        assert!(
                            normalise_external_id(name, &shard::ExternalId::Int(*number)).is_ok(),
                            "{name}: {id} recorded as a number the state refuses"
                        );
                        accepted = true;
                    }
                    StateChange::Record(RemoteId::Text(text)) => {
                        let ExternalId::Text { pattern } = &kind else {
                            panic!("{name}: {id} recorded as text, the state keeps {kind:?}");
                        };
                        match normalise_external_id(name, &shard::ExternalId::Text(text.clone())) {
                            Ok(_) => accepted = true,
                            Err(error) => {
                                let shape = pattern.as_ref().map(|pattern| pattern.shape);
                                assert!(
                                    error.code == "external_id_shape"
                                        && shape.is_some_and(|shape| {
                                            error.message.ends_with(&format!("is not {shape}"))
                                        }),
                                    "{name}: {id} recorded as text the state refuses: {error:?}"
                                );
                            }
                        }
                    }
                    StateChange::None => {
                        assert_eq!(kind, ExternalId::None, "{name}: {id}");
                        accepted = true;
                    }
                    StateChange::NotANumber(_) => {
                        assert_eq!(kind, ExternalId::Int, "{name}: {id}");
                    }
                    other => panic!("{name}: {id} gave {other:?}"),
                }
            }
            assert!(
                accepted,
                "{name}: no id it records is one the state accepts"
            );
        }
    }

    #[test]
    fn what_was_applied_comes_from_the_operation_and_the_unchanged_event() {
        assert_eq!(
            Applied::of(&done(Some("1"), Operation::Create)),
            Applied::Created
        );
        assert_eq!(
            Applied::of(&done(Some("1"), Operation::Update)),
            Applied::Updated
        );
        assert_eq!(
            Applied::of(&done(Some("1"), Operation::Disable)),
            Applied::Disabled
        );
        assert_eq!(
            Applied::of(&done(None, Operation::Delete)),
            Applied::Deleted
        );
        let unchanged = done(Some("1"), Operation::Update).with_events(vec![
            crate::connector::DeployEvent::new(crate::connector::RULE_UNCHANGED),
        ]);
        assert_eq!(Applied::of(&unchanged), Applied::Unchanged);
        // A delete the tenant answered with its own "no such rule": gone
        // already, which is neither a delete nor unchanged. Only a delete is.
        let gone = || {
            vec![crate::connector::DeployEvent::new(
                crate::connector::RULE_GONE,
            )]
        };
        assert_eq!(
            Applied::of(&done(None, Operation::Delete).with_events(gone())),
            Applied::Gone
        );
        assert_eq!(
            Applied::of(&done(Some("1"), Operation::Update).with_events(gone())),
            Applied::Updated
        );
        // A Datadog update that created its lost rule again (#3415).
        let recreated = done(Some("2"), Operation::Update).with_events(vec![
            crate::connector::DeployEvent::new(crate::datadog::RULE_CREATED),
        ]);
        assert_eq!(Applied::of(&recreated), Applied::Created);
        let updated = done(Some("1"), Operation::Update).with_events(vec![
            crate::connector::DeployEvent::new("datadog_rule_updated"),
        ]);
        assert_eq!(Applied::of(&updated), Applied::Updated);
        // A Sysdig update whose rule the console deleted, created again
        // (#3455): its new id is the `sysdig_rule_created` event, after the
        // `sysdig_rule_recreated` warning.
        let replaced = done(Some("2"), Operation::Update).with_events(vec![
            crate::connector::DeployEvent::new(crate::sysdig::RULE_CREATED)
                .with_field("rule_id", "2"),
        ]);
        let recreated = replaced
            .clone()
            .with_warnings(vec![crate::connector::DeployWarning::new(
                crate::sysdig::RULE_RECREATED,
                "gone",
            )]);
        assert_eq!(Applied::of(&recreated), Applied::Created);
        // Without it the rule was renamed: replaced, not lost.
        assert_eq!(Applied::of(&replaced), Applied::Updated);
        assert_eq!(
            Applied::of(&done(Some("1"), Operation::Update)),
            Applied::Updated
        );
        // An upsert reads as what the tenant did, from its events: a
        // Sentinel or Defender rule updated, a Sentinel rule created.
        for event in [
            crate::sentinel::RULE_UPDATED,
            crate::microsoft_defender::RULE_UPDATED,
        ] {
            let updated = done(Some("1"), Operation::Update)
                .with_events(vec![crate::connector::DeployEvent::new(event)]);
            assert_eq!(
                created_or_updated(&updated),
                Some(Applied::Updated),
                "{event}"
            );
        }
        let created = done(Some("1"), Operation::Update).with_events(vec![
            crate::connector::DeployEvent::new(crate::sentinel::RULE_CREATED),
        ]);
        assert_eq!(created_or_updated(&created), Some(Applied::Created));
        assert_eq!(
            created_or_updated(&done(Some("1"), Operation::Update)),
            None
        );
    }

    #[test]
    fn a_result_is_sorted_by_what_the_failure_stops() {
        let text = plan(None, kept(IdKind::Text));
        assert!(matches!(
            settle(Ok(done(Some("1"), Operation::Create)), &text),
            RuleOutcome::Done {
                applied: Applied::Created,
                state: StateChange::Record(_),
                ..
            }
        ));
        let rule = settle(Err(DeployError::rule(DeployFailure::new("c", "m"))), &text);
        assert!(matches!(
            rule,
            RuleOutcome::RuleFailed {
                state: StateChange::None,
                ..
            }
        ));
        let tenant = settle(
            Err(DeployError::tenant(DeployFailure::new("c", "m"))),
            &text,
        );
        assert!(matches!(tenant, RuleOutcome::TenantFailed { .. }));
    }

    /// #2939: a partial carries no `IdChange`, whatever its connector built
    /// it with: `with_partial` drops it once for every connector (Sysdig's
    /// and Google SecOps' partials kept a `Keep` or `Forget` in it).
    #[test]
    fn a_partial_carries_no_id_change() {
        for change in [
            IdChange::Keep,
            IdChange::Forget,
            IdChange::Record("17".to_owned()),
        ] {
            let done = DeployOutcome::with_id_change(change, "42", Operation::Update);
            let error = DeployError::rule(DeployFailure::new("c", "m")).with_partial(done);
            assert!(
                error
                    .partial
                    .as_deref()
                    .is_none_or(|partial| partial.id_change.is_none()),
                "{error:?}"
            );
        }
    }

    #[test]
    fn a_failure_without_an_id_leaves_the_state_alone() {
        let mut error = DeployError::rule(DeployFailure::new("c", "m"));
        error.partial = Some(Box::new(done(None, Operation::Update)));
        let gone = Keeps {
            id: IdKind::Text,
            gone_without_id: true,
        };
        let outcome = settle(Err(error), &plan(Some("a"), gone));
        assert!(matches!(
            outcome,
            RuleOutcome::RuleFailed {
                state: StateChange::None,
                ..
            }
        ));
    }

    #[test]
    fn a_rule_to_retire_that_the_tenant_lost_is_forgotten_though_the_deploy_failed() {
        // Google SecOps: the recorded rule is gone, then the archive failed.
        let mut error = DeployError::rule(DeployFailure::new("c", "m"));
        error.partial = Some(Box::new(done(None, Operation::Delete).with_warnings(vec![
            crate::connector::DeployWarning::new(
                crate::google_secops::deploy::RULE_MISSING,
                "gone",
            ),
        ])));
        let outcome = settle(Err(error), &plan(Some("a"), kept(IdKind::Text)));
        assert!(matches!(
            outcome,
            RuleOutcome::RuleFailed {
                state: StateChange::Forget,
                ..
            }
        ));
    }

    #[test]
    fn a_rule_that_failed_after_the_tenant_gave_it_an_id_keeps_the_id() {
        // Sysdig: created, then refused its runtime policies.
        let mut error = DeployError::rule(DeployFailure::new("policies_refused", "m"));
        error.partial = Some(Box::new(done(Some("12"), Operation::Create)));
        let outcome = settle(Err(error), &plan(None, kept(IdKind::NumberOrText)));
        assert!(matches!(
            outcome,
            RuleOutcome::RuleFailed {
                state: StateChange::Record(RemoteId::Int(12)),
                ..
            }
        ));
    }

    /// #3484: a tenant that fails after the rule was created (a token
    /// refused on the request after the create) keeps the id the create
    /// gave, as a rule failure does: otherwise the next deploy creates the
    /// rule again beside the one already there.
    #[test]
    fn a_tenant_that_failed_after_the_tenant_gave_the_rule_an_id_keeps_the_id() {
        let mut error = DeployError::tenant(DeployFailure::new("tenant_unauthorized", "m"));
        error.partial = Some(Box::new(done(Some("ru_1"), Operation::Create)));
        let outcome = settle(Err(error), &plan(None, kept(IdKind::Text)));
        assert!(
            matches!(outcome, RuleOutcome::TenantFailed { .. }),
            "{outcome:?}"
        );
        assert_eq!(
            outcome.state(),
            &StateChange::Record(RemoteId::Text("ru_1".into()))
        );
        // In the type the platform keeps.
        let mut error = DeployError::tenant(DeployFailure::new("tenant_unreachable", "m"));
        error.partial = Some(Box::new(done(Some("12"), Operation::Create)));
        let outcome = settle(Err(error), &plan(None, kept(IdKind::Number)));
        assert_eq!(outcome.state(), &StateChange::Record(RemoteId::Int(12)));
        // A run interrupted after the create keeps it too.
        let mut cancelled = DeployError::from(ConnectorError::Cancelled);
        cancelled.partial = Some(Box::new(done(Some("ru_2"), Operation::Create)));
        let outcome = settle(Err(cancelled), &plan(None, kept(IdKind::Text)));
        assert!(
            matches!(outcome, RuleOutcome::Interrupted { .. }),
            "{outcome:?}"
        );
        assert_eq!(
            outcome.state(),
            &StateChange::Record(RemoteId::Text("ru_2".into()))
        );
        // A tenant's failure with no partial, or one without an id, leaves
        // the state as it is.
        let bare = DeployError::tenant(DeployFailure::new("tenant_unauthorized", "m"));
        let outcome = settle(Err(bare), &plan(Some("a"), kept(IdKind::Text)));
        assert_eq!(outcome.state(), &StateChange::None);
        let mut idless = DeployError::tenant(DeployFailure::new("tenant_unauthorized", "m"));
        idless.partial = Some(Box::new(done(None, Operation::Update)));
        let outcome = settle(Err(idless), &plan(Some("a"), kept(IdKind::Text)));
        assert_eq!(outcome.state(), &StateChange::None);
    }

    #[test]
    fn the_refusal_to_recreate_is_a_refusal_when_the_failure_has_its_code() {
        let refusal = DeployFailure::new("refused", "no");
        let plan = Plan {
            stored: Some("a"),
            keeps: kept(IdKind::Text),
            refusal: Some(&refusal),
            absent_on_not_found: false,
        };
        let refused = settle(
            Err(DeployError::rule(DeployFailure::new("refused", "no"))),
            &plan,
        );
        assert!(matches!(refused, RuleOutcome::Refused { .. }));
        let other = settle(
            Err(DeployError::rule(DeployFailure::new("other", "x"))),
            &plan,
        );
        assert!(matches!(other, RuleOutcome::RuleFailed { .. }));
    }

    #[test]
    fn a_cancelled_deploy_is_an_interrupt_unless_the_failure_is_the_rules() {
        let text = plan(None, kept(IdKind::Text));
        let cancelled = DeployError::from(ConnectorError::Cancelled);
        assert!(matches!(
            settle(Err(cancelled), &text),
            RuleOutcome::Interrupted { .. }
        ));
        // The scope wins: a rule's failure that carries a cancelled error is
        // the rule's.
        let mut rule = DeployError::rule(DeployFailure::new("c", "m"));
        rule.connector = Some(Box::new(ConnectorError::Cancelled));
        assert!(matches!(
            settle(Err(rule), &text),
            RuleOutcome::RuleFailed { .. }
        ));
    }

    #[test]
    fn a_delete_answered_not_found_is_absent_only_where_the_plan_says_so() {
        let mut plan = plan(Some("a"), kept(IdKind::Nothing));
        let missing = || {
            let mut failure = DeployFailure::new("c", "m");
            failure.status = Some(404);
            Err(DeployError::rule(failure))
        };
        assert!(matches!(
            settle(missing(), &plan),
            RuleOutcome::RuleFailed { .. }
        ));
        plan.absent_on_not_found = true;
        assert!(matches!(settle(missing(), &plan), RuleOutcome::Absent(_)));
        // A `404` that is the route's is never the rule gone (#4435).
        let route = || {
            let mut failure = DeployFailure::new(crate::microsoft_defender::ROUTE_NOT_FOUND, "m");
            failure.status = Some(404);
            Err(DeployError::rule(failure))
        };
        assert!(matches!(
            settle(route(), &plan),
            RuleOutcome::RuleFailed { .. }
        ));
    }

    #[test]
    fn an_upsert_reads_as_what_the_tenant_did() {
        let event = |name: &str| {
            done(None, Operation::Update)
                .with_events(vec![crate::connector::DeployEvent::new(name)])
        };
        assert_eq!(
            Applied::of(&event("elastic_rule_created")),
            Applied::Created
        );
        assert_eq!(
            Applied::of(&event("elastic_rule_recreated")),
            Applied::Updated
        );
        assert_eq!(
            Applied::of(&event(crate::sentinel::RULE_CREATED)),
            Applied::Created
        );
        assert_eq!(Applied::of(&event("other")), Applied::Updated);
    }

    #[test]
    fn a_rules_failures_are_the_first_then_the_further_ones() {
        let error = DeployError::rule(DeployFailure::new("a", "1"))
            .with_more(vec![DeployFailure::new("b", "2")]);
        let codes: Vec<&str> = failures(&error).map(|failure| failure.code).collect();
        assert_eq!(codes, ["a", "b"]);
    }

    /// #2940: the id is read by the proved decimal parser, which takes
    /// digits only: `str::parse::<i64>` took a sign (`+42` recorded as `42`,
    /// the trap of #2592).
    #[test]
    fn a_numeric_id_is_digits_only_and_fits_an_i64() {
        let read = |text: &str| parse_decimal(text.as_bytes());
        assert_eq!(read("0"), Some(0));
        assert_eq!(read("007"), Some(7));
        assert_eq!(read("42"), Some(42));
        assert_eq!(read("9223372036854775807"), Some(i64::MAX));
        for refused in [
            "",
            "+42",
            "-5",
            " 42",
            "42 ",
            "4_2",
            "9223372036854775808",
            "99999999999999999999",
            "x",
            "٣",
        ] {
            assert_eq!(read(refused), None, "{refused:?}");
        }
        let number = |id: &str, kind: IdKind| {
            StateChange::of(&done(Some(id), Operation::Create), &plan(None, kept(kind)))
        };
        assert_eq!(
            number("+42", IdKind::Number),
            StateChange::NotANumber("+42".into())
        );
        assert_eq!(
            number("+42", IdKind::NumberOrText),
            StateChange::Record(RemoteId::Text("+42".into()))
        );
        assert_eq!(
            number("42", IdKind::NumberOrText),
            StateChange::Record(RemoteId::Int(42))
        );
        assert_eq!(
            number("42", IdKind::Text),
            StateChange::Record(RemoteId::Text("42".into()))
        );
    }

    /// The decision table row by row, a failed deploy's partial included.
    #[test]
    fn decide_writes_only_what_the_table_says() {
        let text = Keeps {
            id: IdKind::Text,
            gone_without_id: true,
        };
        let nothing = Keeps {
            id: IdKind::Nothing,
            gone_without_id: true,
        };
        let id = Some("a1");
        for did in [Did::Create, Did::Delete, Did::Other] {
            for partial in [false, true] {
                assert_eq!(
                    decide(nothing, did, Said::Answer, id, None, partial, true),
                    Decision::Nothing
                );
            }
        }
        assert_eq!(
            decide(text, Did::Delete, Said::Answer, id, None, false, false),
            Decision::Forget
        );
        assert_eq!(
            decide(text, Did::Create, Said::Answer, None, None, false, false),
            Decision::NoId
        );
        assert_eq!(
            decide(text, Did::Other, Said::Answer, None, None, false, false),
            Decision::Forget
        );
        let kept = Keeps {
            gone_without_id: false,
            ..text
        };
        assert_eq!(
            decide(kept, Did::Other, Said::Answer, None, None, false, false),
            Decision::Keep
        );
        assert_eq!(
            decide(text, Did::Other, Said::Answer, id, Some("a1"), false, false),
            Decision::Keep
        );
        assert_eq!(
            decide(text, Did::Other, Said::Answer, id, None, false, false),
            Decision::RecordText
        );
        // A partial: what it says the rule is missing forgets, a new id is
        // recorded, and nothing else writes.
        assert_eq!(
            decide(text, Did::Other, Said::Answer, None, None, true, true),
            Decision::Forget
        );
        assert_eq!(
            decide(text, Did::Other, Said::Answer, id, None, true, false),
            Decision::RecordText
        );
        assert_eq!(
            decide(text, Did::Other, Said::Answer, id, Some("a1"), true, false),
            Decision::Nothing
        );
        assert_eq!(
            decide(text, Did::Other, Said::Answer, None, None, true, false),
            Decision::Nothing
        );
        // A blank answer is no id: a create's is `NoId`, a gone rule's a
        // forget; a new id on an update is recorded, never dropped.
        assert_eq!(
            decide(
                text,
                Did::Create,
                Said::Answer,
                Some("  "),
                None,
                false,
                false
            ),
            Decision::NoId
        );
        assert_eq!(
            decide(
                text,
                Did::Other,
                Said::Answer,
                Some(""),
                Some("a1"),
                false,
                false
            ),
            Decision::Forget
        );
        assert_eq!(
            decide(
                text,
                Did::Other,
                Said::Answer,
                Some("b2"),
                Some("a1"),
                false,
                false
            ),
            Decision::RecordText
        );
    }

    /// #2938, #2939: the six by-id connectors (Datadog, Bitdefender,
    /// Exabeam, Graylog, Sysdig, Google SecOps) say what a deploy did to the
    /// rule's id with the one [`IdChange`], carried on the outcome, and the
    /// state follows it. On a create `request.rule_id` is `""` (the rule's
    /// uuid on Graylog). Each row: what the connector said, the operation,
    /// the stored id, and what the state does. The last three are the rows
    /// the decoding of `remote_id` lost (no connector path reaches them):
    /// a `Forget` on a create read as `NoId`, and Graylog's `Keep` on a
    /// create recorded the uuid as the definition id. The SDK's `remote_id`
    /// is what it was.
    #[test]
    #[expect(
        clippy::type_complexity,
        clippy::too_many_lines,
        reason = "a table test: its rows, each of six columns"
    )]
    fn what_each_connector_meant_is_what_the_state_does() {
        let gone = Keeps {
            id: IdKind::Text,
            gone_without_id: true,
        };
        let sysdig = keeps(PlatformId::Sysdig);
        let uuid = "8f3c4a7e-0000-4000-8000-000000000001";
        let text = |id: &str| StateChange::Record(RemoteId::Text(id.into()));
        let rows: [(Keeps, IdChange, Operation, Option<&str>, &str, StateChange); 15] = [
            // Reached: a create records the tenant's id.
            (
                gone,
                IdChange::Record("r1".into()),
                Operation::Create,
                None,
                "",
                text("r1"),
            ),
            (
                sysdig,
                IdChange::Record("17".into()),
                Operation::Create,
                None,
                "",
                StateChange::Record(RemoteId::Int(17)),
            ),
            // An update keeps the stored id, or records the id of a rule
            // created again.
            (
                gone,
                IdChange::Keep,
                Operation::Update,
                Some("r1"),
                "r1",
                StateChange::Keep,
            ),
            (
                gone,
                IdChange::Record("r2".into()),
                Operation::Update,
                Some("r1"),
                "r1",
                text("r2"),
            ),
            (
                sysdig,
                IdChange::Keep,
                Operation::Update,
                Some("17"),
                "17",
                StateChange::Keep,
            ),
            // A disable keeps, or forgets a rule the tenant lost.
            (
                gone,
                IdChange::Keep,
                Operation::Disable,
                Some("r1"),
                "r1",
                StateChange::Keep,
            ),
            (
                gone,
                IdChange::Forget,
                Operation::Disable,
                Some("r1"),
                "r1",
                StateChange::Forget,
            ),
            (
                sysdig,
                IdChange::Forget,
                Operation::Disable,
                Some("17"),
                "17",
                StateChange::Forget,
            ),
            // A delete forgets, whatever was said.
            (
                gone,
                IdChange::Forget,
                Operation::Delete,
                Some("r1"),
                "r1",
                StateChange::Forget,
            ),
            (
                gone,
                IdChange::Keep,
                Operation::Delete,
                Some("r1"),
                "r1",
                StateChange::Forget,
            ),
            // Not reached: a `Forget` or a `Keep` on a create has nothing to
            // act on (`NoId`, loud), on Graylog too.
            (
                gone,
                IdChange::Forget,
                Operation::Create,
                None,
                "",
                StateChange::NoId,
            ),
            (
                gone,
                IdChange::Keep,
                Operation::Create,
                None,
                "",
                StateChange::NoId,
            ),
            (
                keeps(PlatformId::Graylog),
                IdChange::Keep,
                Operation::Create,
                None,
                uuid,
                StateChange::NoId,
            ),
            // A `Record` of a blank id (a Sysdig recreate answered
            // `"id": ""`) is `NoId`, never a forget.
            (
                sysdig,
                IdChange::Record(String::new()),
                Operation::Update,
                Some("17"),
                "17",
                StateChange::NoId,
            ),
            (
                sysdig,
                IdChange::Record("  ".into()),
                Operation::Update,
                Some("17"),
                "17",
                StateChange::NoId,
            ),
        ];
        for (at, (keeps, meant, operation, stored, rule_id, expected)) in
            rows.into_iter().enumerate()
        {
            let outcome = DeployOutcome::with_id_change(meant.clone(), rule_id, operation);
            assert_eq!(outcome.remote_id, meant.remote_id(rule_id), "row {at}");
            assert_eq!(
                StateChange::of(&outcome, &plan(stored, keeps)),
                expected,
                "row {at}"
            );
        }
    }
}
