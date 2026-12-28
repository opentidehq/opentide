//! The types of the view, as the proof sees them. Those it takes nothing from are
//! names to it.

use jiff::Timestamp;
use jiff::civil::DateTime;
use vstd::prelude::*;

use super::super::alert_model::{
    AlertModel, Cap, Comparator, Correlation, Dedup, Guardrail, Past, Suppression, Trigger, Unit,
};
use super::super::schedule::{Active, Clock, Mask, Schedule};

verus! {

#[verifier::external_type_specification]
pub struct ExUnit(Unit);

#[verifier::external_type_specification]
pub struct ExComparator(Comparator);

#[verifier::external_type_specification]
pub struct ExPast(Past);

#[verifier::external_type_specification]
pub struct ExTrigger(Trigger);

#[verifier::external_type_specification]
pub struct ExCap(Cap);

#[verifier::external_type_specification]
pub struct ExDedup(Dedup);

#[verifier::external_type_specification]
pub struct ExSuppression(Suppression);

#[verifier::external_type_specification]
pub struct ExGuardrail(Guardrail);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExCorrelation(Correlation);

#[verifier::external_type_specification]
pub struct ExAlertModel(AlertModel);

#[verifier::external_type_specification]
pub struct ExClock(Clock);

#[verifier::external_type_specification]
pub struct ExActive(Active);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExMask(Mask);

#[verifier::external_type_specification]
pub struct ExSchedule(Schedule);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExTimestamp(Timestamp);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExDateTime(DateTime);

} // verus!
