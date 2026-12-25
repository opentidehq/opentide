//! A detection rule with the filters for it, and a file of such rules, as a plan.
//!
//! What is proved: a file whose documents are detection rules and filters gives, for each condition
//! of each rule, the events of its log source that meet the condition and every filter for the
//! rule, as `meaning::finds` says, for every rule, event and answer of a product. An aggregation of
//! Sigma 1 is a box over those events.
use opentide_core::ByteSpan;
use opentide_sigma::rule::{Detection, Document, Filter, Logsource, What, Word};
use vstd::prelude::*;

use super::comes::ask_event;
use super::everything;
#[cfg(verus_keep_ghost)]
use super::kinds::fits;
#[cfg(verus_keep_ghost)]
use super::meaning::{Asked, filters_for, finds, sources};
use super::search::conditions;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Boxed, Plan, Predicate, Why};
#[cfg(verus_keep_ghost)]
use crate::made::says_plan;
use crate::session::{Lowered, Refused, Session};
#[cfg(verus_keep_ghost)]
use crate::told::exact::comes_to;
#[cfg(verus_keep_ghost)]
use crate::words::Clock;
use crate::words::{BoxRows, Dialect};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Record;

/// A filter, and where it is from.
#[verus_verify]
pub(super) struct Added<'r> {
    pub(super) of: &'r Filter,
    /// Where its document is.
    pub(super) at: ByteSpan,
    /// What a person calls it.
    pub(super) name: String,
    /// The file of the context that it is in; `None` for the rule's own.
    pub(super) file: Option<&'r str>,
}

verus! {

/// What a condition of a rule is asked of, where a module reads an event.
pub(super) open spec fn asked_of(w: World, dialect: Dialect, row: Record) -> Asked {
    Asked { env: w.env, own: w.module.tokenizers, regex: dialect, row }
}

/// The filters among some, without their names.
pub(super) open spec fn bare(filters: Seq<Added<'_>>) -> Seq<Filter> {
    filters.map_values(|f: Added<'_>| *f.of)
}

/// Whether a plan reads the events of a log source: every event where nobody says which they are.
pub(super) open spec fn reads(p: means::Plan, of: Logsource) -> bool {
    p matches means::Plan::Source { names, clock, window } && names == (match sources(of) {
        Some(names) => names,
        None => seq!["*"@],
    }) && clock == means::Choice::Set(Clock::Time) && window is Run
}

/// Whether a plan sifts the events of a rule's log source by what a condition of it finds.
pub(super) open spec fn sifts(p: means::Plan, dialect: Dialect, of: Detection, filters: Seq<Filter>, i: int) -> bool {
    p matches means::Plan::Filter { input, condition } && reads(*input, of.logsource) && forall|w: World, at: Scope|
        #[trigger] fits(asked_of(w, dialect, at.row), w, at, dialect) ==> comes_to(w, condition, at, finds(asked_of(w, dialect, at.row), of, filters, i))
}

/// Whether a plan is what a condition of a rule finds, or an aggregation of Sigma 1 over that.
pub(super) open spec fn is_found(p: means::Plan, dialect: Dialect, of: Detection, filters: Seq<Filter>, i: int) -> bool {
    if i < of.conditions.of@.len() && of.conditions.of@[i].aggregation is Some {
        p matches means::Plan::Opaque { call, inputs, .. } && call.name == "aggregation"@ && inputs.len() == 1 && sifts(inputs[0], dialect, of, filters, i)
    } else {
        sifts(p, dialect, of, filters, i)
    }
}

/// Whether a plan is `n` plans together, each as it should be.
pub(super) open spec fn joins(p: means::Plan, n: nat, each: spec_fn(int, means::Plan) -> bool) -> bool {
    if n == 1 {
        each(0, p)
    } else {
        p matches means::Plan::Union { inputs, tag } && tag is None && inputs.len() == n && forall|i: int| 0 <= i < n ==> #[trigger] each(i, inputs[i])
    }
}

/// How many conditions a rule has: what one without any finds is a question of its own.
pub(super) open spec fn asks_many(of: Detection) -> nat {
    if of.conditions.of@.len() == 0 {
        1
    } else {
        of.conditions.of@.len()
    }
}

/// Whether a plan is what a rule finds, with the filters for it: "a list of conditions is an OR",
/// each an alert of its own.
pub(super) open spec fn is_rule(p: means::Plan, dialect: Dialect, document: Document, of: Detection, filters: Seq<Filter>) -> bool {
    joins(p, asks_many(of), |i: int, one: means::Plan| is_found(one, dialect, of, filters_for(filters, document, of.logsource), i))
}

/// The detection rules among some documents.
pub(super) open spec fn detections(documents: Seq<Document>) -> Seq<Document> {
    documents.filter(|d: Document| d.what is Detection)
}

/// Whether a plan is what the detection rules among some documents find.
pub(super) open spec fn is_file(p: means::Plan, dialect: Dialect, documents: Seq<Document>, filters: Seq<Filter>) -> bool {
    let all = detections(documents);
    all.len() > 0 && joins(p, all.len(), |i: int, one: means::Plan| all[i].what matches What::Detection(of) && is_rule(one, dialect, all[i], of, filters))
}

} // verus!

/// Whether all of some documents are detection rules and filters.
pub(super) fn alone(documents: &[Document]) -> bool {
    let mut n = 0;
    while n < documents.len() {
        let of = &documents[n];
        if of.action.is_some() || matches!(of.what, What::Correlation(_)) {
            return false;
        }
        n += 1;
    }
    true
}

/// The module of a file of detection rules and filters: what any of the rules finds.
///
/// # Errors
///
/// When it has no rule, or its text is too long.
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r matches Ok(it) ==> it.gave_up is None && it.unread@.len() == 0 && s.named().len() == 0 ==> {
            &&& it.module@.plans.dom().contains("main"@)
            &&& is_file(it.module@.plans["main"@], dialect, documents@, bare(filters@))
        },
)]
pub(super) fn rules(
    s: Session<'_>,
    dialect: Dialect,
    documents: &[Document],
    filters: &[Added<'_>],
) -> Result<Lowered, Refused> {
    let mut s = s;
    let mut plans = Vec::new();
    let mut n = 0;
    while n < documents.len() {
        if let What::Detection(of) = &documents[n].what {
            plans.push(detection(&mut s, dialect, &documents[n], of, filters));
        }
        n += 1;
    }
    match joined(plans) {
        Some(main) => s.finish_boxing(main),
        None => Err(Refused::Empty),
    }
}

/// The rows of some plans; `None` for none.
fn joined(plans: Vec<Plan>) -> Option<Plan> {
    let mut plans = plans;
    if plans.len() > 1 {
        return Some(Plan::union(plans));
    }
    plans.pop()
}

/// The events that a rule finds: a plan for each of its conditions.
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        forall|p: means::Plan| #[trigger] says_plan(r.formal(), p) ==> is_rule(p, dialect, *document, *of, bare(filters@)),
        final(s).named() == old(s).named(),
)]
pub(super) fn detection(
    s: &mut Session<'_>,
    dialect: Dialect,
    document: &Document,
    of: &Detection,
    filters: &[Added<'_>],
) -> Plan {
    let (source, unknown) = sourced(s, document, &of.logsource);
    let own = owned(s, dialect, document, of);
    let all = filtered(s, dialect, document, &of.logsource, filters);
    let mut plans = Vec::with_capacity(own.len());
    let mut n = 0;
    while n < own.len() {
        let condition = of.conditions.of.get(n);
        let at = match (condition, of.conditions.at) {
            (Some(condition), _) => condition.at,
            (None, Some(at)) => at,
            (None, None) => document.at,
        };
        let meets = put_together(&unknown, &own[n], &all);
        let (place, via) = (s.place(at), s.via());
        let plan = source.again().filter(meets).at(place, via);
        let aggregation = match condition {
            Some(condition) => condition.aggregation,
            None => None,
        };
        plans.push(match aggregation {
            Some(at) => aggregated(s, plan, at),
            None => plan,
        });
        n += 1;
    }
    match joined(plans) {
        Some(plan) => plan,
        None => everything(),
    }
}

/// What an aggregation of Sigma 1 makes of the events of a condition.
fn aggregated(s: &Session<'_>, of: Plan, at: ByteSpan) -> Plan {
    let call = Boxed::new("aggregation", Why::Unsupported, Vec::new());
    Plan::boxed(call, vec![of], BoxRows::Any).at(s.place(at), s.via())
}

/// All of a rule's predicates as one: what nobody says of its source, its condition, its filters.
fn put_together(unknown: &Option<Predicate>, own: &Predicate, filters: &[Predicate]) -> Predicate {
    if unknown.is_none() && filters.is_empty() {
        return own.again();
    }
    let mut all = Vec::new();
    if let Some(of) = unknown {
        all.push(of.again());
    }
    all.push(own.again());
    let mut n = 0;
    while n < filters.len() {
        all.push(filters[n].again());
        n += 1;
    }
    Predicate::all(all)
}

/// The events of a rule's log source, and what is asked of each where nobody says which they are.
fn sourced(s: &Session<'_>, document: &Document, of: &Logsource) -> (Plan, Option<Predicate>) {
    match source(of) {
        Some(names) => {
            let plan = Plan::source(&names);
            let plan = match of.at {
                Some(at) => plan.at(s.place(at), s.via()),
                None => plan,
            };
            (plan, None)
        }
        None => {
            let at = match of.at {
                Some(at) => at,
                None => document.at,
            };
            let asked = ask_event(s, "logsource", Why::Unresolved, at);
            (everything(), Some(asked))
        }
    }
}

/// The conditions of a rule: one that nobody knows for a rule without.
fn owned(
    s: &mut Session<'_>,
    dialect: Dialect,
    document: &Document,
    of: &Detection,
) -> Vec<Predicate> {
    if of.conditions.of.is_empty() {
        let at = match of.conditions.at {
            Some(at) => at,
            None => document.at,
        };
        return vec![ask_event(s, "condition", Why::Unresolved, at)];
    }
    conditions(s, dialect, &of.searches, &of.conditions.of)
}

/// What each filter for a rule says of an event.
fn filtered(
    s: &mut Session<'_>,
    dialect: Dialect,
    document: &Document,
    logsource: &Logsource,
    filters: &[Added<'_>],
) -> Vec<Predicate> {
    let mut out = Vec::new();
    let mut n = 0;
    while n < filters.len() {
        if is_for(filters[n].of, document, logsource) {
            enter(s, document, &filters[n]);
            out.push(filter(s, dialect, &filters[n]));
            s.leave();
        }
        n += 1;
    }
    out
}

/// What is made from here is a filter's. One of another file is around the whole rule.
fn enter(s: &mut Session<'_>, document: &Document, of: &Added<'_>) {
    match of.file {
        Some(file) => s.enter(&of.name, document.at, file),
        None => s.enter(&of.name, of.of.at, "query"),
    }
}

/// What a filter says of an event.
fn filter(s: &mut Session<'_>, dialect: Dialect, added: &Added<'_>) -> Predicate {
    let of = added.of;
    let all = &of.conditions.of;
    if all.is_empty() {
        let at = match of.conditions.at {
            Some(at) => at,
            None => of.at,
        };
        return ask_event(s, &added.name, Why::Unresolved, at);
    }
    let made = conditions(s, dialect, &of.searches, all);
    let mut out = Vec::with_capacity(made.len());
    let mut n = 0;
    while n < made.len() {
        out.push(match all[n].aggregation {
            Some(_) => ask_event(s, "aggregation", Why::Unsupported, all[n].at),
            // Its place is the condition's, which is a stage of the text.
            None => Predicate::all(vec![made[n].again()]).at(s.place(all[n].at), s.via()),
        });
        n += 1;
    }
    if out.len() == 1
        && let Some(one) = out.pop()
    {
        return one;
    }
    Predicate::all(out)
}

/// Whether a filter is for a rule.
pub(super) fn is_for(filter: &Filter, document: &Document, logsource: &Logsource) -> bool {
    if !covers(&filter.logsource, logsource) {
        return false;
    }
    let Some(rules) = &filter.rules else {
        return true;
    };
    let mut n = 0;
    while n < rules.len() {
        if is_called(&document.id, &rules[n].text) || is_called(&document.name, &rules[n].text) {
            return true;
        }
        n += 1;
    }
    false
}

/// Whether a word is this text.
fn is_called(word: &Option<Word>, text: &str) -> bool {
    match word {
        Some(word) => word.text == text,
        None => false,
    }
}

/// Whether a filter's log source is that of a rule, or a wider one.
fn covers(filter: &Logsource, rule: &Logsource) -> bool {
    has_part(&filter.category, &rule.category)
        && has_part(&filter.product, &rule.product)
        && has_part(&filter.service, &rule.service)
}

/// Whether a part of a filter's log source is that of a rule, or any.
fn has_part(filter: &Option<Word>, rule: &Option<Word>) -> bool {
    match filter {
        Some(word) => is_called(rule, &word.text),
        None => true,
    }
}

/// The sources a log source names; `None` for one that names none, or one that a source's name
/// cannot have.
fn source(of: &Logsource) -> Option<Vec<String>> {
    if of.product.is_none() && of.category.is_none() && of.service.is_none() {
        return None;
    }
    if !can_name(&of.product) || !can_name(&of.category) || !can_name(&of.service) {
        return None;
    }
    let (product, category, service) = (part(&of.product), part(&of.category), part(&of.service));
    if product.starts_with('-') {
        return None;
    }
    let mut names = vec![named(product, category, service)];
    // The taxonomy cuts Sysmon's events 12, 13 and 14 into four more.
    if product == "windows" && category == "registry_event" {
        names.push(named(product, "registry_add", service));
        names.push(named(product, "registry_delete", service));
        names.push(named(product, "registry_set", service));
        names.push(named(product, "registry_rename", service));
    }
    Some(names)
}

/// Whether a part of a log source can be a part of a source's name.
fn can_name(part: &Option<Word>) -> bool {
    match part {
        Some(word) => {
            let text = &word.text;
            !text.is_empty() && !text.contains('*') && !text.contains("::")
        }
        None => true,
    }
}

/// A part of a source's name.
fn part(of: &Option<Word>) -> &str {
    match of {
        Some(word) => &word.text,
        None => "*",
    }
}

/// The name of a source.
fn named(product: &str, category: &str, service: &str) -> String {
    let mut out = product.to_owned();
    out.push_str("::");
    out.push_str(category);
    out.push_str("::");
    out.push_str(service);
    out
}
