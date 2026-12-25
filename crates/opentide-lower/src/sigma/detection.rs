//! A detection rule with the filters for it, and a file of such rules, as a plan.
//!
//! What is proved: a file whose documents are detection rules and filters gives, for each condition
//! of each rule, the events of its log source that meet the condition and every filter for the
//! rule, as `meaning::finds` says, for every rule, event and answer of a product. An aggregation of
//! Sigma 1 is a box over those events. [`lemma_sifted_rows`] says it of the rows of a table.
use opentide_core::ByteSpan;
use opentide_sigma::rule::{Condition, Detection, Document, Expr, Filter, Logsource, What, Word};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::comes::_VERUS_VERIFIED_ask_event;
use super::comes::ask_event;
#[cfg(verus_keep_ghost)]
use super::comes::{
    Each, Says, all_say, comes, condition_say, each_comes, filter_say, find_say, lemma_comes_all,
    lemma_comes_put, lemma_comes_wider, lemma_one_of, nth_say, outcomes, product_say, the_event,
};
use super::everything;
#[cfg(verus_keep_ghost)]
use super::kinds::fits;
#[cfg(verus_keep_ghost)]
use super::meaning;
#[cfg(verus_keep_ghost)]
use super::meaning::{
    Asked, calls, condition, event, filter_condition, filter_says, filters_for, finds, is_brace,
    is_hex, lower_hex, part_named, product_says, same_id, source_named, sources, text_of, unbraced,
    unhyphened, uuid_of,
};
use super::search::{MOST, conditions, room_after_all};
#[cfg(verus_keep_ghost)]
use super::search::{lemma_sum_prefix, lemma_sum_step};
use super::what::characters;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Argument, Boxed, Plan, Predicate, Term, Why};
#[cfg(verus_keep_ghost)]
use crate::made::nodes::{is_node, lemma_box_says, lemma_union_says};
#[cfg(verus_keep_ghost)]
use crate::made::{dressed, each, lemma_dressed_plan, lemma_under, module_says, says, says_plan};
use crate::session::{Lowered, Refused, Session};
#[cfg(verus_keep_ghost)]
use crate::told::exact::{
    May, all_of, comes_to, drawn, heard, in_order, joined_all, lemma_filter_comes, said_of, sifted,
};
#[cfg(verus_keep_ghost)]
use crate::words::Clock;
use crate::words::{BoxRows, Dialect};
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::{get, member};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Fate, Scope, Stop, Table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::truth::Truth;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text};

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

/// The same of some that are borrowed.
pub(super) open spec fn bare_of(filters: Seq<&Added<'_>>) -> Seq<Filter> {
    filters.map_values(|f: &Added<'_>| *f.of)
}

/// Whether a plan reads the events of a log source: every event where nobody says which they are.
pub(super) open spec fn reads(p: means::Plan, of: Logsource) -> bool {
    p matches means::Plan::Source { names, clock, window } && names == (match sources(of) {
        Some(names) => names,
        None => seq!["*"@],
    }) && clock == means::Choice::Set(Clock::Time) && window is Run
}

/// Whether a plan sifts the events of a rule's log source by what a condition of it finds.
pub(super) open spec fn sifts(
    p: means::Plan,
    dialect: Dialect,
    of: Detection,
    filters: Seq<Filter>,
    i: int,
) -> bool {
    p matches means::Plan::Filter { input, condition } && reads(*input, of.logsource) && forall|
        w: World,
        at: Scope,
    | #[trigger]
        fits(asked_of(w, dialect, at.row), w, at, dialect) ==> comes_to(
            w,
            condition,
            at,
            finds(asked_of(w, dialect, at.row), of, filters, i),
        )
}

/// Whether a plan is what a condition of a rule finds, or an aggregation of Sigma 1 over that.
pub(super) open spec fn is_found(
    p: means::Plan,
    dialect: Dialect,
    of: Detection,
    filters: Seq<Filter>,
    i: int,
) -> bool {
    if i < of.conditions.of@.len() && of.conditions.of@[i].aggregation is Some {
        p matches means::Plan::Opaque { call, inputs, .. } && call.name == "aggregation"@
            && inputs.len() == 1 && sifts(inputs[0], dialect, of, filters, i)
    } else {
        sifts(p, dialect, of, filters, i)
    }
}

/// Whether a plan is `n` plans together, each as it should be.
pub(super) open spec fn joins(
    p: means::Plan,
    n: nat,
    each: spec_fn(int, means::Plan) -> bool,
) -> bool {
    if n == 1 {
        each(0, p)
    } else {
        p matches means::Plan::Union { inputs, tag } && tag is None && inputs.len() == n && forall|
            i: int,
        |
            0 <= i < n ==> #[trigger] each(i, inputs[i])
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

/// Whether a plan is what a rule finds, with the filters for it: of a list of conditions, "each is
/// a query; the queries are an OR" (opentide's specification, `sigma-1.0`).
pub(super) open spec fn is_rule(
    p: means::Plan,
    dialect: Dialect,
    document: Document,
    of: Detection,
    filters: Seq<Filter>,
) -> bool {
    joins(
        p,
        asks_many(of),
        |i: int, one: means::Plan|
            is_found(one, dialect, of, filters_for(filters, document, of.logsource), i),
    )
}

/// The detection rules among some documents.
pub(super) open spec fn detections(documents: Seq<Document>) -> Seq<Document> {
    documents.filter(|d: Document| d.what is Detection)
}

/// Whether a plan is what the detection rules among some documents find.
pub(super) open spec fn is_file(
    p: means::Plan,
    dialect: Dialect,
    documents: Seq<Document>,
    filters: Seq<Filter>,
) -> bool {
    let all = detections(documents);
    all.len() > 0 && joins(
        p,
        all.len(),
        |i: int, one: means::Plan|
            all[i].what matches What::Detection(of) && is_rule(one, dialect, all[i], of, filters),
    )
}

} // verus!
/// Whether all of some documents are detection rules and filters. A filter in a collection of
/// Sigma 1 is not read, so it is no reason to say otherwise.
#[verus_spec(r =>
    ensures
        r == forall|i: int| 0 <= i < documents@.len() ==> ((#[trigger] documents@[i]).action is None
            || documents@[i].what is Filter) && !(documents@[i].what is Correlation),
)]
pub(super) fn alone(documents: &[Document]) -> bool {
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= documents.len(),
            forall|i: int| 0 <= i < n ==> ((#[trigger] documents@[i]).action is None
                || documents@[i].what is Filter) && !(documents@[i].what is Correlation),
        decreases documents.len() - n,
    ))]
    while n < documents.len() {
        let of = &documents[n];
        if of.action.is_some() && !matches!(of.what, What::Filter(_))
            || matches!(of.what, What::Correlation(_))
        {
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
#[verus_spec(r =>
    ensures
        r matches Ok(it) ==> it.as_drafted && it.unread@.len() == 0 && s.named().len() == 0
            ==> {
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
    proof_decl! { let ghost named = s.named(); }
    let mut s = s;
    let mut plans = Vec::new();
    let mut n = 0;
    proof! {
        reveal(Seq::filter);
        assert(documents@.take(0) =~= Seq::empty());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= documents.len(),
            s.named() == named,
            found_by(plans@, detections(documents@.take(n as int)), dialect, bare(filters@)),
        decreases documents.len() - n,
    ))]
    while n < documents.len() {
        proof! { lemma_detections_step(documents@, n as int); }
        if let What::Detection(of) = &documents[n].what {
            plans.push(detection(&mut s, dialect, &documents[n], of, filters));
        }
        n += 1;
    }
    proof! { assert(documents@.take(documents@.len() as int) =~= documents@); }
    proof_decl! { let ghost parts = plans@; }
    match joined(plans) {
        Some(main) => {
            proof_decl! { let ghost last = main.formal(); }
            proof! {
                assert forall|p: means::Plan| #[trigger] says_plan(last, p) implies is_file(
                    p,
                    dialect,
                    documents@,
                    bare(filters@),
                ) by {
                    assert(together(p, parts));
                }
            }
            let r = s.finish_boxing(main);
            proof! {
                if r is Ok && r->Ok_0.as_drafted && r->Ok_0.unread@.len() == 0 && named.len()
                    == 0 {
                    lemma_only_plan(r->Ok_0.module@, named, last);
                }
            }
            r
        }
        None => Err(Refused::Empty),
    }
}

/// The rows of some plans; `None` for none.
#[verus_spec(r =>
    ensures
        (r is Some) == (plans@.len() > 0),
        r matches Some(it) ==> forall|p: means::Plan| #[trigger] says_plan(it.formal(), p)
            ==> together(p, plans@),
)]
fn joined(plans: Vec<Plan>) -> Option<Plan> {
    proof_decl! { let ghost all = plans@; }
    let mut plans = plans;
    if plans.len() > 1 {
        let r = Plan::union(plans);
        proof! {
            assert forall|p: means::Plan| #[trigger] says_plan(r.formal(), p) implies together(
                p,
                all,
            ) by {
                lemma_union_of(r.formal(), all, p);
            }
        }
        return Some(r);
    }
    plans.pop()
}

/// The events that a rule finds: a plan for each of its conditions.
#[verus_spec(r =>
    ensures
        forall|p: means::Plan| #[trigger]
            says_plan(r.formal(), p) ==> is_rule(p, dialect, *document, *of, bare(filters@)),
        final(s).named() == old(s).named(),
)]
#[expect(clippy::too_many_lines, reason = "most are its proof")]
pub(super) fn detection(
    s: &mut Session<'_>,
    dialect: Dialect,
    document: &Document,
    of: &Detection,
    filters: &[Added<'_>],
) -> Plan {
    proof_decl! { let ghost named = s.named(); }
    proof_with!(Ghost(dialect));
    let (source, unknown) = sourced(s, document, &of.logsource);
    let theirs = for_rule(filters, document, &of.logsource);
    // Every filter is in the plan of every condition: one limit is of all of that.
    let many = too_many(of, &theirs);
    let own = owned(s, dialect, document, of, many);
    let all = if many {
        Vec::new()
    } else {
        filtered(s, dialect, document, &theirs)
    };
    proof_decl! { let ghost fs = filters_for(bare(filters@), *document, of.logsource); }
    let mut plans: Vec<Plan> = Vec::with_capacity(own.len());
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= own.len(),
            own@.len() == asks_many(*of),
            s.named() == named,
            forall|p: means::Plan| #[trigger]
                says_plan(source.formal(), p) ==> reads(p, of.logsource),
            (unknown is Some) == (sources(of.logsource) is None),
            unknown matches Some(u) ==> comes(u, dialect, product_say("logsource"@, the_event())),
            forall|i: int|
                0 <= i < own@.len() ==> comes(#[trigger] own@[i], dialect, own_say(*of, many, i)),
            many == meaning::too_many(*of, fs),
            all@.len() == if many {
                0
            } else {
                fs.len()
            },
            forall|j: int|
                0 <= j < all@.len() ==> comes(#[trigger] all@[j], dialect, filter_say(fs[j])),
            plans@.len() == n,
            forall|i: int, p: means::Plan|
                0 <= i < plans@.len() && #[trigger] says_plan(plans@[i].formal(), p) ==> is_found(
                    p,
                    dialect,
                    *of,
                    fs,
                    i,
                ),
        decreases own.len() - n,
    ))]
    while n < own.len() {
        let condition = of.conditions.of.get(n);
        let at = match (condition, of.conditions.at) {
            (Some(condition), _) => condition.at,
            (None, Some(at)) => at,
            (None, None) => document.at,
        };
        proof! { lemma_rule_parts(*of, fs, n as int, dialect, unknown, own@[n as int], all@); }
        proof_with!(Ghost(dialect), Ghost(rule_each(*of, many, fs, n as int)));
        let meets = put_together(&unknown, &own[n], &all);
        proof! {
            let parts = parts_of(unknown, own@[n as int], all@);
            lemma_comes_wider(
                meets,
                dialect,
                all_say(parts.len(), rule_each(*of, many, fs, n as int)),
                find_say(*of, fs, n as int),
            );
        }
        proof_decl! { let ghost asks = meets; }
        let (place, via) = (s.place(at), s.via());
        let sifted = source.again().filter(meets);
        proof_decl! { let ghost bare_plan = sifted.formal(); }
        let plan = sifted.at(place, via);
        proof! {
            let (all_of_it, events_of) = (plan.formal(), source.formal());
            lemma_sifting(all_of_it, bare_plan, events_of, asks, dialect, *of, fs, n as int);
        }
        proof_decl! { let ghost events = plan.formal(); }
        let aggregation = match condition {
            Some(condition) => condition.aggregation,
            None => None,
        };
        let found = match aggregation {
            Some(at) => aggregated(s, plan, at),
            None => plan,
        };
        proof! {
            assert forall|p: means::Plan| #[trigger] says_plan(found.formal(), p) implies is_found(
                p,
                dialect,
                *of,
                fs,
                n as int,
            ) by {
                if aggregation is Some {
                    assert(says_plan(events, p->Opaque_inputs[0]));
                }
            }
        }
        plans.push(found);
        n += 1;
    }
    proof_decl! { let ghost parts = plans@; }
    match joined(plans) {
        Some(plan) => {
            proof! {
                assert forall|p: means::Plan| #[trigger]
                    says_plan(plan.formal(), p) implies is_rule(
                    p,
                    dialect,
                    *document,
                    *of,
                    bare(filters@),
                ) by {
                    assert(together(p, parts));
                }
            }
            plan
        }
        None => everything(),
    }
}

/// What an aggregation of Sigma 1 makes of the events of a condition.
#[verus_spec(r =>
    ensures
        forall|p: means::Plan| #[trigger] says_plan(r.formal(), p) ==> (
            p matches means::Plan::Opaque { call, inputs, .. } && call.name == "aggregation"@
                && inputs.len() == 1 && says_plan(of.formal(), inputs[0])),
)]
fn aggregated(s: &Session<'_>, of: Plan, at: ByteSpan) -> Plan {
    let args = vec![Argument::Of(Term::text(s.written(at)))];
    let call = Boxed::new("aggregation", Why::Unsupported, args);
    let inputs = vec![of];
    proof_decl! { let ghost (asks, parts) = (call, inputs@); }
    let boxed = Plan::boxed(call, inputs, BoxRows::Any);
    proof_decl! { let ghost bare_box = boxed.formal(); }
    let r = boxed.at(s.place(at), s.via());
    proof! {
        assert forall|p: means::Plan| #[trigger] says_plan(r.formal(), p) implies (
            p matches means::Plan::Opaque { call, inputs, .. } && call.name == "aggregation"@
                && inputs.len() == 1 && says_plan(of.formal(), inputs[0])) by {
            lemma_dressed_plan(r.formal(), bare_box, p);
            lemma_box_of(asks, parts, bare_box, p);
        }
    }
    r
}

/// All of a rule's predicates as one: what nobody says of its source, its condition, its filters.
#[verus_spec(r =>
    with
        Ghost(dialect): Ghost<Dialect>,
        Ghost(each): Ghost<Each>,
    requires
        each_comes(parts_of(*unknown, *own, filters@), dialect, each),
    ensures
        comes(r, dialect, all_say(parts_of(*unknown, *own, filters@).len(), each)),
)]
#[expect(
    clippy::ref_option,
    reason = "the contract is of the rule's own `Option`"
)]
fn put_together(unknown: &Option<Predicate>, own: &Predicate, filters: &[Predicate]) -> Predicate {
    proof_decl! { let ghost parts = parts_of(*unknown, *own, filters@); }
    if unknown.is_none() && filters.is_empty() {
        let r = own.again();
        proof! { lemma_alone(r, parts, dialect, each); }
        return r;
    }
    let mut all = Vec::new();
    if let Some(of) = unknown {
        all.push(of.again());
    }
    all.push(own.again());
    let mut n = 0;
    proof_decl! { let ghost lead = all@.len() as int; }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= filters.len(),
            parts == parts_of(*unknown, *own, filters@),
            parts.len() == lead + filters@.len(),
            forall|i: int| 0 <= i < filters@.len() ==> parts[lead + i] == #[trigger] filters@[i],
            all@.len() == lead + n,
            forall|i: int|
                0 <= i < all@.len() ==> (#[trigger] all@[i]).formal() == parts[i].formal(),
        decreases filters.len() - n,
    ))]
    while n < filters.len() {
        all.push(filters[n].again());
        n += 1;
    }
    proof_decl! { let ghost copies = all@; }
    proof! { lemma_copies(parts, copies, dialect, each); }
    let r = Predicate::all(all);
    proof! { lemma_comes_all(r, copies, dialect, each); }
    r
}

/// The events of a rule's log source, and what is asked of each where nobody says which they are.
#[verus_spec(r =>
    with
        Ghost(dialect): Ghost<Dialect>,
    ensures
        forall|p: means::Plan| #[trigger] says_plan(r.0.formal(), p) ==> reads(p, *of),
        (r.1 is Some) == (sources(*of) is None),
        r.1 matches Some(u) ==> comes(u, dialect, product_say("logsource"@, the_event())),
)]
fn sourced(s: &Session<'_>, document: &Document, of: &Logsource) -> (Plan, Option<Predicate>) {
    match source(of) {
        Some(names) => {
            let plan = Plan::source(&names);
            proof_decl! { let ghost bare_plan = plan.formal(); }
            proof! { assert(names@.map_values(|n: String| n@) =~= texts(names@)); }
            let plan = match of.at {
                Some(at) => plan.at(s.place(at), s.via()),
                None => plan,
            };
            proof! {
                assert forall|p: means::Plan| #[trigger] says_plan(plan.formal(), p) implies reads(
                    p,
                    *of,
                ) by {
                    if of.at is Some {
                        lemma_dressed_plan(plan.formal(), bare_plan, p);
                    }
                }
            }
            (plan, None)
        }
        None => {
            let at = match of.at {
                Some(at) => at,
                None => document.at,
            };
            proof_with!(Ghost(dialect));
            let asked = ask_event(s, "logsource", Why::Unresolved, at);
            (everything(), Some(asked))
        }
    }
}

/// The conditions of a rule: one that nobody knows for a rule without, and each a box for a rule
/// that is too large.
#[verus_spec(r =>
    ensures
        r@.len() == asks_many(*of),
        forall|i: int| 0 <= i < r@.len() ==> comes(#[trigger] r@[i], dialect, own_say(*of, many, i)),
        final(s).named() == old(s).named(),
)]
fn owned(
    s: &mut Session<'_>,
    dialect: Dialect,
    document: &Document,
    of: &Detection,
    many: bool,
) -> Vec<Predicate> {
    if of.conditions.of.is_empty() {
        let at = match of.conditions.at {
            Some(at) => at,
            None => document.at,
        };
        proof_with!(Ghost(dialect));
        let asked = ask_event(s, "condition", Why::Unresolved, at);
        proof! {
            lemma_comes_wider(
                asked,
                dialect,
                product_say("condition"@, the_event()),
                own_say(*of, many, 0),
            );
        }
        return vec![asked];
    }
    if many {
        let mut out = Vec::with_capacity(of.conditions.of.len());
        let mut n = 0;
        proof_decl! { let ghost named = s.named(); }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                many,
                n <= of.conditions.of@.len(),
                of.conditions.of@.len() > 0,
                out@.len() == n,
                s.named() == named,
                forall|i: int|
                    0 <= i < n ==> comes(#[trigger] out@[i], dialect, own_say(*of, many, i)),
            decreases of.conditions.of@.len() - n
        ))]
        while n < of.conditions.of.len() {
            proof_with!(Ghost(dialect));
            let asked = ask_event(s, "condition", Why::Unsupported, of.conditions.of[n].at);
            proof! {
                lemma_comes_wider(
                    asked,
                    dialect,
                    product_say("condition"@, the_event()),
                    own_say(*of, many, n as int),
                );
            }
            out.push(asked);
            n += 1;
        }
        return out;
    }
    let made = conditions(s, dialect, &of.searches, &of.conditions.of);
    proof! {
        assert forall|i: int| 0 <= i < made@.len() implies comes(
            #[trigger] made@[i],
            dialect,
            own_say(*of, many, i),
        ) by {
            lemma_comes_wider(
                made@[i],
                dialect,
                condition_say(of.searches@, of.conditions.of@, i),
                own_say(*of, many, i),
            );
        }
    }
    made
}

/// The filters for a rule, in their order.
#[verus_spec(r =>
    ensures
        bare_of(r@) == filters_for(bare(filters@), *document, *logsource),
)]
pub(super) fn for_rule<'f, 'r>(
    filters: &'f [Added<'r>],
    document: &Document,
    logsource: &Logsource,
) -> Vec<&'f Added<'r>> {
    let mut out = Vec::new();
    let mut n = 0;
    proof! {
        reveal(Seq::filter);
        assert(bare(filters@).take(0) =~= Seq::empty());
        assert(bare_of(out@) =~= Seq::empty());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= filters.len(),
            bare_of(out@) == filters_for(bare(filters@).take(n as int), *document, *logsource),
        decreases filters.len() - n,
    ))]
    while n < filters.len() {
        proof! { lemma_filters_step(bare(filters@), n as int, *document, *logsource); }
        if is_for(filters[n].of, document, logsource) {
            proof_decl! { let ghost before = out@; }
            out.push(&filters[n]);
            proof! {
                assert(bare_of(out@) =~= bare_of(before).push(bare(filters@)[n as int]));
            }
        }
        n += 1;
    }
    proof! { assert(bare(filters@).take(filters@.len() as int) =~= bare(filters@)); }
    out
}

/// Whether a rule and the filters for it stand for more searches than are lowered.
#[verus_spec(r =>
    ensures
        r == meaning::too_many(*of, bare_of(filters@)),
)]
pub(super) fn too_many(of: &Detection, filters: &[&Added<'_>]) -> bool {
    let conditions = &of.conditions.of;
    let Some(room) = room_after_all(&of.searches, conditions, MOST) else {
        return true;
    };
    let copies = if conditions.is_empty() {
        1
    } else {
        conditions.len()
    };
    // What the filters stand for is there once for each condition, so once it has to fit in that
    // share of the room: and nothing is multiplied that could pass what a number holds.
    let mut share = room / copies;
    let mut n = 0;
    proof_decl! { let ghost counts = of_filters(bare_of(filters@)); }
    proof! {
        lemma_too_many(*of, bare_of(filters@));
        lemma_share(meaning::sum_of(counts), room as nat, copies as nat);
        assert(counts.take(0) =~= Seq::empty());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= filters@.len(),
            counts == of_filters(bare_of(filters@)),
            meaning::too_many(*of, bare_of(filters@)) == (meaning::sum_of(counts) > room / copies),
            meaning::sum_of(counts.take(n as int)) + share == room / copies,
        decreases filters@.len() - n
    ))]
    while n < filters.len() {
        proof! {
            lemma_sum_step(counts, n as int);
            lemma_sum_prefix(counts, n + 1);
        }
        let filter = filters[n].of;
        match room_after_all(&filter.searches, &filter.conditions.of, share) {
            Some(left) => share = left,
            None => return true,
        }
        n += 1;
    }
    proof! { assert(counts.take(n as int) =~= counts); }
    false
}

/// What each filter for a rule says of an event.
#[verus_spec(r =>
    ensures
        r@.len() == filters@.len(),
        forall|j: int|
            0 <= j < r@.len() ==> comes(#[trigger] r@[j], dialect, filter_say(bare_of(filters@)[j])),
        final(s).named() == old(s).named(),
)]
fn filtered(
    s: &mut Session<'_>,
    dialect: Dialect,
    document: &Document,
    filters: &[&Added<'_>],
) -> Vec<Predicate> {
    proof_decl! { let ghost named = s.named(); }
    let mut out = Vec::with_capacity(filters.len());
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= filters@.len(),
            s.named() == named,
            out@.len() == n,
            forall|j: int|
                0 <= j < n ==> comes(#[trigger] out@[j], dialect, filter_say(bare_of(filters@)[j])),
        decreases filters@.len() - n,
    ))]
    while n < filters.len() {
        enter(s, document, filters[n]);
        out.push(filter(s, dialect, filters[n]));
        s.leave();
        n += 1;
    }
    out
}

/// What is made from here is a filter's. One of another file is around the whole rule.
#[verus_spec(
    ensures
        final(s).named() == old(s).named(),
)]
fn enter(s: &mut Session<'_>, document: &Document, of: &Added<'_>) {
    match of.file {
        Some(file) => s.enter(&of.name, document.at, file),
        None => s.enter(&of.name, of.of.at, "query"),
    }
}

/// What a filter says of an event.
#[verus_spec(r =>
    ensures
        comes(r, dialect, filter_say(*added.of)),
        final(s).named() == old(s).named(),
)]
fn filter(s: &mut Session<'_>, dialect: Dialect, added: &Added<'_>) -> Predicate {
    let of = added.of;
    let all = &of.conditions.of;
    if all.len() != 1 {
        let at = match of.conditions.at {
            Some(at) => at,
            None => of.at,
        };
        // None is nothing to go by, and how several join nobody says.
        let why = if all.is_empty() {
            Why::Unresolved
        } else {
            Why::Unsupported
        };
        proof_with!(Ghost(dialect));
        let asked = ask_event(s, &added.name, why, at);
        proof! {
            lemma_comes_wider(
                asked,
                dialect,
                product_say(added.name@, the_event()),
                filter_say(*of),
            );
        }
        return asked;
    }
    let one = &all[0];
    if one.aggregation.is_some() {
        proof_with!(Ghost(dialect));
        let asked = ask_event(s, "aggregation", Why::Unsupported, one.at);
        proof! {
            lemma_comes_wider(
                asked,
                dialect,
                product_say("aggregation"@, the_event()),
                filter_say(*of),
            );
        }
        return asked;
    }
    let made = conditions(s, dialect, &of.searches, all);
    proof_with!(Ghost(dialect), Ghost(condition_say(of.searches@, all@, 0)));
    let asked = staged(s, &made[0], one);
    proof! {
        lemma_comes_wider(asked, dialect, condition_say(of.searches@, all@, 0), filter_say(*of));
    }
    asked
}

/// A condition of a filter where it is a stage of the text: `seal` wants some node at its place.
/// The expression's own node is there, unless parentheses make the condition the wider of the two.
#[verus_spec(r =>
    with
        Ghost(dialect): Ghost<Dialect>,
        Ghost(says): Ghost<Says>,
    requires
        comes(*made, dialect, says),
    ensures
        comes(r, dialect, says),
)]
fn staged(s: &Session<'_>, made: &Predicate, of: &Condition) -> Predicate {
    let own = place_of(&of.expr);
    if own.start == of.at.start && own.end == of.at.end {
        let r = made.again();
        proof! { lemma_comes_put(r, *made, dialect, says); }
        return r;
    }
    let copy = made.again();
    proof! { lemma_comes_put(copy, *made, dialect, says); }
    let parts = vec![copy];
    proof_decl! { let ghost of_parts = parts@; }
    let wrapped = Predicate::all(parts);
    proof! { lemma_wrapped(wrapped, of_parts, dialect, says); }
    let r = wrapped.at(s.place(of.at), s.via());
    proof! { lemma_comes_put(r, wrapped, dialect, says); }
    r
}

/// Where an expression is, without the parentheses around it.
#[verus_spec(r =>
    ensures
        r == expression_place(*of),
)]
fn place_of(of: &Expr) -> ByteSpan {
    match of {
        Expr::Or(at, _) | Expr::And(at, _) | Expr::Not(at, _) | Expr::Unread(at) => *at,
        Expr::Selector { at, .. } => *at,
        Expr::Name(word) => word.at,
    }
}

/// Whether a filter is for a rule.
#[verus_spec(r =>
    ensures
        r == meaning::is_for(*filter, *document, *logsource),
)]
pub(super) fn is_for(filter: &Filter, document: &Document, logsource: &Logsource) -> bool {
    if !covers(&filter.logsource, logsource) {
        return false;
    }
    let Some(rules) = &filter.rules else {
        return true;
    };
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= rules.len(),
            filter.rules == Some(*rules),
            meaning::covers(filter.logsource, *logsource),
            forall|i: int| 0 <= i < n ==> !calls(#[trigger] rules@[i], *document),
        decreases rules.len() - n,
    ))]
    while n < rules.len() {
        if is_id(&document.id, &rules[n].text) || is_called(&document.name, &rules[n].text) {
            proof! {
                let listed = filter.rules->0;
                assert(listed@[n as int] == rules@[n as int]);
                assert(calls(listed@[n as int], *document));
            }
            return true;
        }
        n += 1;
    }
    false
}

/// Whether a text is the id that a rule has.
#[verus_spec(r =>
    ensures
        r == (text_of(*id) matches Some(id) && same_id(text@, id)),
)]
#[expect(
    clippy::ref_option,
    reason = "the contract is of the rule's own `Option`"
)]
fn is_id(id: &Option<Word>, text: &str) -> bool {
    let Some(id) = id else {
        return false;
    };
    if id.text.as_str() == text {
        return true;
    }
    match (uuid(text), uuid(&id.text)) {
        (Some(one), Some(other)) => one.as_str() == other.as_str(),
        _ => false,
    }
}

/// The UUID that a text writes, as its 32 digits in lower case.
#[verus_spec(r =>
    ensures
        match r {
            Some(digits) => uuid_of(text@) == Some(digits@),
            None => uuid_of(text@) is None,
        },
)]
pub(super) fn uuid(text: &str) -> Option<String> {
    let of = characters(text);
    let (mut from, mut to) = (0, of.len());
    proof! { assert(of@.subrange(0, of@.len() as int) =~= text@); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= to,
            to == of@.len(),
            unbraced(text@) == unbraced(of@.subrange(from as int, to as int)),
        decreases to - from
    ))]
    while from < to && is_a_brace(of[from]) {
        proof! {
            let now = of@.subrange(from as int, to as int);
            assert(now.skip(1) =~= of@.subrange(from + 1, to as int));
        }
        from += 1;
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= to <= of@.len(),
            from < to ==> !is_brace(of@[from as int]),
            unbraced(text@) == unbraced(of@.subrange(from as int, to as int)),
        decreases to - from
    ))]
    while from < to && is_a_brace(of[to - 1]) {
        proof! {
            let now = of@.subrange(from as int, to as int);
            assert(now[0] == of@[from as int]);
            assert(now.drop_last() =~= of@.subrange(from as int, to - 1));
        }
        to -= 1;
    }
    proof_decl! {
        let ghost start = from as int;
        let ghost inner = of@.subrange(from as int, to as int);
    }
    proof! {
        assert(unbraced(inner) == inner) by {
            if inner.len() > 0 {
                assert(inner[0] == of@[from as int]);
                assert(inner.last() == of@[to - 1]);
            }
        }
        assert(inner.take(0) =~= Seq::empty());
    }
    let mut digits = String::new();
    let mut count: usize = 0;
    let mut hex = true;
    let mut n = from;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= start <= n <= to <= of@.len(),
            inner == of@.subrange(start, to as int),
            digits@ == unhyphened(inner.take(n - start)),
            count == digits@.len(),
            count <= n - start,
            hex == forall|i: int| 0 <= i < digits@.len() ==> is_hex(#[trigger] digits@[i]),
        decreases to - n
    ))]
    while n < to {
        proof! {
            let k = n - start;
            assert(inner.take(k + 1).drop_last() =~= inner.take(k));
            assert(inner.take(k + 1).last() == of@[n as int]);
        }
        let c = of[n];
        if c != '-' {
            let low = lowered(c);
            proof_decl! { let ghost before = digits@; }
            let one = is_a_hex(low);
            digits.push(low);
            count += 1;
            proof! {
                if !one {
                    assert(digits@[before.len() as int] == low);
                } else if hex {
                    assert forall|i: int| 0 <= i < digits@.len() implies is_hex(
                        #[trigger] digits@[i],
                    ) by {
                        if i < before.len() {
                            assert(digits@[i] == before[i]);
                        }
                    }
                } else {
                    let i = choose|i: int| 0 <= i < before.len() && !is_hex(#[trigger] before[i]);
                    assert(digits@[i] == before[i]);
                }
            }
            hex = hex && one;
        }
        n += 1;
    }
    proof! { assert(inner.take(to - start) =~= inner); }
    if count == 32 && hex {
        Some(digits)
    } else {
        None
    }
}

/// Whether a character is a brace.
#[verus_spec(r =>
    ensures
        r == is_brace(c),
)]
const fn is_a_brace(c: char) -> bool {
    c == '{' || c == '}'
}

/// A hexadecimal digit in lower case; any other character as it is.
#[verus_spec(r =>
    ensures
        r == lower_hex(c),
)]
const fn lowered(c: char) -> char {
    if 'A' <= c && c <= 'F' {
        (c as u8 + 32) as char
    } else {
        c
    }
}

/// Whether a character is a hexadecimal digit in lower case.
#[verus_spec(r =>
    ensures
        r == is_hex(c),
)]
const fn is_a_hex(c: char) -> bool {
    ('0' <= c && c <= '9') || ('a' <= c && c <= 'f')
}

/// Whether a word is this text.
#[verus_spec(r =>
    ensures
        r == (text_of(*word) == Some(text@)),
)]
#[expect(
    clippy::ref_option,
    reason = "the contract is of the rule's own `Option`"
)]
fn is_called(word: &Option<Word>, text: &str) -> bool {
    match word {
        Some(word) => word.text.as_str() == text,
        None => false,
    }
}

/// Whether a filter's log source is that of a rule, or a wider one.
#[verus_spec(r =>
    ensures
        r == meaning::covers(*filter, *rule),
)]
fn covers(filter: &Logsource, rule: &Logsource) -> bool {
    has_part(&filter.category, &rule.category)
        && has_part(&filter.product, &rule.product)
        && has_part(&filter.service, &rule.service)
}

/// Whether a part of a filter's log source is that of a rule, or any.
#[verus_spec(r =>
    ensures
        r == (*filter is Some ==> text_of(*filter) == text_of(*rule)),
)]
#[expect(
    clippy::ref_option,
    reason = "the contract is of the rule's own `Option`"
)]
fn has_part(filter: &Option<Word>, rule: &Option<Word>) -> bool {
    match filter {
        Some(word) => is_called(rule, &word.text),
        None => true,
    }
}

/// The sources a log source names; `None` for one that names none, or one that a source's name
/// cannot have.
#[verus_spec(r =>
    ensures
        r matches Some(names) ==> sources(*of) == Some(texts(names@)),
        r is None ==> sources(*of) is None,
)]
fn source(of: &Logsource) -> Option<Vec<String>> {
    if of.product.is_none() && of.category.is_none() && of.service.is_none() {
        return None;
    }
    if !can_name(&of.product) || !can_name(&of.category) || !can_name(&of.service) {
        return None;
    }
    let (product, category, service) = (part(&of.product), part(&of.category), part(&of.service));
    if matches!(product.chars().next(), Some('-')) {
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
    proof! { assert(texts(names@) =~= sources(*of)->0); }
    Some(names)
}

/// Whether a part of a log source can be a part of a source's name.
#[verus_spec(r =>
    ensures
        r == meaning::can_name(*part),
)]
#[expect(
    clippy::ref_option,
    reason = "the contract is of the rule's own `Option`"
)]
fn can_name(part: &Option<Word>) -> bool {
    match part {
        Some(word) => is_name(&word.text),
        None => true,
    }
}

/// Whether a text is not empty and has neither `*` nor `::`.
#[verus_spec(r =>
    ensures
        r == {
            &&& text@.len() > 0
            &&& !text@.contains('*')
            &&& forall|i: int|
                0 <= i < text@.len() - 1 ==> !(#[trigger] text@[i] == ':' && text@[i + 1] == ':')
        },
)]
fn is_name(text: &str) -> bool {
    let (mut some, mut colon) = (false, false);
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            iter.seq() == text@,
            some == (iter.index() > 0),
            colon == (iter.index() > 0 && text@[iter.index() - 1] == ':'),
            forall|i: int| 0 <= i < iter.index() ==> #[trigger] text@[i] != '*',
            forall|i: int|
                0 <= i < iter.index() - 1 ==> !(#[trigger] text@[i] == ':' && text@[i + 1] == ':'),
    ))]
    for c in text.chars() {
        proof_decl! { let ghost k = iter.index() as int; }
        if c == '*' {
            proof! { assert(text@[k] == '*'); }
            return false;
        }
        if colon && c == ':' {
            proof! { assert(text@[k - 1] == ':' && text@[k - 1 + 1] == ':'); }
            return false;
        }
        colon = c == ':';
        some = true;
    }
    some
}

/// A part of a source's name.
#[verus_spec(r =>
    ensures
        r@ == part_named(*of),
)]
#[expect(
    clippy::ref_option,
    reason = "the contract is of the rule's own `Option`"
)]
fn part(of: &Option<Word>) -> &str {
    match of {
        Some(word) => &word.text,
        None => "*",
    }
}

/// The name of a source.
#[verus_spec(r =>
    ensures
        r@ == source_named(product@, category@, service@),
)]
fn named(product: &str, category: &str, service: &str) -> String {
    let mut out = product.to_owned();
    out.push_str("::");
    out.push_str(category);
    out.push_str("::");
    out.push_str(service);
    out
}

verus! {

/// The texts of some strings.
spec fn texts(of: Seq<String>) -> Seq<Text> {
    of.map_values(|s: String| s@)
}

/// Where an expression is, without the parentheses around it.
spec fn expression_place(of: Expr) -> ByteSpan {
    match of {
        Expr::Or(at, _) | Expr::And(at, _) | Expr::Not(at, _) | Expr::Unread(at) => at,
        Expr::Selector { at, .. } => at,
        Expr::Name(word) => word.at,
    }
}

/// Whether a plan is some plans together: the one, or all their rows.
spec fn together(p: means::Plan, parts: Seq<Plan>) -> bool {
    if parts.len() == 1 {
        says_plan(parts[0].formal(), p)
    } else {
        p matches means::Plan::Union { inputs, tag } && tag is None && inputs.len() == parts.len()
            && forall|i: int|
            0 <= i < parts.len() ==> says_plan(parts[i].formal(), #[trigger] inputs[i])
    }
}

/// A `union` of some plans is read as their rows together.
proof fn lemma_union_of(j: formal::Json, parts: Seq<Plan>, p: means::Plan)
    requires
        parts.len() > 1,
        says_plan(j, p),
        is_node(j, "union"@, seq![("inputs"@, each(parts))]),
    ensures
        together(p, parts),
{
    reveal_strlit("node");
    reveal_strlit("inputs");
    reveal_strlit("tag");
    let all = seq![("node"@, formal::Json::Str("union"@))] + seq![("inputs"@, each(parts))];
    lemma_under(all, "node"@, 0);
    lemma_under(all, "inputs"@, 1);
    lemma_under(all, "tag"@, -1);
    assert(get(j, "node"@) == member(all, "node"@));
    assert(get(j, "inputs"@) == member(all, "inputs"@));
    assert(get(j, "tag"@) == member(all, "tag"@));
    lemma_union_says(j, p);
    let inputs = p->Union_inputs;
    let written = each(parts)->List_0;
    assert forall|i: int| 0 <= i < parts.len() implies says_plan(
        parts[i].formal(),
        #[trigger] inputs[i],
    ) by {
        assert(written[i] == parts[i].formal());
    }
}

/// A box over plans is read as its call over them.
proof fn lemma_box_of(of: Boxed, parts: Seq<Plan>, j: formal::Json, p: means::Plan)
    requires
        of.reads is None,
        of.same_answer is None,
        of.on_failure is None,
        parts.len() == 1,
        says_plan(j, p),
        is_node(
            j,
            "box"@,
            of.says().insert(1, ("inputs"@, each(parts))).push(("rows"@, BoxRows::Any.formal())),
        ),
    ensures
        p matches means::Plan::Opaque { call, inputs, .. } && call.name == of.name@ && inputs.len()
            == 1 && says_plan(parts[0].formal(), inputs[0]),
{
    reveal_strlit("node");
    reveal_strlit("box");
    reveal_strlit("inputs");
    reveal_strlit("args");
    reveal_strlit("why");
    reveal_strlit("rows");
    let list = of.says().insert(1, ("inputs"@, each(parts))).push(("rows"@, BoxRows::Any.formal()));
    assert(list + Seq::empty() =~= list);
    lemma_box_says(of, each(parts), BoxRows::Any.formal(), None, j, p);
    let all = seq![("node"@, formal::Json::Str("box"@))] + list;
    assert(of.says().len() == 3);
    lemma_under(all, "inputs"@, 2);
    assert(get(j, "inputs"@) == member(all, "inputs"@));
    assert(each(parts)->List_0[0] == parts[0].formal());
}

/// How many searches each filter stands for.
spec fn of_filters(filters: Seq<Filter>) -> Seq<nat> {
    Seq::new(
        filters.len(),
        |i: int| meaning::all_stand_for(filters[i].searches@, filters[i].conditions.of@),
    )
}

/// What too large a rule is, in these words.
proof fn lemma_too_many(of: Detection, filters: Seq<Filter>)
    ensures
        ({
            let conditions = of.conditions.of@;
            let copies: nat = if conditions.len() == 0 {
                1
            } else {
                conditions.len()
            };
            meaning::too_many(of, filters) == (meaning::all_stand_for(of.searches@, conditions)
                + copies * meaning::sum_of(of_filters(filters)) > MOST)
        }),
{
    let theirs = filters.map_values(
        |f: Filter| meaning::all_stand_for(f.searches@, f.conditions.of@),
    );
    assert(theirs =~= of_filters(filters));
}

/// Some copies fit a room exactly when one fits its share of it.
proof fn lemma_share(one: nat, room: nat, copies: nat)
    requires
        copies > 0,
    ensures
        (one <= room / copies) == (copies * one <= room),
{
    let (share, rest) = (room / copies, room % copies);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(room as int, copies as int);
    assert((one <= share) == (copies * one <= room)) by (nonlinear_arith)
        requires
            room == copies * share + rest,
            0 <= rest < copies,
    ;
}

/// The detection rules of one more document.
proof fn lemma_detections_step(all: Seq<Document>, n: int)
    requires
        0 <= n < all.len(),
    ensures
        detections(all.take(n + 1)) == if all[n].what is Detection {
            detections(all.take(n)).push(all[n])
        } else {
            detections(all.take(n))
        },
{
    reveal(Seq::filter);
    assert(all.take(n + 1).drop_last() =~= all.take(n));
    assert(all.take(n + 1).last() == all[n]);
}

/// The filters for a rule of one more filter.
proof fn lemma_filters_step(all: Seq<Filter>, n: int, rule: Document, source: Logsource)
    requires
        0 <= n < all.len(),
    ensures
        filters_for(all.take(n + 1), rule, source) == if meaning::is_for(all[n], rule, source) {
            filters_for(all.take(n), rule, source).push(all[n])
        } else {
            filters_for(all.take(n), rule, source)
        },
{
    reveal(Seq::filter);
    assert(all.take(n + 1).drop_last() =~= all.take(n));
    assert(all.take(n + 1).last() == all[n]);
}

/// Whether each of some plans is what the rule at its place finds.
spec fn found_by(
    plans: Seq<Plan>,
    rules: Seq<Document>,
    dialect: Dialect,
    filters: Seq<Filter>,
) -> bool {
    &&& plans.len() == rules.len()
    &&& forall|i: int, p: means::Plan|
        0 <= i < plans.len() && #[trigger] says_plan(plans[i].formal(), p) ==> (
        rules[i].what matches What::Detection(of) && is_rule(p, dialect, rules[i], of, filters))
}

/// A module with one plan has it under its name.
proof fn lemma_only_plan(
    m: means::Module,
    named: Seq<(Seq<char>, formal::Json)>,
    main: formal::Json,
)
    requires
        named.len() == 0,
        module_says(m, named.push(("main"@, main))),
    ensures
        m.plans.dom().contains("main"@),
        says_plan(main, m.plans["main"@]),
{
    let all = named.push(("main"@, main));
    lemma_under(all, "main"@, 0);
    assert(member(all, "main"@) == Some(main));
    assert(m.plans.dom().contains("main"@));
}

/// What a rule's own condition says: a product where it has none, or the rule is too large.
spec fn own_say(of: Detection, many: bool, i: int) -> Says {
    |q: Asked|
        if many || of.conditions.of@.len() == 0 {
            product_says(q, "condition"@, seq![event(q)])
        } else {
            condition(q, of.searches@, of.conditions.of@, i)
        }
}

/// How many predicates stand before a rule's condition: the one of its source, where nobody says
/// which events that is.
spec fn lead(of: Detection) -> int {
    if sources(of.logsource) is None {
        1
    } else {
        0
    }
}

/// What each predicate of a condition of a rule says, by its place.
spec fn rule_each(of: Detection, many: bool, filters: Seq<Filter>, i: int) -> Each {
    |q: Asked, j: int|
        if j < lead(of) {
            product_says(q, "logsource"@, seq![event(q)])
        } else if j == lead(of) {
            own_say(of, many, i)(q)
        } else {
            filter_says(q, filters[j - lead(of) - 1])
        }
}

/// The predicates of a condition of a rule, in their order.
spec fn parts_of(unknown: Option<Predicate>, own: Predicate, filters: Seq<Predicate>) -> Seq<
    Predicate,
> {
    (match unknown {
        Some(of) => seq![of],
        None => Seq::empty(),
    }) + seq![own] + filters
}

/// Each predicate of a condition comes to what is said at its place, and all of them together to
/// what the condition finds.
proof fn lemma_rule_parts(
    of: Detection,
    filters: Seq<Filter>,
    i: int,
    dialect: Dialect,
    unknown: Option<Predicate>,
    own: Predicate,
    all: Seq<Predicate>,
)
    requires
        (unknown is Some) == (sources(of.logsource) is None),
        unknown matches Some(u) ==> comes(u, dialect, product_say("logsource"@, the_event())),
        comes(own, dialect, own_say(of, meaning::too_many(of, filters), i)),
        all.len() == if meaning::too_many(of, filters) {
            0
        } else {
            filters.len()
        },
        forall|j: int|
            0 <= j < all.len() ==> comes(#[trigger] all[j], dialect, filter_say(filters[j])),
    ensures
        each_comes(
            parts_of(unknown, own, all),
            dialect,
            rule_each(of, meaning::too_many(of, filters), filters, i),
        ),
        forall|q: Asked, f: Fate<Truth>| #[trigger]
            all_say(
                parts_of(unknown, own, all).len(),
                rule_each(of, meaning::too_many(of, filters), filters, i),
            )(q)(f) ==> find_say(of, filters, i)(q)(f),
{
    let many = meaning::too_many(of, filters);
    let parts = parts_of(unknown, own, all);
    let each = rule_each(of, many, filters, i);
    let lead = lead(of);
    assert forall|j: int| 0 <= j < parts.len() implies comes(
        #[trigger] parts[j],
        dialect,
        nth_say(each, j),
    ) by {
        if j < lead {
            lemma_comes_wider(
                parts[j],
                dialect,
                product_say("logsource"@, the_event()),
                nth_say(each, j),
            );
        } else if j == lead {
            lemma_comes_wider(parts[j], dialect, own_say(of, many, i), nth_say(each, j));
        } else {
            let k = j - lead - 1;
            assert(parts[j] == all[k]);
            lemma_comes_wider(parts[j], dialect, filter_say(filters[k]), nth_say(each, j));
        }
    }
    assert forall|q: Asked, f: Fate<Truth>| #[trigger]
        all_say(parts.len(), each)(q)(f) implies find_say(of, filters, i)(q)(f) by {
        let source = if sources(of.logsource) is None {
            seq![product_says(q, "logsource"@, seq![event(q)])]
        } else {
            Seq::empty()
        };
        let mine = own_say(of, many, i)(q);
        let theirs = if many {
            Seq::empty()
        } else {
            filters.map_values(|g: Filter| filter_says(q, g))
        };
        assert(outcomes(q, parts.len(), each) =~= source + seq![mine] + theirs);
    }
}

/// One predicate alone is what all of it is.
proof fn lemma_alone(r: Predicate, parts: Seq<Predicate>, dialect: Dialect, each: Each)
    requires
        parts.len() == 1,
        r.formal() == parts[0].formal(),
        each_comes(parts, dialect, each),
    ensures
        comes(r, dialect, all_say(1, each)),
{
    assert(comes(parts[0], dialect, nth_say(each, 0)));
    lemma_comes_put(r, parts[0], dialect, nth_say(each, 0));
    assert forall|q: Asked, f: Fate<Truth>| #[trigger] nth_say(each, 0)(q)(f) implies all_say(
        1,
        each,
    )(q)(f) by {
        lemma_one_of(outcomes(q, 1, each), f);
    }
    lemma_comes_wider(r, dialect, nth_say(each, 0), all_say(1, each));
}

/// Copies of predicates come to what those come to.
proof fn lemma_copies(parts: Seq<Predicate>, copies: Seq<Predicate>, dialect: Dialect, each: Each)
    requires
        each_comes(parts, dialect, each),
        copies.len() == parts.len(),
        forall|i: int|
            0 <= i < copies.len() ==> (#[trigger] copies[i]).formal() == parts[i].formal(),
    ensures
        each_comes(copies, dialect, each),
{
    assert forall|i: int| 0 <= i < copies.len() implies comes(
        #[trigger] copies[i],
        dialect,
        nth_say(each, i),
    ) by {
        assert(comes(parts[i], dialect, nth_say(each, i)));
        lemma_comes_put(copies[i], parts[i], dialect, nth_say(each, i));
    }
}

/// `all` of one part has no other outcome than the part.
proof fn lemma_only_one(may: Seq<May>, f: Fate<Truth>)
    requires
        may.len() == 1,
        all_of(may)(f),
    ensures
        may[0](f),
{
    let fates = choose|fates: Seq<Fate<Truth>>| #[trigger]
        drawn(may, fates) && f == joined_all(fates);
    assert(may[0](fates[0]));
    reveal_with_fuel(opentide_semantics::env::each, 2);
    if let Ok(t) = fates[0] {
        let ts = Seq::<Truth>::empty().push(t);
        assert(ts[0] == t);
        assert(ts.contains(t));
        assert(in_order(fates) =~= Ok::<Seq<Truth>, Stop>(ts));
        assert forall|u: Truth| #[trigger] ts.contains(u) implies u == t by {}
    }
    assert(f == fates[0]);
}

/// An `all` around one predicate comes to what that comes to.
proof fn lemma_wrapped(r: Predicate, parts: Seq<Predicate>, dialect: Dialect, says: Says)
    requires
        parts.len() == 1,
        comes(parts[0], dialect, says),
        forall|p: means::Predicate| #[trigger]
            crate::made::says(r.formal(), p) ==> (p matches means::Predicate::All(ps)
                && crate::made::each_says(parts, ps)),
    ensures
        comes(r, dialect, says),
{
    let each = |q: Asked, i: int| says(q);
    lemma_comes_wider(parts[0], dialect, says, nth_say(each, 0));
    lemma_comes_all(r, parts, dialect, each);
    assert forall|q: Asked, f: Fate<Truth>| #[trigger] all_say(1, each)(q)(f) implies says(q)(
        f,
    ) by {
        lemma_only_one(outcomes(q, 1, each), f);
    }
    lemma_comes_wider(r, dialect, all_say(1, each), says);
}

/// A filter of a rule's source by a predicate of a condition sifts them by what that finds.
proof fn lemma_sifting(
    r: formal::Json,
    filtered: formal::Json,
    input: formal::Json,
    meets: Predicate,
    dialect: Dialect,
    of: Detection,
    filters: Seq<Filter>,
    i: int,
)
    requires
        dressed(r, filtered),
        forall|p: means::Plan| #[trigger]
            says_plan(filtered, p) ==> (p matches means::Plan::Filter { input: from, condition }
                && says_plan(input, *from) && says(meets.formal(), condition)),
        forall|p: means::Plan| #[trigger] says_plan(input, p) ==> reads(p, of.logsource),
        comes(meets, dialect, find_say(of, filters, i)),
    ensures
        forall|p: means::Plan| #[trigger] says_plan(r, p) ==> sifts(p, dialect, of, filters, i),
{
    reveal(comes);
    assert forall|p: means::Plan| #[trigger] says_plan(r, p) implies sifts(
        p,
        dialect,
        of,
        filters,
        i,
    ) by {
        lemma_dressed_plan(r, filtered, p);
        let condition = p->Filter_condition;
        assert forall|w: World, at: Scope| #[trigger]
            fits(asked_of(w, dialect, at.row), w, at, dialect) implies comes_to(
            w,
            condition,
            at,
            finds(asked_of(w, dialect, at.row), of, filters, i),
        ) by {
            let q = asked_of(w, dialect, at.row);
            let may = find_say(of, filters, i)(q);
            assert(crate::told::exact::may_be(w, meets, at, may));
        }
    }
}

/// What a condition of a rule finds, for each row of a table.
pub(super) open spec fn finds_of_row(
    w: World,
    dialect: Dialect,
    of: Detection,
    filters: Seq<Filter>,
    i: int,
) -> spec_fn(Record) -> May {
    |row: Record| finds(asked_of(w, dialect, row), of, filters, i)
}

/// What the plan of a condition of a rule does, said of rows: of the events of the rule's log
/// source it keeps, in their order, those whose outcome is true, where the outcome of each is one
/// that `meaning::finds` allows for it. It stops where reading them stops, or where a product stops
/// the run.
pub(super) proof fn lemma_sifted_rows(
    w: World,
    p: means::Plan,
    at: Scope,
    dialect: Dialect,
    of: Detection,
    filters: Seq<Filter>,
    i: int,
)
    requires
        sifts(p, dialect, of, filters, i),
    ensures
        p matches means::Plan::Filter { input, condition } && reads(*input, of.logsource)
            && match table(w, *input, at.part(0)) {
            Err(stop) => table(w, p, at) == Err::<Table, Stop>(stop),
            Ok(rows) => {
                let said = heard(w, condition, at.part(9), rows);
                said_of(rows, finds_of_row(w, dialect, of, filters, i), said) && table(w, p, at)
                    == sifted(rows, said)
            },
        },
{
    let may = finds_of_row(w, dialect, of, filters, i);
    let condition = p->Filter_condition;
    assert forall|here: Scope| #[trigger] comes_to(w, condition, here, may(here.row)) by {
        assert(fits(asked_of(w, dialect, here.row), w, here, dialect));
    }
    lemma_filter_comes(w, p, at, may);
}

} // verus!
