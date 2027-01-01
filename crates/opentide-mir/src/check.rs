//! "Validity": the check that a module follows every rule of its form.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::{
    self, alert_opens, alert_parts, each_once, holds_open, holds_part, no_plan_refers_to_itself,
    part_holds, well_formed,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::given::{self as given, is_free, names_are_given, needs, stands_alone};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module::{self as means, entry};
#[cfg(verus_keep_ghost)]
use opentide_semantics::part::{self as formal, open_in, opens as opens_of, part_at};
use opentide_semantics::words::Unit;

#[cfg(verus_keep_ghost)]
use crate::free::{_VERUS_VERIFIED_add_lacked, _VERUS_VERIFIED_free, _VERUS_VERIFIED_lacked};
use crate::free::{add_lacked, free, is_among, lacked};
#[cfg(verus_keep_ghost)]
use crate::free::{are_lacked, by_name, holds, lacks, least, lemma_by_name, refs_are_there};
use crate::gather::{add_opens, all_well, disagrees};
#[cfg(verus_keep_ghost)]
use crate::gather::{agree, some_holds};
#[cfg(verus_keep_ghost)]
use crate::gathered::{alert_roots, among, gathered, lemma_holds, lemma_number, plan_roots};
use crate::gathered::{of_parts, of_plans, roots_of_alert};
use crate::heights::refs;
#[cfg(verus_keep_ghost)]
use crate::heights::{are_refs, lemma_heights, lemma_no_heights, ref_to, refers};
use crate::hours::are_times;
use crate::module::*;
use crate::names::Name;
#[cfg(verus_keep_ghost)]
use crate::names::name_of;
use crate::open::{bounds, of_alert};
use crate::opened::Opened;
#[cfg(verus_keep_ghost)]
use crate::opened::{each_bound, opened};
use crate::order::order;
use crate::part::{Own, Part};
#[cfg(verus_keep_ghost)]
use crate::part::{owns, part_of};
#[cfg(verus_keep_ghost)]
use crate::rules::first_names;
use crate::rules::{is_listed, keyed_well, plans_once, positive, tokenizers_once};
#[cfg(verus_keep_ghost)]
use crate::view::*;
use crate::walk::Found;
#[cfg(verus_keep_ghost)]
use crate::walk::{has, way_of};
use crate::well::has_plan;

/// Where in a module something is wrong.
#[verus_verify]
#[derive(Clone, Debug, PartialEq, Eq)]
#[cfg_attr(verus_keep_ghost, verifier::allow(autoderive_clone_without_spec))]
pub enum Where {
    /// In no one part of it.
    Module,
    /// In the plan with this number, at the end of this way.
    Plan(usize, Vec<usize>),
    /// In the term of the alert level with this number, at the end of this way.
    Alert(usize, Vec<usize>),
}

/// A rule that a module breaks.
#[verus_verify]
// It holds a `&'static str`, which Verus gives no `Clone` spec; no proof clones a fault.
#[cfg_attr(verus_keep_ghost, verifier::allow(autoderive_clone_without_spec))]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Fault {
    /// Where.
    pub place: Where,
    /// What is wrong.
    pub says: &'static str,
    /// The name it is about, where it is about one.
    pub name: Option<String>,
}

verus! {

/// Whether the plans and the tokenizers of a module each have a name of their
/// own: a value with a name twice stands for no module.
pub open spec fn named_once(m: Module) -> bool {
    each_once(first_names(named_plans_of(m.plans))) && each_once(
        first_names(renames_of(m.tokenizers)),
    )
}

/// Whether some lists have every part of a module: of its plans, and of its
/// alert level.
pub open spec fn is_all(m: Module, all: Seq<Vec<Found<'_>>>, above: Seq<Vec<Found<'_>>>) -> bool {
    &&& each_once(first_names(named_plans_of(m.plans)))
    &&& gathered(plan_roots(m.plans), all)
    &&& match module_of(m).alert {
        Some(rule) => gathered(alert_roots(alert_parts(rule)), above),
        None => above.len() == 0,
    }
}

/// Whether every part of a module follows the rules of its kind.
pub open spec fn parts_hold(m: means::Module) -> bool {
    forall|of: formal::Part| #[trigger] holds_part(m, of) ==> part_holds(m, of)
}

/// Whether the open values of a module agree.
pub open spec fn opens_agree(m: means::Module) -> bool {
    &&& forall|a: (Seq<char>, Option<nat>), b: (Seq<char>, Option<nat>)| #[trigger]
        holds_open(m, a) && #[trigger] holds_open(m, b) && a.0 == b.0 ==> a.1 == b.1
    &&& forall|a: (Seq<char>, Option<nat>)| #[trigger]
        holds_open(m, a) ==> (a.1 matches Some(n) ==> n >= 2)
}

} // verus!

/// A fault in no one part.
#[verus_spec]
fn whole(says: &'static str) -> Fault {
    Fault {
        place: Where::Module,
        says,
        name: None,
    }
}

/// The name of something that is named, as a text of its own.
#[verus_spec]
fn text_of(n: Name<'_>) -> Option<String> {
    match n {
        Name::Param(of) | Name::Element(of) | Name::Side(of) => Some(of.clone()),
    }
}

/// What is wrong with a part of the plans, or of the alert level.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        is_all(*m, all@, above@),
    ensures
        r is Ok <==> parts_hold(module_of(*m)),
)]
fn parts_well(
    m: &Module,
    all: &Vec<Vec<Found<'_>>>,
    above: &Vec<Vec<Found<'_>>>,
) -> Result<(), Fault> {
    proof! { lemma_parts(*m, all@, above@); }
    if let Err((i, k, says)) = lists_well(m, all) {
        return Err(Fault {
            place: Where::Plan(i, all[i][k].way.clone()),
            says,
            name: None,
        });
    }
    if let Err((i, k, says)) = lists_well(m, above) {
        return Err(Fault {
            place: Where::Alert(i, above[i][k].way.clone()),
            says,
            name: None,
        });
    }
    Ok(())
}

verus! {

/// Whether every part in some lists follows the rules of its kind.
pub open spec fn all_hold(m: means::Module, all: Seq<Vec<Found<'_>>>) -> bool {
    forall|of: formal::Part| #[trigger] among(all, of) ==> part_holds(m, of)
}

/// The parts of a module do where those in its lists do.
proof fn lemma_parts(m: Module, all: Seq<Vec<Found<'_>>>, above: Seq<Vec<Found<'_>>>)
    requires
        is_all(m, all, above),
    ensures
        parts_hold(module_of(m)) <==> all_hold(module_of(m), all) && all_hold(module_of(m), above),
{
    hide(part_holds);
    let formal_m = module_of(m);
    assert forall|of: formal::Part| #[trigger]
        holds_part(formal_m, of) <==> among(all, of) || among(above, of) by {
        lemma_holds(formal_m, m.plans, all, above, of);
    }
    if parts_hold(formal_m) {
        assert forall|of: formal::Part| #[trigger] among(all, of) implies part_holds(
            formal_m,
            of,
        ) by {
            assert(holds_part(formal_m, of));
        }
        assert forall|of: formal::Part| #[trigger] among(above, of) implies part_holds(
            formal_m,
            of,
        ) by {
            assert(holds_part(formal_m, of));
        }
    }
}

} // verus!

/// The first part of some lists with which something is wrong, and what.
#[verus_spec(r =>
    ensures
        r is Ok <==> all_hold(module_of(*m), all@),
        r matches Err((i, k, _)) ==> i < all@.len() && k < all@[i as int]@.len(),
)]
fn lists_well(m: &Module, all: &Vec<Vec<Found<'_>>>) -> Result<(), (usize, usize, &'static str)> {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= all@.len(),
            forall|j: int, k: int| 0 <= j < i && 0 <= k < all@[j]@.len()
                ==> part_holds(module_of(*m), part_of((#[trigger] all@[j]@[k]).part)),
        decreases all@.len() - i,
    ))]
    while i < all.len() {
        match all_well(m, &all[i]) {
            Ok(()) => {}
            Err((k, says)) => {
                proof! {
                    let bad = choose|k: int| 0 <= k < all@[i as int]@.len()
                        && !part_holds(module_of(*m), part_of((#[trigger] all@[i as int]@[k]).part));
                    assert(among(all@, part_of(all@[i as int]@[bad].part)));
                }
                return Err((i, k, says));
            }
        }
        i += 1;
    }
    Ok(())
}

/// What is wrong with the alert level itself.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    ensures
        r is Ok <==> formed::alert_well(module_of(*m), alert_of(*of)),
)]
fn alert_well(m: &Module, of: &Alert) -> Result<(), Fault> {
    proof! { assert(terms_of(of.group_by).len() == of.group_by@.len()); }
    let grouped = matches!(of.unit, Unit::Group);
    if grouped == of.group_by.is_empty() {
        return Err(whole(
            "an alert level has a `group_by` exactly when its unit is a group",
        ));
    }
    if !positive(&of.schedule.snap) {
        return Err(whole("what the ends of a run are cut to must be above 0"));
    }
    if let Timing::Every(every) = &of.schedule.timing {
        if !positive(every) {
            return Err(whole("a schedule's `every` is above 0"));
        }
    }
    if let Some(cap) = &of.cap {
        if let Some(per) = &cap.per {
            if !positive(per) {
                return Err(whole("the `per` of a `cap` is above 0"));
            }
        }
    }
    if let Some((_, by, _)) = &of.suppression {
        if !keyed_well(by) || !is_listed(&by.list) {
            return Err(whole("a `suppression` by terms needs a `missing_key`"));
        }
    }
    if !matches!(of.schedule.timing, Timing::Stream) && of.schedule.lookback.is_none() {
        return Err(whole("a schedule that is no `stream` needs a `lookback`"));
    }
    if let Some(hours) = &of.active {
        if !are_times(hours) {
            return Err(whole(
                "`active` hours start and end at a time of day, `00:00` to `23:59`",
            ));
        }
    }
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of.guardrails@.len(),
            forall|j: int| 0 <= j < i ==> ((#[trigger] guardrails_of(of.guardrails)[j]).2 matches Some(plan)
                ==> module_of(*m).plans.contains_key(plan)),
            forall|j: int| 0 <= j < i ==> formed::positive((#[trigger] guardrails_of(of.guardrails)[j]).1),
        decreases of.guardrails@.len() - i,
    ))]
    while i < of.guardrails.len() {
        proof! { let one = guardrails_of(of.guardrails)[i as int]; }
        if !positive(&of.guardrails[i].1) {
            proof! { assert(!formed::positive(alert_of(*of).guardrails[i as int].1)); }
            return Err(whole("the `per` of a guardrail is above 0"));
        }
        if let Some(plan) = &of.guardrails[i].2 {
            if !has_plan(&m.plans, plan) {
                proof! { assert(alert_of(*of).guardrails[i as int].2 == Some(plan@)); }
                return Err(Fault {
                    place: Where::Module,
                    says: "a guardrail counts the rows of a plan that is not there",
                    name: Some(plan.clone()),
                });
            }
        }
        i += 1;
    }
    Ok(())
}

/// Adds the open values of every part in some lists.
#[verus_spec(
    ensures
        forall|o: (Seq<char>, Option<nat>)| #[trigger] opened(final(to)@).contains(o)
            <==> opened(old(to)@).contains(o) || lists_hold(all@, o),
)]
fn add_all<'a>(to: &mut Vec<Opened<'a>>, all: &Vec<Vec<Found<'a>>>) {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= all@.len(),
            forall|o: (Seq<char>, Option<nat>)| #[trigger] opened(to@).contains(o)
                <==> opened(old(to)@).contains(o)
                    || exists|j: int| 0 <= j < i && some_holds((#[trigger] all@[j])@, o),
        decreases all@.len() - i,
    ))]
    while i < all.len() {
        add_opens(to, &all[i]);
        i += 1;
    }
}

verus! {

/// Whether some part in the lists holds an open value.
pub open spec fn lists_hold(all: Seq<Vec<Found<'_>>>, o: (Seq<char>, Option<nat>)) -> bool {
    exists|j: int| 0 <= j < all.len() && some_holds((#[trigger] all[j])@, o)
}

/// It is one that a part among them holds.
proof fn lemma_lists_hold(all: Seq<Vec<Found<'_>>>, o: (Seq<char>, Option<nat>))
    ensures
        lists_hold(all, o) <==> exists|of: formal::Part| #[trigger]
            among(all, of) && opens_of(of).contains(o),
{
    if lists_hold(all, o) {
        let j = choose|j: int| 0 <= j < all.len() && some_holds((#[trigger] all[j])@, o);
        let k = choose|k: int|
            0 <= k < all[j]@.len() && opens_of(part_of((#[trigger] all[j]@[k]).part)).contains(o);
        assert(among(all, part_of(all[j]@[k].part)));
    }
    if exists|of: formal::Part| #[trigger] among(all, of) && opens_of(of).contains(o) {
        let of = choose|of: formal::Part| #[trigger] among(all, of) && opens_of(of).contains(o);
        let (i, k) = choose|i: int, k: int|
            0 <= i < all.len() && 0 <= k < all[i]@.len() && part_of((#[trigger] all[i]@[k]).part)
                == of;
        assert(some_holds(all[i]@, o));
    }
}

/// What is in one of several lists is in all of them together.
proof fn lemma_flatten(of: Seq<formal::Opens>, o: (Seq<char>, Option<nat>))
    ensures
        of.flatten().contains(o) <==> exists|i: int|
            0 <= i < of.len() && (#[trigger] of[i]).contains(o),
    decreases of.len(),
{
    if of.len() > 0 {
        let (one, rest) = (of.first(), of.drop_first());
        lemma_flatten(rest, o);
        crate::gather::lemma_in_either(one, rest.flatten());
        assert(of.flatten() == one + rest.flatten());
        if exists|i: int| 0 <= i < of.len() && (#[trigger] of[i]).contains(o) {
            let i = choose|i: int| 0 <= i < of.len() && (#[trigger] of[i]).contains(o);
            if i > 0 {
                assert(rest[i - 1] == of[i]);
            }
        }
        if exists|i: int| 0 <= i < rest.len() && (#[trigger] rest[i]).contains(o) {
            let i = choose|i: int| 0 <= i < rest.len() && (#[trigger] rest[i]).contains(o);
            assert(of[i + 1] == rest[i]);
        }
        assert(of[0] == one);
    }
}

} // verus!

/// What is wrong with the open values of a module.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        is_all(*m, all@, above@),
    ensures
        r is Ok <==> opens_agree(module_of(*m)),
)]
fn opens_well<'a>(
    m: &'a Module,
    all: &Vec<Vec<Found<'a>>>,
    above: &Vec<Vec<Found<'a>>>,
) -> Result<(), Fault> {
    let mut opens: Vec<Opened<'a>> = Vec::new();
    add_all(&mut opens, all);
    add_all(&mut opens, above);
    proof_decl! { let ghost parts = opened(opens@); }
    if let Some(rule) = &m.alert {
        of_alert(&mut opens, rule);
        proof! { crate::gather::lemma_in_either(parts, alert_opens(alert_of(*rule))); }
    }
    proof_decl! { let ghost most = opened(opens@); }
    bounds(&mut opens, &m.bounds);
    proof! {
        crate::gather::lemma_in_either(most, each_bound(bounds_of(m.bounds)).flatten());
        lemma_opens_agree(*m, all@, above@, opened(opens@));
    }
    match disagrees(&opens) {
        Some((id, says)) => Err(Fault {
            place: Where::Module,
            says,
            name: Some(id.clone()),
        }),
        None => Ok(()),
    }
}

verus! {

/// Whether an open value is one of the alert level's own.
pub open spec fn alert_holds(of: Option<Alert>, o: (Seq<char>, Option<nat>)) -> bool {
    match of {
        Some(rule) => alert_opens(alert_of(rule)).contains(o),
        None => false,
    }
}

/// Whether one is in the lists, the alert level or the bounds.
pub open spec fn in_all(
    m: Module,
    all: Seq<Vec<Found<'_>>>,
    above: Seq<Vec<Found<'_>>>,
    o: (Seq<char>, Option<nat>),
) -> bool {
    ||| lists_hold(all, o)
    ||| lists_hold(above, o)
    ||| alert_holds(m.alert, o)
    ||| each_bound(bounds_of(m.bounds)).flatten().contains(o)
}

/// A bound holds an open value where one of them does.
proof fn lemma_bounds(m: Module, o: (Seq<char>, Option<nat>))
    ensures
        each_bound(bounds_of(m.bounds)).flatten().contains(o) <==> exists|i: int|
            0 <= i < module_of(m).bounds.len() && open_in(
                (#[trigger] module_of(m).bounds[i]).1,
            ).contains(o),
{
    let of = bounds_of(m.bounds);
    let own = each_bound(of);
    assert(module_of(m).bounds == of);
    lemma_flatten(own, o);
    if exists|i: int| 0 <= i < own.len() && (#[trigger] own[i]).contains(o) {
        let i = choose|i: int| 0 <= i < own.len() && (#[trigger] own[i]).contains(o);
        assert(open_in(of[i].1).contains(o));
    }
    if exists|i: int| 0 <= i < of.len() && open_in((#[trigger] of[i]).1).contains(o) {
        let i = choose|i: int| 0 <= i < of.len() && open_in((#[trigger] of[i]).1).contains(o);
        assert(own[i].contains(o));
    }
}

/// A part of a module holds one where a part in its lists does.
proof fn lemma_part_opens(
    m: Module,
    all: Seq<Vec<Found<'_>>>,
    above: Seq<Vec<Found<'_>>>,
    o: (Seq<char>, Option<nat>),
)
    requires
        is_all(m, all, above),
    ensures
        lists_hold(all, o) || lists_hold(above, o) <==> exists|of: formal::Part| #[trigger]
            holds_part(module_of(m), of) && opens_of(of).contains(o),
{
    hide(opens_of);
    let formal_m = module_of(m);
    lemma_lists_hold(all, o);
    lemma_lists_hold(above, o);
    if lists_hold(all, o) {
        let of = choose|of: formal::Part| #[trigger] among(all, of) && opens_of(of).contains(o);
        lemma_holds(formal_m, m.plans, all, above, of);
        assert(holds_part(formal_m, of));
    }
    if lists_hold(above, o) {
        let of = choose|of: formal::Part| #[trigger] among(above, of) && opens_of(of).contains(o);
        lemma_holds(formal_m, m.plans, all, above, of);
        assert(holds_part(formal_m, of));
    }
    if exists|of: formal::Part| #[trigger] holds_part(formal_m, of) && opens_of(of).contains(o) {
        let of = choose|of: formal::Part| #[trigger]
            holds_part(formal_m, of) && opens_of(of).contains(o);
        lemma_holds(formal_m, m.plans, all, above, of);
        assert(among(all, of) || among(above, of));
    }
}

/// The open values of a module are those of its parts, of its alert level and
/// of its bounds.
proof fn lemma_all_opens(
    m: Module,
    all: Seq<Vec<Found<'_>>>,
    above: Seq<Vec<Found<'_>>>,
    o: (Seq<char>, Option<nat>),
)
    requires
        is_all(m, all, above),
    ensures
        holds_open(module_of(m), o) <==> in_all(m, all, above, o),
{
    hide(opens_of);
    hide(holds_part);
    hide(alert_opens);
    hide(alert_of);
    hide(lists_hold);
    lemma_part_opens(m, all, above, o);
    lemma_bounds(m, o);
    assert(module_of(m).alert == match m.alert {
        Some(rule) => Some(alert_of(rule)),
        None => None,
    });
}

/// So those of a module agree where they do.
proof fn lemma_opens_agree(
    m: Module,
    all: Seq<Vec<Found<'_>>>,
    above: Seq<Vec<Found<'_>>>,
    opens: formal::Opens,
)
    requires
        is_all(m, all, above),
        forall|o: (Seq<char>, Option<nat>)| #[trigger]
            opens.contains(o) <==> in_all(m, all, above, o),
    ensures
        opens_agree(module_of(m)) <==> agree(opens),
{
    hide(holds_open);
    hide(in_all);
    assert forall|o: (Seq<char>, Option<nat>)| #[trigger]
        opens.contains(o) <==> holds_open(module_of(m), o) by {
        lemma_all_opens(m, all, above, o);
    }
    assert forall|o: (Seq<char>, Option<nat>)| #[trigger]
        holds_open(module_of(m), o) <==> opens.contains(o) by {
        lemma_all_opens(m, all, above, o);
    }
}

/// Where every part follows its rules, every plan that one names is there.
proof fn lemma_refs_are_there(m: Module, all: Seq<Vec<Found<'_>>>, above: Seq<Vec<Found<'_>>>)
    requires
        is_all(m, all, above),
        parts_hold(module_of(m)),
    ensures
        refs_are_there(module_of(m), all),
        refs_are_there(module_of(m), above),
{
    let formal_m = module_of(m);
    assert forall|lists: Seq<Vec<Found<'_>>>, i: int, name: Seq<char>|
        (lists == all || lists == above) && 0 <= i < lists.len() && #[trigger] refers(
            lists[i]@,
            name,
        ) implies formal_m.plans.contains_key(name) by {
        let k = choose|k: int|
            0 <= k < lists[i]@.len() && part_of((#[trigger] lists[i]@[k]).part) == ref_to(name);
        assert(among(lists, ref_to(name)));
        lemma_holds(formal_m, m.plans, all, above, ref_to(name));
        assert(holds_part(formal_m, ref_to(name)));
        assert(part_holds(formal_m, ref_to(name)));
    }
}

} // verus!

/// Whether a plan is run by itself, with nothing given to it.
#[verus_spec(r =>
    ensures
        r == stands_alone(module_of(*m), name@),
)]
fn is_alone(m: &Module, name: &str) -> bool {
    if name == "main" {
        return true;
    }
    if is_among(&m.once, name) {
        proof! { assert(names_of(m.once).to_set().contains(name@)); }
        return true;
    }
    match &m.alert {
        Some(rule) => is_counted(&rule.guardrails, name),
        None => false,
    }
}

/// Whether a guardrail counts the rows of a plan.
#[verus_spec(r =>
    ensures
        r == exists|i: int| 0 <= i < guardrails_of(*of).len() && (#[trigger] guardrails_of(*of)[i]).2 == Some(name@),
)]
fn is_counted(of: &Vec<(Choice<u64>, Choice<i64>, Option<String>)>, name: &str) -> bool {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            guardrails_of(*of).len() == of@.len(),
            forall|j: int| 0 <= j < i ==> (#[trigger] guardrails_of(*of)[j]).2 != Some(name@),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        proof! { let one = guardrails_of(*of)[i as int]; }
        if let Some(plan) = &of[i].2 {
            if plan.as_str() == name {
                return true;
            }
        }
        i += 1;
    }
    false
}

/// What is wrong with the names that are read.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    with Ghost(refs): Ghost<Seq<Vec<usize>>>
    requires
        is_all(*m, all@, above@),
        module_of(*m).plans.contains_key(entry()),
        module_of(*m).once.subset_of(module_of(*m).plans.dom()),
        module_of(*m).alert matches Some(rule) ==> formed::alert_well(module_of(*m), rule),
        refs_are_there(module_of(*m), all@),
        refs_are_there(module_of(*m), above@),
        refs.len() == m.plans@.len(),
        forall|i: int| 0 <= i < m.plans@.len() ==> are_refs(m.plans@, all@[i]@, (#[trigger] refs[i])@),
        crate::order::is_order(refs, order@),
        order@.len() == refs.len(),
        forall|i: int| 0 <= i < refs.len() ==> order@.contains(#[trigger] (i as usize)),
        match alert_of_module(*m) {
            Some(rule) => owns(roots@) == alert_parts(rule),
            None => roots@.len() == 0,
        },
        above@.len() == roots@.len(),
    ensures
        r is Ok <==> names_are_given(module_of(*m)),
)]
fn names_well<'a>(
    m: &'a Module,
    all: &Vec<Vec<Found<'a>>>,
    roots: &Vec<Own<'a>>,
    above: &Vec<Vec<Found<'a>>>,
    order: &Vec<usize>,
) -> Result<(), Fault> {
    proof_decl! { let ghost formal_m = module_of(*m); }
    proof_with! { Ghost(formal_m), Ghost(refs) }
    let free = free(&m.plans, &m.once, all, order);
    proof_decl! { let ghost map = by_name(m.plans, free@); }
    if let Some(i) = first_open(m, &free) {
        proof! { lemma_not_given(formal_m, m.plans, free@, i as int); }
        return Err(Fault {
            place: Where::Plan(
                i,
                way_to(m, &free, Part::Plan(&m.plans[i].1), &all[i], free[i][0]),
            ),
            says: "a plan reads a name that nothing gives it",
            name: text_of(free[i][0]),
        });
    }
    proof_with! { Ghost(formal_m) }
    let lacking = first_lacking(m, &free, roots, above);
    if let Some((i, n)) = lacking {
        proof! { lemma_alert_lacks(*m, all@, above@, free@, i as int, part_of(roots@[i as int].part), name_of(n)); }
        return Err(Fault {
            place: Where::Alert(i, way_to(m, &free, roots[i].part, &above[i], n)),
            says: "a term of the alert level reads a name that nothing gives it",
            name: text_of(n),
        });
    }
    proof! {
        lemma_none_lacks(*m, roots@, above@, map);
        lemma_given(*m, all@, above@, free@);
    }
    Ok(())
}

/// The first plan that is run by itself and reads a name it doesn't give.
#[verus_spec(r =>
    requires
        free@.len() == m.plans@.len(),
    ensures
        match r {
            Some(i) => i < free@.len() && free@[i as int]@.len() > 0 && stands_alone(module_of(*m), m.plans@[i as int].0@),
            None => forall|j: int| 0 <= j < m.plans@.len() && stands_alone(module_of(*m), (#[trigger] m.plans@[j]).0@)
                ==> free@[j]@.len() == 0,
        },
)]
fn first_open(m: &Module, free: &Vec<Vec<Name<'_>>>) -> Option<usize> {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= m.plans@.len(),
            free@.len() == m.plans@.len(),
            forall|j: int| 0 <= j < i && stands_alone(module_of(*m), (#[trigger] m.plans@[j]).0@) ==> free@[j]@.len() == 0,
        decreases m.plans@.len() - i,
    ))]
    while i < m.plans.len() {
        if !free[i].is_empty() && is_alone(m, &m.plans[i].0) {
            return Some(i);
        }
        i += 1;
    }
    None
}

/// Whether two names are the same: of one kind, with one text.
#[verus_spec]
fn same_name(a: Name<'_>, b: Name<'_>) -> bool {
    match (a, b) {
        (Name::Param(a), Name::Param(b))
        | (Name::Element(a), Name::Element(b))
        | (Name::Side(a), Name::Side(b)) => a.as_str() == b.as_str(),
        _ => false,
    }
}

/// The way to the first part under a root that lacks a name; an empty one when
/// none does. A `ref` lacks what its plan needs: that plan may be given the
/// name on another way to it.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        each_once(first_names(named_plans_of(m.plans))),
        free@.len() == m.plans@.len(),
        forall|name: Seq<char>| #[trigger] refers(all@, name) ==> module_of(*m).plans.contains_key(name),
    ensures
        r@.len() > 0 ==> exists|k: int| 0 <= k < all@.len() && (#[trigger] all@[k]).way@ == r@,
)]
fn way_to<'a>(
    m: &Module,
    free: &Vec<Vec<Name<'a>>>,
    root: Part<'a>,
    all: &Vec<Found<'a>>,
    n: Name<'a>,
) -> Vec<usize> {
    proof_decl! { let ghost formal_m = module_of(*m); }
    let mut k: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= all@.len(),
            each_once(first_names(named_plans_of(m.plans))),
            free@.len() == m.plans@.len(),
            formal_m == module_of(*m),
            forall|name: Seq<char>| #[trigger] refers(all@, name) ==> formal_m.plans.contains_key(name),
        decreases all@.len() - k,
    ))]
    while k < all.len() {
        proof! {
            assert forall|name: Seq<char>| part_of(all@[k as int].part) == #[trigger] ref_to(name)
                implies formal_m.plans.contains_key(name) by {
                assert(refers(all@, name));
            }
            assert(formal_m.plans == named(named_plans_of(m.plans)));
            assert(formal_m.once == names_of(m.once).to_set());
        }
        let mut lacking: Vec<Name<'a>> = Vec::new();
        proof_with! { Ghost(formal_m) }
        add_lacked(&mut lacking, &m.plans, &m.once, free, root, &all[k]);
        let mut i: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= lacking@.len(),
                k < all@.len(),
            decreases lacking@.len() - i,
        ))]
        while i < lacking.len() {
            if same_name(lacking[i], n) {
                let way = all[k].way.clone();
                proof! { assert(way@ =~= all@[k as int].way@); }
                return way;
            }
            i += 1;
        }
        k += 1;
    }
    Vec::new()
}

/// The first of some terms with a part that lacks a name, and the name.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    with Ghost(formal_m): Ghost<means::Module>
    requires
        formal_m == module_of(*m),
        each_once(first_names(named_plans_of(m.plans))),
        refs_are_there(formal_m, above@),
        free@.len() == m.plans@.len(),
        above@.len() == roots@.len(),
    ensures
        match r {
            Some((i, n)) => i < roots@.len()
                && some_lack(formal_m, by_name(m.plans, free@), part_of(roots@[i as int].part), above@[i as int]@, name_of(n)),
            None => forall|j: int, n: given::Name| 0 <= j < roots@.len()
                ==> !#[trigger] some_lack(formal_m, by_name(m.plans, free@), part_of(roots@[j].part), above@[j]@, n),
        },
)]
fn first_lacking<'a>(
    m: &Module,
    free: &Vec<Vec<Name<'a>>>,
    roots: &Vec<Own<'a>>,
    above: &Vec<Vec<Found<'a>>>,
) -> Option<(usize, Name<'a>)> {
    let mut i: usize = 0;
    proof_decl! { let ghost map = by_name(m.plans, free@); }
    proof! {
        assert(formal_m.plans == named(named_plans_of(m.plans)));
        assert(formal_m.once == names_of(m.once).to_set());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= roots@.len(),
            above@.len() == roots@.len(),
            each_once(first_names(named_plans_of(m.plans))),
            formal_m.plans == named(named_plans_of(m.plans)),
            formal_m.once == names_of(m.once).to_set(),
            refs_are_there(formal_m, above@),
            free@.len() == m.plans@.len(),
            map == by_name(m.plans, free@),
            forall|j: int, n: given::Name| 0 <= j < i
                ==> !#[trigger] some_lack(formal_m, map, part_of(roots@[j].part), above@[j]@, n),
        decreases roots@.len() - i,
    ))]
    while i < roots.len() {
        proof! {
            assert forall|name: Seq<char>| #[trigger] refers(above@[i as int]@, name)
                implies formal_m.plans.contains_key(name) by {}
        }
        proof_with! { Ghost(formal_m) }
        let names = lacked(&m.plans, &m.once, free, roots[i].part, &above[i]);
        if !names.is_empty() {
            proof! { assert(holds(names@, name_of(names@[0]))); }
            return Some((i, names[0]));
        }
        proof! {
            assert forall|n: given::Name| !#[trigger] some_lack(formal_m, map, part_of(roots@[i as int].part), above@[i as int]@, n) by {
                assert(!holds(names@, n));
            }
        }
        i += 1;
    }
    None
}

verus! {

/// The alert level of a module, as the module has it.
pub open spec fn alert_of_module(m: Module) -> Option<means::Alert> {
    module_of(m).alert
}

/// Whether some part of a root lacks a name.
pub open spec fn some_lack(
    m: means::Module,
    free: Map<Seq<char>, ISet<given::Name>>,
    root: formal::Part,
    all: Seq<Found<'_>>,
    n: given::Name,
) -> bool {
    exists|k: int| 0 <= k < all.len() && lacks(m, free, root, #[trigger] all[k], n)
}

/// A plan that is run by itself and reads a name it doesn't give.
proof fn lemma_not_given(
    m: means::Module,
    plans: Vec<(String, Plan)>,
    free: Seq<Vec<Name<'_>>>,
    i: int,
)
    requires
        least(m, plans, free),
        0 <= i < free.len(),
        free[i]@.len() > 0,
        stands_alone(m, plans@[i].0@),
    ensures
        !names_are_given(m),
{
    let n = name_of(free[i]@[0]);
    assert(holds(free[i]@, n));
    reveal(least);
    assert forall|other: Map<Seq<char>, ISet<given::Name>>| #[trigger]
        is_free(m, other) implies other[plans@[i].0@].contains(n) by {}
}

/// The same for a term of the alert level.
proof fn lemma_alert_lacks(
    m: Module,
    all: Seq<Vec<Found<'_>>>,
    above: Seq<Vec<Found<'_>>>,
    free: Seq<Vec<Name<'_>>>,
    i: int,
    root: formal::Part,
    n: given::Name,
)
    requires
        is_all(m, all, above),
        refs_are_there(module_of(m), above),
        free.len() == m.plans@.len(),
        least(module_of(m), m.plans, free),
        module_of(m).alert is Some,
        0 <= i < above.len(),
        root == alert_parts(module_of(m).alert->0)[i].0,
        some_lack(module_of(m), by_name(m.plans, free), root, above[i]@, n),
    ensures
        !names_are_given(module_of(m)),
{
    let formal_m = module_of(m);
    let rule = formal_m.alert->0;
    let map = by_name(m.plans, free);
    let k = choose|k: int|
        0 <= k < above[i]@.len() && lacks(formal_m, map, root, #[trigger] above[i]@[k], n);
    let of = part_of(above[i]@[k].part);
    let way = way_of(above[i]@[k].way@);
    assert(alert_roots(alert_parts(rule))[i] == root);
    assert(above[i]@[k].is_at(root));
    assert(part_at(root, way) == Some(of));
    assert forall|other: Map<Seq<char>, ISet<given::Name>>| #[trigger]
        is_free(formal_m, other) implies needs(formal_m, other, of, n) by {
        if given::named(of) != Some(n) {
            let plan = of->Plan_0->Ref_plan;
            assert(of == ref_to(plan));
            assert(refers(above[i]@, plan));
            let j = lemma_number(formal_m, m.plans, plan);
            lemma_by_name(m.plans, free, j);
            assert(holds(free[j]@, n));
            reveal(least);
        }
    }
    assert(!given::given_on(alert_parts(rule)[i].0, way, n));
}

/// What the parts of an alert level lack, its terms do.
proof fn lemma_none_lacks(
    m: Module,
    roots: Seq<Own<'_>>,
    above: Seq<Vec<Found<'_>>>,
    map: Map<Seq<char>, ISet<given::Name>>,
)
    requires
        above.len() == roots.len(),
        match alert_of_module(m) {
            Some(rule) => owns(roots) == alert_parts(rule),
            None => roots.len() == 0,
        },
        forall|j: int, n: given::Name|
            0 <= j < roots.len() ==> !#[trigger] some_lack(
                module_of(m),
                map,
                part_of(roots[j].part),
                above[j]@,
                n,
            ),
    ensures
        forall|j: int, n: given::Name|
            0 <= j < above.len() ==> !#[trigger] some_lack(
                module_of(m),
                map,
                alert_roots(alert_parts(module_of(m).alert->0))[j],
                above[j]@,
                n,
            ),
{
    hide(some_lack);
    hide(alert_parts);
    assert forall|j: int, n: given::Name| 0 <= j < above.len() implies !#[trigger] some_lack(
        module_of(m),
        map,
        alert_roots(alert_parts(module_of(m).alert->0))[j],
        above[j]@,
        n,
    ) by {
        assert(alert_roots(owns(roots))[j] == part_of(roots[j].part));
        assert(!some_lack(module_of(m), map, part_of(roots[j].part), above[j]@, n));
    }
}

/// Where nothing is lacked, every name is given.
proof fn lemma_given(
    m: Module,
    all: Seq<Vec<Found<'_>>>,
    above: Seq<Vec<Found<'_>>>,
    free: Seq<Vec<Name<'_>>>,
)
    requires
        is_all(m, all, above),
        free.len() == m.plans@.len(),
        is_free(module_of(m), by_name(m.plans, free)),
        module_of(m).plans.contains_key(entry()),
        module_of(m).once.subset_of(module_of(m).plans.dom()),
        module_of(m).alert matches Some(rule) ==> formed::alert_well(module_of(m), rule),
        forall|j: int|
            0 <= j < m.plans@.len() && stands_alone(module_of(m), (#[trigger] m.plans@[j]).0@)
                ==> free[j]@.len() == 0,
        forall|j: int, n: given::Name|
            0 <= j < above.len() ==> !#[trigger] some_lack(
                module_of(m),
                by_name(m.plans, free),
                alert_roots(alert_parts(module_of(m).alert->0))[j],
                above[j]@,
                n,
            ),
    ensures
        names_are_given(module_of(m)),
{
    let formal_m = module_of(m);
    let map = by_name(m.plans, free);
    assert forall|plan: Seq<char>, n: given::Name| stands_alone(formal_m, plan) implies !(
    #[trigger] map[plan].contains(n)) by {
        assert(formal_m.plans.contains_key(plan));
        let j = lemma_number(formal_m, m.plans, plan);
        lemma_by_name(m.plans, free, j);
        assert(free[j]@.len() == 0);
        assert(!holds(free[j]@, n));
    }
    if let Some(rule) = formal_m.alert {
        let roots = alert_roots(alert_parts(rule));
        assert forall|i: int, way: formal::Way, n: given::Name|
            #![trigger given::given_on(alert_parts(rule)[i].0, way, n)]
            0 <= i < alert_parts(rule).len() implies match part_at(alert_parts(rule)[i].0, way) {
            Some(of) => needs(formal_m, map, of, n) ==> given::given_on(
                alert_parts(rule)[i].0,
                way,
                n,
            ),
            None => true,
        } by {
            assert(roots[i] == alert_parts(rule)[i].0);
            if let Some(of) = part_at(roots[i], way) {
                assert(has(above[i]@, way));
                let k = choose|k: int|
                    0 <= k < above[i]@.len() && way_of((#[trigger] above[i]@[k]).way@) == way;
                assert(above[i]@[k].is_at(roots[i]));
                assert(!some_lack(formal_m, map, roots[i], above[i]@, n));
                assert(!lacks(formal_m, map, roots[i], above[i]@[k], n));
            }
        }
    }
}

} // verus!

/// Whether every plan that `once` names is there; else the name of the first
/// that isn't.
#[verus_spec(r =>
    ensures
        r is None <==> module_of(*m).once.subset_of(module_of(*m).plans.dom()),
)]
fn not_there(m: &Module) -> Option<&String> {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= m.once@.len(),
            forall|j: int| 0 <= j < i ==> module_of(*m).plans.contains_key(#[trigger] names_of(m.once)[j]),
        decreases m.once@.len() - i,
    ))]
    while i < m.once.len() {
        if !has_plan(&m.plans, &m.once[i]) {
            proof! { assert(module_of(*m).once.contains(names_of(m.once)[i as int])); }
            return Some(&m.once[i]);
        }
        i += 1;
    }
    None
}

/// Checks a module against every rule of "Validity" that its form alone does
/// not hold it to: `Ok` exactly when the formal definition calls it well
/// formed. How deep the module nests is not checked: see [`Module`].
///
/// # Errors
///
/// The first rule that the module breaks, and where.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    ensures
        r is Ok <==> named_once(*m) && well_formed(module_of(*m)),
)]
pub fn check(m: &Module) -> Result<(), Fault> {
    if !plans_once(&m.plans) {
        return Err(whole("two plans have one name"));
    }
    if !tokenizers_once(&m.tokenizers) {
        return Err(whole("two tokenizers have one name"));
    }
    if !has_plan(&m.plans, "main") {
        return Err(whole("a module needs a plan `main`"));
    }
    if let Some(name) = not_there(m) {
        return Err(Fault {
            place: Where::Module,
            says: "`once` names a plan that is not there",
            name: Some(name.clone()),
        });
    }
    let all = of_plans(&m.plans);
    let roots = roots_of_alert(&m.alert);
    let above = of_parts(&roots);
    parts_well(m, &all, &above)?;
    if let Some(rule) = &m.alert {
        alert_well(m, rule)?;
    }
    opens_well(m, &all, &above)?;
    let refs = refs(&m.plans, &all);
    proof! {
        lemma_refs_are_there(*m, all@, above@);
        assert(m.plans@.len() == m.plans.len());
    }
    let Some(order) = order(&refs) else {
        proof! { lemma_no_heights(module_of(*m), m.plans, all@, refs@); }
        return Err(whole("a plan refers to itself, by way of others or not"));
    };
    proof! { lemma_heights(module_of(*m), m.plans, all@, refs@, order@); }
    proof_with! { Ghost(refs@) }
    names_well(m, &all, &roots, &above, &order)
}
