//! `summarize` with expressions around its aggregates (#5243). What the proof is said of is in
//! `kql::around::rounds`.
//!
//! Verus: pending #5243

use vstd::prelude::*;

use super::asks::{Asks, Which, argument, percent};
use super::grouped::{percent_title, title_of};
#[cfg(verus_keep_ghost)]
use crate::kql::around::percentiles::percentile_said;
#[cfg(verus_keep_ghost)]
use crate::kql::around::rounds::title_said;
#[cfg(verus_keep_ghost)]
use crate::kql::extended::item_value;
#[cfg(verus_keep_ghost)]
use crate::kql::meaning::tables::grouped::percent_name;
use crate::kql::tree::{Argument, Expr, Gives, Item, Of, Says, Stands};

verus! {

/// Whether these are the columns of an unnamed `percentiles`, each asked alone under the name
/// that Kusto gives it.
pub(super) open spec fn are_percentiles(it: Item, asks: Seq<(String, Asks<'_>)>) -> bool {
    &&& it.gives is Unnamed
    &&& item_value(it).says matches Says::Call(c) && c.name@ == "percentiles"@ && c.args@.len() >= 2
        && title_said(c) is Some && asks.len() == c.args@.len() - 1 && forall|i: int|
        0 <= i < asks.len() ==> {
            &&& percentile_said(c, i) == Some((#[trigger] asks[i]).1.said())
            &&& asks[i].0@ == "percentile_"@ + title_said(c)->0 + "_"@ + percent_name(c, i + 1)
        }
}

} // verus!

/// The columns of an unnamed `percentiles` whose numbers are all told.
#[verus_spec(r =>
    ensures
        r matches Some(asks) ==> are_percentiles(*of, asks@),
)]
#[expect(
    dead_code,
    reason = "the walk of `summarize` with expressions is not wired yet (#5243)"
)]
#[expect(clippy::collapsible_if, reason = "Verus reads no `let` chain")]
pub(super) fn percentiles_of(of: &Item) -> Option<Vec<(String, Asks<'_>)>> {
    let Gives::Unnamed(value) = &of.gives else {
        return None;
    };
    let Says::Call(call) = &value.says else {
        return None;
    };
    if let Stands::Let(one) = &call.stands {
        if let Of::Function(_) = &one.of {
            return None;
        }
    }
    if call.name.as_str() != "percentiles" || call.args.len() < 2 {
        return None;
    }
    let title = title_of(call)?;
    let read: &Expr = argument(call, 0)?;
    let mut asks: Vec<(String, Asks<'_>)> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= call.args@.len() - 1,
            call.args@.len() >= 2,
            call.name@ == "percentiles"@,
            title_said(*call) == Some(title@),
            crate::kql::grouped::argument_at(*call, 0) == Some(*read),
            asks@.len() == i,
            forall|j: int| 0 <= j < i ==> percentile_said(*call, j) == Some((#[trigger] asks@[j]).1.said()),
            forall|j: int| 0 <= j < i ==> (#[trigger] asks@[j]).0@ == "percentile_"@ + title@ + "_"@ + percent_name(*call, j + 1),
        decreases call.args@.len() - i,
    ))]
    while i < call.args.len() - 1 {
        let at = i + 1;
        let number = percent(call, at)?;
        let Argument::Of(said) = &call.args[at] else {
            return None;
        };
        let place = u32::try_from(at).ok()?;
        let mut name = String::new();
        name.push_str("percentile_");
        name.push_str(title);
        name.push('_');
        name.push_str(&percent_title(said, place));
        proof! {
            reveal_strlit("percentile_");
            reveal_strlit("_");
            assert(name@ =~= "percentile_"@ + title@ + "_"@ + percent_name(*call, at as int));
        }
        let one = Asks {
            which: Which::Percentile,
            call,
            value: Some(read),
            test: None,
            most: 0,
            stated: false,
            percent: Some(number),
        };
        asks.push((name, one));
        i += 1;
    }
    Some(asks)
}
