//! A correlation, as a count over a time frame or as a sequence.
//!
//! Each rule that it names gives rows. A `map` over them sets the columns a node here reads, all
//! named `sigma::…` so that none is a field of an event: the keys, the counted values, the rule's
//! number and, over another correlation, the time.
//!
//! What a correlation means is `correlated`; what each part here says of the rows is `says`, and
//! that the whole finds what the correlation means is proved in [`plan`].

mod given;
mod meets;
#[cfg(verus_keep_ghost)]
pub mod says;
mod sequence;
#[cfg(verus_keep_ghost)]
mod sequence_node;
#[cfg(verus_keep_ghost)]
mod sequence_plan;
#[cfg(verus_keep_ghost)]
mod sequence_rows;
mod windows;

use opentide_sigma::rule::{Correlation, Word};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::correlated::{has_meaning, span};
use super::{Rules, boxed, everything, unknown};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Boxed, Choice, Duration, Plan, Term, Why};
#[cfg(verus_keep_ghost)]
use crate::made::says_term;
use crate::session::Session;
use crate::words::{BoxRows, MissingKey};
use meets::only_all;
#[cfg(verus_keep_ghost)]
use opentide_semantics::form;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;

/// The column of a key.
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r@ == says::by_column(field@),
)]
fn by(field: &str) -> String {
    format!("sigma::by::{field}")
}

/// The column of a counted value.
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r@ == says::value_column(field@),
)]
fn counted(field: &str) -> String {
    format!("sigma::value::{field}")
}

/// When a row happened, where it may be a correlation's.
#[verus_verify]
const TIME: &str = "sigma::time";
/// The times of the first and the last event of a correlation that another one names.
#[verus_verify]
const FIRST: &str = "sigma::first";
#[verus_verify]
const LAST: &str = "sigma::last";
/// Which rule a row is of.
#[verus_verify]
const RULE: &str = "sigma::rule";

/// Why a correlation is a box.
#[verus_verify]
struct Not(&'static str, Why);

type Read<T> = Result<T, Not>;

/// A correlation with everything it needs.
#[verus_verify]
struct Whole<'c> {
    of: &'c Correlation,
    kind: &'c str,
    within: Duration,
    /// Whether a rule it names is a correlation.
    nested: bool,
    /// Whether another correlation names it.
    inner: bool,
}

/// The rows of a correlation with the numbers that its condition compares.
#[verus_verify]
struct Rows {
    plan: Plan,
    /// The columns of the numbers for each reading: every one of the first list, or of the second.
    counts: Vec<Vec<String>>,
}

verus! {

/// Whether a correlation is read right: what the parts of its lowering may take as given.
spec fn is_whole(of: Whole<'_>, rules: super::correlated::Rules) -> bool {
    let c = *of.of;
    &&& c.kind matches Some(kind) && kind.text@ == of.kind@
    &&& c.rules@.len() > 0
    &&& span(c) == Some(of.within.0 as int)
    &&& of.nested == says::nests(rules, c)
}

/// The names of the columns of some numbers.
spec fn names_of(counts: Seq<Vec<String>>) -> Seq<Seq<Text>> {
    counts.map_values(|names: Vec<String>| names@.map_values(|name: String| name@))
}

/// Whether some words are those of a list, each once by its text.
spec fn are_once(once: Seq<&Word>, of: Seq<Word>) -> bool {
    &&& forall|i: int| 0 <= i < once.len() ==> of.contains(*#[trigger] once[i])
    &&& forall|i: int|
        0 <= i < of.len() ==> exists|j: int|
            0 <= j < once.len() && (#[trigger] once[j]).text@ == (#[trigger] of[i]).text@
    &&& forall|i: int, j: int|
        0 <= i < j < once.len() ==> (#[trigger] once[i]).text@ != (#[trigger] once[j]).text@
}

} // verus!

/// The rows of a correlation.
// unproved(pending #5248): the plans of the rules that it names have no contract yet
pub(super) fn lower(rules: &mut Rules<'_>, session: &mut Session<'_>, of: &Correlation) -> Plan {
    let mut inputs: Vec<Plan> = Vec::with_capacity(of.rules.len());
    for word in &of.rules {
        inputs.push(rules.reference(session, word));
    }
    let kept: Vec<Plan> = inputs.iter().map(Plan::again).collect();
    let made = plan(rules, session, of, rules.open.len() > 1, inputs);
    let (at, via) = (session.place(of.at), session.via());
    match made {
        Ok(plan) => plan.at(at, via),
        Err(_) if kept.is_empty() => {
            boxed(session, "correlation", Why::Unresolved, everything(), of.at)
        }
        Err(Not(name, why)) => {
            Plan::boxed(Boxed::new(name, why, Vec::new()), kept, BoxRows::Any).at(at, via)
        }
    }
}

/// The plan of a correlation over those of its rules, where it has a meaning.
#[verus_verify(external_body)]
#[verus_spec(r =>
    requires
        inputs@.len() == of.rules@.len(),
    ensures
        r is Ok <==> has_meaning(rules.said(), *of),
        r matches Ok(made) ==> says::finds(rules.said(), *of, inner, inputs@, made),
)]
fn plan(
    rules: &Rules<'_>,
    session: &Session<'_>,
    of: &Correlation,
    inner: bool,
    inputs: Vec<Plan>,
) -> Read<Plan> {
    let whole = read(rules, of, inner)?;
    let near = matches!(whole.kind, "temporal" | "temporal_ordered");
    let plain = of.condition.as_ref().is_none_or(|c| c.fields.is_empty());
    if near
        && plain
        && of
            .condition
            .as_ref()
            .is_none_or(|c| only_all(c, of.rules.len()))
    {
        return Ok(whole.sequence(whole.inputs(rules, inputs)?));
    }
    let mut inputs = whole.inputs(rules, inputs)?;
    let input = match (inputs.pop(), inputs.is_empty()) {
        (Some(one), true) => one,
        (last, _) => {
            inputs.extend(last);
            Plan::union(inputs)
        }
    };
    whole.meets(session, whole.numbers(input)?)
}

#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r is Ok <==> of.kind is Some && of.unread is None && of.rules@.len() > 0 && span(*of)
            is Some,
        r matches Ok(whole) ==> is_whole(whole, rules.said()) && whole.of == of && whole.inner
            == inner,
)]
fn read<'c>(rules: &Rules<'_>, of: &'c Correlation, inner: bool) -> Read<Whole<'c>> {
    let kind = of
        .kind
        .as_ref()
        .ok_or(Not("correlation", Why::Unresolved))?;
    if of.unread.is_some() || of.rules.is_empty() {
        return Err(Not("correlation", Why::Unresolved));
    }
    let span = of
        .timespan
        .as_ref()
        .ok_or(Not("correlation.timespan", Why::Unresolved))?;
    let seconds = match span.unit {
        's' => 1,
        'm' => 60,
        'h' => 3_600,
        'd' => 86_400,
        'w' => 604_800,
        // A twelfth of a mean year of the Gregorian calendar, and the year, as pySigma has them.
        'M' => 2_629_746,
        'y' => 31_556_952,
        _ => return Err(Not("correlation.timespan", Why::Unsupported)),
    };
    let within = span
        .count
        .checked_mul(seconds)
        .filter(|s| *s > 0 && s.checked_mul(1_000_000_000).is_some())
        .ok_or(Not("correlation.timespan", Why::Unsupported))?;
    Ok(Whole {
        of,
        kind: &kind.text,
        within: Duration::seconds(within),
        nested: of.rules.iter().any(|word| rules.is_correlation(word)),
        inner,
    })
}

impl Whole<'_> {
    /// The keys, each once.
    #[verus_spec(r =>
        ensures
            are_once(r@, self.of.group_by@),
    )]
    fn keys(&self) -> Vec<&Word> {
        once_each(&self.of.group_by)
    }

    /// The column with the time of a row.
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            r@ == if self.nested { "sigma::time"@ } else { "$time"@ },
    )]
    fn time_column(&self) -> &'static str {
        if self.nested { TIME } else { "$time" }
    }

    /// The time of a row.
    // unproved(pending #5248)
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            forall|x: means::Term| #[trigger] says_term(r.formal(), x) ==> x == means::Term::Field(
                if self.nested { "sigma::time"@ } else { "$time"@ },
                None,
            ),
    )]
    fn time(&self) -> Term {
        Term::field(self.time_column(), None)
    }
}

/// Some names without repeats.
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        are_once(r@, of@),
)]
fn once_each(of: &[Word]) -> Vec<&Word> {
    let mut all: Vec<&Word> = Vec::with_capacity(of.len());
    for word in of {
        if !all.iter().any(|w| w.text == word.text) {
            all.push(word);
        }
    }
    all
}

/// What a row without a key does.
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        exists|why: crate::form::Unknown| #[trigger]
            why.name() == "sigma:"@ + "missing_key"@ && r.formal() == crate::made::open_json(
                why,
                opentide_semantics::json::Json::List(
                    seq![MissingKey::Drop.formal(), MissingKey::Same.formal()],
                ),
            ),
        form::option::<MissingKey>(r.formal()) matches Some(c) ==> c == means::Choice::Open(
            means::Open {
                id: "sigma:"@ + "missing_key"@,
                candidates: Some(seq![MissingKey::Drop, MissingKey::Same]),
            },
        ),
)]
fn missing_key() -> Choice<MissingKey> {
    Choice::open(&unknown("missing_key"), MissingKey::Drop, MissingKey::Same)
}
