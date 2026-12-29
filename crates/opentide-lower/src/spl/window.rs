//! The window that the terms of a search set: from when to when its events are read, and what
//! `_index_earliest` and `_index_latest` hold beside it.

use super::Lowering;
use super::plain::{Search, When};
use super::search::arrival;
use super::table::Table;
use super::time::characters;
use crate::form::{Constant, Op, Predicate, Reach, Term};

use super::expression::is;

/// Whether a text is `0`, `00` and so on, which "indicates that time is not used".
fn all_time(of: &str) -> bool {
    let all = characters(of);
    !all.is_empty() && all.iter().all(|c| *c == '0')
}

/// Whether a word of the window is one that is read.
fn is_known(word: &str) -> bool {
    matches!(
        word,
        "earliest" | "latest" | "_index_earliest" | "_index_latest"
    )
}

/// The term of a word that counts: in `search` the value that is greatest as a text, in
/// `tstats` the last one (measured).
fn counted<'t>(times: &'t [When], word: &str, last: bool) -> Option<&'t When> {
    let mut best: Option<&When> = None;
    for here in times {
        if here.word != word {
            continue;
        }
        match best {
            Some(other) if !last && other.value > here.value => {}
            _ => best = Some(here),
        }
    }
    best
}

impl Lowering<'_> {
    /// The events in the window that `earliest=` and `latest=` set, for `search` or `tstats`, once
    /// the other terms are read.
    // unproved(pending #5244)
    pub(super) fn window(&mut self, table: Table, of: &Search, tstats: bool) -> Table {
        let inside: Vec<String> = std::mem::take(&mut self.timed)
            .into_iter()
            .map(|(text, _)| text)
            .collect();
        let (indexed, written): (Vec<&When>, Vec<&When>) =
            of.times.iter().partition(|t| arrival(t).is_some());
        let latest = counted(&of.times, "latest", tstats);
        let earliest = counted(&of.times, "earliest", tstats);
        let replaced = !inside.is_empty() || written.iter().any(|t| !is_known(&t.word));
        let unmeasured = tstats && earliest.is_some() && latest.is_some_and(|t| all_time(&t.value));
        let (from, to) = if replaced || unmeasured {
            // What the others set, and those within the condition, and what they leave of these
            // two, only Splunk can say.
            let end = |name| Some(Self::unsaid(name, &written, &inside));
            (end("earliest"), end("latest"))
        } else {
            let zero = |t: &When| all_time(&t.value);
            let from = earliest.and_then(|t| match (zero(t), tstats) {
                (false, _) => Some(self.end(t)),
                (true, true) => None,
                (true, false) => Some(Term::constant(Constant::Missing)),
            });
            let to = match latest {
                Some(t) if tstats && zero(t) => Some(Term::constant(Constant::Missing)),
                Some(t) => Some(self.end(t)),
                None => earliest.and_then(|t| match (zero(t), tstats) {
                    (true, _) => None,
                    (false, true) => Some(Term::constant(Constant::Missing)),
                    (false, false) => Some(Term::now()),
                }),
            };
            (from, to)
        };
        let table = match (from, to) {
            (None, None) => table,
            // The run's end still holds where a start alone is written.
            (Some(from), None) => {
                table.with(|plan| plan.window_of(Reach::Between(from, Term::edge(false))))
            }
            (from, Some(to)) => {
                let from = from.unwrap_or_else(|| Term::constant(Constant::Missing));
                table.with(|plan| plan.window_of(Reach::Between(from, to)))
            }
        };
        // Those of the time an event was indexed hold beside it, each of them (measured).
        let mut all = Vec::new();
        for one in indexed {
            let op = if arrival(one) == Some(true) {
                Op::Ge
            } else {
                Op::Lt
            };
            let bound = self.end(one);
            let test = Predicate::some_of(vec![
                Predicate::not(Predicate::present(bound.again())),
                is(table.read("_indextime"), op, bound),
            ]);
            all.push(test.at(one.at.span, &one.at.via));
        }
        if all.is_empty() {
            return table;
        }
        table.with(|plan| plan.filter(Predicate::all(all)))
    }
}
