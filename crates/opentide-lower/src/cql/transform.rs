//! Stages that set, rename, drop and order columns and rows.
//!
//! Verus: pending #5245

use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Scope};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::cast;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Value};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::Fraction;

use crate::esql::value::stored;
#[cfg(verus_keep_ghost)]
use crate::form::Value as Part;
use crate::form::{
    Choice, Constant, From, Keys, Limit, Order, Plan, Predicate, Term, Unknown, Why,
};
#[cfg(verus_keep_ghost)]
use crate::made::{Reads, each, says_plan, says_term};
use crate::placed;
use crate::profile::Profile;
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, ground, has_plans};
#[cfg(verus_keep_ghost)]
use crate::told::{lemma_constant_is, worth};
use crate::words::{Dir, Kind as Cast, Place};
use vstd::prelude::*;

use super::filter::RAW;
#[cfg(verus_keep_ghost)]
use super::flow::maps::{lemma_sets, says_map};
#[cfg(verus_keep_ghost)]
use super::flow::sort_reads;
#[cfg(verus_keep_ghost)]
use super::flow::sort_terms::{self, lemma_picks_word, picks};
#[cfg(verus_keep_ghost)]
use super::flow::{
    self, asked, sort_keep, sort_keys, sort_made, sort_names, sort_nodes, sort_ready, sorts, sound,
    ways,
};
#[cfg(verus_keep_ghost)]
use super::lemma_columns_of;
#[cfg(verus_keep_ghost)]
use super::meaning::{self, Asked};
use super::names::Names;
#[cfg(verus_keep_ghost)]
use super::stages::digits;
use super::values::plain_pattern;
use super::{Columns, Event, Flow, KEPT, Lowerer};
use opentide_cql::reading::{Arg, Assignment, Call, Kind};

/// The columns a module keeps through a `project`: the event's own.
pub(super) const EVENT: [&str; 4] = ["$time", "$arrived", "$id", "$source"];

/// The field that stands in for it where an event has none.
const INGESTED: &str = "@ingesttimestamp";

/// The field that orders events, and the column that holds it.
#[verus_verify]
const TIMESTAMP: &str = "@timestamp";
#[verus_verify]
const TIME: &str = "$time";

/// How many rows `sort()`, `head()`, `tail()` and `table()` keep unless told.
const ROWS: u32 = 200;

/// The most they keep, which `limit=max` asks for.
const MOST_ROWS: u32 = 200_000;

/// The functions that read which order the rows stand in, in lower case.
pub(super) const READ_ORDER: [&str; 6] = [
    "head",
    "tail",
    "accumulate",
    "neighbor",
    "partition",
    "sliding",
];

/// A field that a query orders rows by.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone)]
pub(super) struct By {
    pub field: String,
    pub descending: bool,
    /// Whether the values are compared as numbers.
    pub number: bool,
}

/// What the profile says of a value nobody states.
// Trusted, with no claim: a sentence of the profile, for a person.
#[verus_verify(external_body)]
fn because(profile: &Profile, name: &str) -> String {
    profile.unknown(name).reason
}

/// The column of one key: the module's own, which no query can name.
#[verus_spec(r =>
    ensures
        r@ == sort_names::order_name(n as nat),
)]
fn order_column(n: usize) -> String {
    let mut name = "$order".to_owned();
    push_digits(&mut name, n);
    name
}

/// Writes the digits of a number behind a text.
#[verus_spec(
    ensures
        final(out)@ == old(out)@ + digits(n as nat),
    decreases n,
)]
fn push_digits(out: &mut String, n: usize) {
    if n >= 10 {
        push_digits(out, n / 10);
    }
    let digit = match n % 10 {
        0 => "0",
        1 => "1",
        2 => "2",
        3 => "3",
        4 => "4",
        5 => "5",
        6 => "6",
        7 => "7",
        8 => "8",
        _ => "9",
    };
    out.push_str(digit);
    proof! {
        reveal_strlit("0");
        reveal_strlit("1");
        reveal_strlit("2");
        reveal_strlit("3");
        reveal_strlit("4");
        reveal_strlit("5");
        reveal_strlit("6");
        reveal_strlit("7");
        reveal_strlit("8");
        reveal_strlit("9");
        let last = seq![(('0' as u32) + (n as nat % 10)) as u32 as char];
        assert(digit@ =~= last);
        assert(final(out)@ =~= old(out)@ + digits(n as nat));
    }
}

/// How the values of a column are compared.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Compared {
    /// As texts.
    Texts,
    /// As numbers, and those that are none as texts.
    Mixed,
    /// As the numbers or the times that all of them are.
    AsTheyAre,
}

/// What rows are ordered by: a column of the module's own, which nothing that a
/// query writes or drops can change.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug)]
pub(super) struct SortKey {
    /// The field it was read from.
    pub field: String,
    pub column: String,
    pub descending: bool,
    pub compared: Compared,
    /// Whether every row has it.
    pub present: bool,
}

verus! {

impl SortKey {
    /// The column, whether descending, how it is compared, and whether every row has
    /// it.
    pub closed spec fn says(self) -> (Seq<char>, bool, Compared, bool) {
        (self.column@, self.descending, self.compared, self.present)
    }
}

} // verus!

#[verus_verify]
impl Clone for SortKey {
    #[verus_spec(r =>
        ensures
            r.says() == self.says(),
    )]
    fn clone(&self) -> Self {
        Self {
            field: self.field.clone(),
            column: self.column.clone(),
            descending: self.descending,
            compared: self.compared,
            present: self.present,
        }
    }
}

impl Lowerer<'_> {
    /// `field := expression`.
    pub(super) fn assignment_step(
        &mut self,
        assignment: &Assignment,
        flow: &mut Flow,
        at: ByteSpan,
    ) {
        let Some(name) = assignment
            .field
            .literal()
            .filter(|name| flow.cols.free(name))
        else {
            return self.opaque(flow, at, ":=", Why::Unsupported);
        };
        // A function that is a stage writes the column itself.
        if let Kind::Call(call) = &assignment.value.is {
            let mut call = call.clone();
            let value = self.function_value(&call, &flow.cols).is_some()
                || self.call_test(&call, &flow.cols).is_some();
            if !value && call.get("as").is_none() {
                let to = (*assignment.field).clone();
                call.stray |= call
                    .function()
                    .is_none_or(|f| !f.parameters.iter().any(|p| p.name == "as"));
                // Its page assigns it to a name, and shows the result under
                // the function's own.
                call.stray |= call.name == "array:reduceColumn";
                call.args.push(("as".to_owned(), to));
                return self.run(&call, flow, at);
            }
        }
        let (value, number) = self.valued(&assignment.value, &flow.cols);
        self.set(flow, at, &name, value, number);
    }

    /// `rename()`, of one field or of pairs.
    pub(super) fn rename(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) {
        let Some(pairs) = self.renames(call) else {
            return self.box_call(call, flow, at);
        };
        for (old, new) in pairs {
            if old == new {
                self.s
                    .leave_out(at, "a field renamed to its own name stays as it is");
                continue;
            }
            let (value, numeric) = self.read(&old, &flow.cols, at);
            let kept = self.read(&new, &flow.cols, at).0;
            let value = self.at(Term::call("coalesce", vec![value, kept]), at);
            flow.cols.set(&new, numeric);
            let dropped = stored(&old);
            let new = stored(&new);
            self.node(flow, at, |plan| plan.map(vec![(new, value)]));
            self.node(flow, at, |plan| plan.without(vec![dropped]));
            flow.cols.drop(&old);
        }
    }

    fn renames(&self, call: &Call) -> Option<Vec<(String, String)>> {
        if !call.only(&["field", "as"]) {
            return None;
        }
        if call.get("as").is_some() {
            let old = match call.all("field").as_slice() {
                [one] => one.literal()?,
                _ => return None,
            };
            let new = call.literal("as")?;
            return Some(vec![(old, new)]);
        }
        let field = call.get("field")?;
        let elements = field.elements();
        let pair = |of: &[Arg]| match of {
            [old, new] => Some((old.literal()?, new.literal()?)),
            _ => None,
        };
        if elements.iter().all(|e| e.literal().is_some()) {
            return pair(&elements).map(|p| vec![p]);
        }
        elements.iter().map(|e| pair(&e.elements())).collect()
    }

    /// The names written for a parameter that takes several, none a pattern.
    fn names(&self, call: &Call, parameter: &str) -> Option<Vec<String>> {
        call.all(parameter)
            .iter()
            .map(|a| a.literal().filter(|n| !n.contains('*')))
            .collect()
    }

    pub(super) fn drop_columns(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) {
        let names = self
            .names(call, "fields")
            .filter(|n| !n.is_empty() && call.args.iter().all(|(p, _)| p == "fields"));
        let Some(names) = names else {
            return self.box_call(call, flow, at);
        };
        let mut dropped = Vec::new();
        for name in &names {
            if flow.cols.lists.contains(name) {
                self.s
                    .leave_out(at, "an array has no field of its own name to drop");
            } else {
                flow.cols.drop(name);
                dropped.push(stored(name));
            }
        }
        if !dropped.is_empty() {
            self.node(flow, at, |plan| plan.without(dropped));
        }
    }

    /// Only these columns, and the event's own.
    fn only(&mut self, flow: &mut Flow, at: ByteSpan, names: Vec<String>) {
        for name in &names {
            self.wants(name, &flow.cols);
        }
        self.closes(&flow.cols);
        flow.cols.open.clear();
        // An element of an array that is one column becomes a column, and so does
        // what is of the event itself. The array has no field of its own name.
        let anew = |n: &String| {
            let of_the_event = matches!(n.as_str(), "@id" | "@ingesttimestamp");
            flow.cols.in_list(n)
                || of_the_event && !flow.cols.changed && !flow.cols.made.contains(n)
        };
        let set: Vec<(String, (Term, bool))> = names
            .iter()
            .filter(|n| anew(n))
            .map(|n| (n.clone(), self.read(n, &flow.cols, at)))
            .collect();
        let names: Vec<String> = names
            .iter()
            .filter(|n| !flow.cols.lists.contains(n) && !anew(n))
            .cloned()
            .collect();
        let kept = Names::of_all(&names);
        flow.cols.made.keep(&kept);
        flow.cols.numbers.keep(&kept);
        flow.cols.present.keep(&kept);
        flow.cols.lists = Names::new();
        for (name, (_, numeric)) in &set {
            flow.cols.set(name, *numeric);
        }
        let set = set
            .into_iter()
            .map(|(name, (term, _))| (stored(&name), term))
            .collect();
        flow.cols.no_time |= !names.iter().any(|n| n == TIMESTAMP);
        flow.cols.changed = true;
        let kept = (flow.cols.event == Event::Kept).then_some(KEPT);
        let sorted = flow.cols.sorted.iter().map(|key| key.column.as_str());
        let own = EVENT.iter().copied().chain(kept);
        let own = own.chain(sorted.filter(|column| *column != TIME));
        let keep = names.iter().map(|name| stored(name));
        let keep = keep.chain(own.map(str::to_owned)).collect();
        self.node(flow, at, |plan| plan.project(set, keep));
    }

    pub(super) fn select(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) {
        let names = self
            .names(call, "fields")
            .filter(|n| !n.is_empty() && call.args.iter().all(|(p, _)| p == "fields"));
        match names {
            Some(names) => self.only(flow, at, names),
            None => self.box_call(call, flow, at),
        }
    }

    /// `default()`: a value for each field that has none.
    pub(super) fn default_value(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) {
        let names = self.names(call, "field");
        let empty = call.flag("replaceEmpty", false);
        let value = call.get("value").cloned();
        let (Some(names), Some(empty), Some(value), true) = (
            names,
            empty,
            value,
            call.only(&["field", "value", "replaceEmpty"]),
        ) else {
            return self.box_call(call, flow, at);
        };
        if names.is_empty() {
            return self.box_call(call, flow, at);
        }
        for name in names {
            let (value, number) = self.argued(&value, &flow.cols);
            let (old, numeric) = self.read(&name, &flow.cols, at);
            let term = Term::call("coalesce", vec![old, value]);
            let term = if empty {
                term.with("empty", true)
            } else {
                term
            };
            let term = self.at(term, at);
            flow.cols.set(&name, numeric && number);
            self.node(flow, at, |plan| plan.map(vec![(stored(&name), term)]));
        }
    }

    /// `splitString()` without `index`: a list, which `split()` may take apart.
    pub(super) fn split_list(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) {
        let by = call.literal("by").and_then(|by| plain_pattern(&by));
        let field = match call.get("field") {
            Some(field) => field.literal(),
            None => Some(RAW.to_owned()),
        };
        let column = call.output();
        let (Some(by), Some(field), Some(column), true) =
            (by, field, column, call.only(&["field", "by", "as"]))
        else {
            return self.box_call(call, flow, at);
        };
        let read = self.read(&field, &flow.cols, at).0;
        let by = self.at(Term::text(&by), at);
        let parts = self.at(Term::call("split", vec![read, by]), at);
        flow.cols.set(&column, false);
        flow.cols.lists.insert(column.clone());
        self.node(flow, at, |plan| plan.map(vec![(stored(&column), parts)]));
    }

    /// The order an earlier stage left, or its reverse. `None` where the rows no
    /// longer have what they were ordered by.
    #[verus_spec(r =>
        ensures
            r is None <==> flow.cols.kept().2,
            r matches Some(o) ==> sorts::order_says(
                self.plans(),
                self.query@,
                flow.cols.layout(),
                o.0@,
                flow.cols.kept().1,
                reverse,
                |g: Ground, row: Record| true,
                sorts::column_reads(flow.cols.kept().1),
            ),
    )]
    pub(super) fn order_of(&self, flow: &Flow, at: ByteSpan, reverse: bool) -> Option<Order> {
        if flow.cols.lost {
            return None;
        }
        let mut order = Vec::new();
        proof_decl! {
            let ghost (plans, query, cols) = (self.plans(), self.query@, flow.cols.layout());
            let ghost ways = flow.cols.kept().1;
            let ghost reads = sorts::column_reads(ways);
            let ghost all = |g: Ground, row: Record| true;
        }
        proof! {
            sorts::lemma_no_keys(plans, query, cols, reverse, all);
            assert(ways.take(0) =~= Seq::empty());
            assert(reads.take(0) =~= Seq::empty());
        }
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= flow.cols.sorted@.len(),
                ways == flow.cols.kept().1,
                ways.len() == flow.cols.sorted@.len(),
                reads == sorts::column_reads(ways),
                plans == self.plans(),
                query == self.query@,
                cols == flow.cols.layout(),
                all == (|g: Ground, row: Record| true),
                sorts::order_says(plans, query, cols, order@, ways.take(i as int), reverse, all, reads.take(i as int)),
            decreases flow.cols.sorted@.len() - i,
        ))]
        while i < flow.cols.sorted.len() {
            let key = &flow.cols.sorted[i];
            let read = placed::term(&self.s, Term::field(&key.column, None), at);
            proof_decl! {
                let ghost before = order@;
                let ghost column = key.says().0;
                let ghost says = |q: Asked| meaning::read(q, column);
            }
            proof! {
                sorts::lemma_column_worth(plans, query, cols, read, column);
            }
            proof_with! { Ghost(cols), Ghost(says) }
            self.sort_key(key, read, at, reverse, &mut order);
            proof! {
                let n = i as int;
                assert(ways[n] == key.says());
                assert(ways.take(n + 1) =~= ways.take(n).push(key.says()));
                assert(reads.take(n + 1) =~= reads.take(n).push(reads[n]));
                let more = order@.skip(before.len() as int);
                assert(order@ =~= before + more);
                sorts::lemma_one_more(plans, query, cols, before, more, ways.take(n), key.says(),
                    reverse, all, all, reads.take(n), says, reads[n]);
            }
            i += 1;
        }
        proof! {
            assert(ways.take(i as int) =~= ways);
            assert(reads.take(i as int) =~= reads);
        }
        Some(Order(order))
    }

    /// Orders the rows by some fields from here on, and says that order. Where a
    /// later stage reads it, the rows keep what the fields hold now in columns of the
    /// module's own.
    ///
    /// The rows are then ready for a `keep` by that order: they stand in any order,
    /// and the keys read what each field asked for holds.
    #[verus_spec(r =>
        requires
            old(flow).told(self.query@, old(self).plans()),
            forall|i: int| 0 <= i < by@.len() ==> (#[trigger] by@[i]).field@.len() > 0,
        ensures
            final(self).plans() == old(self).plans(),
            final(self).query == old(self).query,
            final(self).ahead == old(self).ahead,
            final(flow).cols.layout() == old(flow).cols.layout(),
            final(flow).cols.kept().0 == old(flow).cols.kept().0,
            final(flow).aggregated == old(flow).aggregated,
            exists|found: Seq<ways::Way>, sources: Seq<flow::Says>| {
                &&& #[trigger] sort_ready::ready(
                    final(flow).plan.formal(),
                    old(self).plans(),
                    old(self).query@,
                    old(flow).cols.layout(),
                    old(flow).cols.kept().0,
                    old(flow).may(),
                    r.0@,
                    reverse,
                    found,
                    sources,
                    final(flow).cols.kept().2,
                )
                &&& sort_keys::keys_of(
                    old(flow).cols.layout(),
                    old(flow).cols.kept().0,
                    by@,
                    found,
                    sources,
                )
                &&& !final(flow).cols.kept().2 ==> final(flow).cols.kept().1 == found
            },
            final(flow).cols.kept().2 ==> final(flow).cols.kept().1.len() == 0,
    )]
    pub(super) fn order_by(
        &mut self,
        flow: &mut Flow,
        at: ByteSpan,
        by: Vec<By>,
        reverse: bool,
    ) -> Order {
        proof_decl! {
            let ghost was = *flow;
            let ghost (plans, query, cols) = (self.plans(), self.query@, flow.cols.layout());
            let ghost present = flow.cols.kept().0;
            let ghost (all, first, ahead) = (by@, self.orders as nat, self.ahead);
            let ghost mut made = sort_made::nothing();
        }
        // The columns of the keys are numbered, and the numbers do not run out.
        let room = by.len() <= usize::MAX - self.orders;
        let keeps = self.ahead && room;
        let mut order = Vec::new();
        let mut keys: Vec<SortKey> = Vec::new();
        let mut set: Vec<(String, Term)> = Vec::new();
        let mut lost = false;
        proof! {
            sort_made::lemma_start(plans, query, cols, present, all, reverse, keeps, first);
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(it =>
            invariant
                it.seq() == all,
                *flow == was,
                self.plans() == plans,
                self.query == old(self).query,
                self.query@ == query,
                self.ahead == ahead,
                cols == was.cols.layout(),
                present == was.cols.kept().0,
                keeps == (ahead && room),
                room ==> first + all.len() <= usize::MAX && self.orders <= first + it.index@,
                forall|i: int| 0 <= i < all.len() ==> (#[trigger] all[i]).field@.len() > 0,
                made.found.len() == it.index@,
                keys@.map_values(|key: SortKey| key.says()) == made.found,
                set@ == made.set,
                sort_made::so_far(plans, query, cols, present, all, order@, reverse, keeps, lost,
                    first, self.orders as nat, made),
        ))]
        for by in by {
            proof_decl! {
                let ghost i = it.index@ as int;
                let ghost source = sort_keys::source_of(cols, by.field@);
                let ghost before = made;
            }
            proof_with! { Ghost(all), Ghost(made), Ghost(first), Ghost(lost) }
            let (key, kept) = self.next_key(
                &flow.cols, at, by, room, keeps, reverse, &mut order, &mut set,
            );
            proof! { made = sort_made::grown(before, key.says(), source, set@, self.orders as nat); }
            lost |= !kept;
            keys.push(key);
            proof! { assert(keys@.map_values(|key: SortKey| key.says()) =~= made.found); }
        }
        if lost {
            keys.clear();
        }
        if !set.is_empty() {
            let input = std::mem::replace(&mut flow.plan, Plan::named(""));
            let node = input.map(set);
            flow.plan = placed::plan(&self.s, node, at);
            proof! {
                assert forall|p: means::Plan| #[trigger] says_plan(flow.plan.formal(), p)
                    implies says_map(p, was.plan.formal(), made.set, None, Seq::empty()) by {
                    lemma_sets(node.formal(), was.plan.formal(), made.set, p);
                }
            }
        }
        proof! {
            sort_made::lemma_done(flow.plan.formal(), was.plan.formal(), plans, was.shape(query),
                present, was.may(), all, order@, reverse, keeps, lost, first, self.orders as nat, made);
        }
        flow.cols.sorted = keys;
        flow.cols.lost = lost;
        let order = Order(order);
        proof! {
            if !lost {
                assert(flow.cols.kept().1 =~= made.found);
            }
            assert(sort_ready::ready(flow.plan.formal(), plans, query, cols, present, was.may(), order.0@,
                reverse, made.found, made.sources, flow.cols.kept().2));
        }
        order
    }

    /// Keeps the first rows in the order that `order_by` made.
    #[verus_spec(
        with
            Ghost(may): Ghost<flow::May>,
            Ghost(found): Ghost<Seq<ways::Way>>,
            Ghost(sources): Ghost<Seq<flow::Says>>,
            Ghost(is): Ghost<flow::Before>,
            Ghost(n): Ghost<nat>
        requires
            sort_ready::ready(old(flow).plan.formal(), self.plans(), self.query@, old(flow).cols.layout(),
                old(flow).cols.kept().0, may, order.0@, false, found, sources, old(flow).cols.kept().2),
            sorts::counts(rows.formal(), n),
            sort_nodes::by_fields(is),
            flow::stands_as(
                flow::Shape {
                    query: self.query@,
                    cols: old(flow).cols.layout(),
                    by: sort_nodes::any_order(),
                    also: sort_ready::ready_also(self.query@, old(flow).cols.layout(), old(flow).cols.kept().0,
                        found, sources, old(flow).cols.kept().2),
                },
                sorts::by_sources(self.query@, old(flow).cols.layout(), found, false, sources),
                is,
            ),
            !old(flow).cols.kept().2 ==> old(flow).cols.kept().1 == found,
            old(flow).cols.kept().2 ==> old(flow).cols.kept().1.len() == 0,
            !old(flow).cols.kept().2 ==> ways::all_own(found),
        ensures
            final(flow).told(self.query@, self.plans()),
            final(flow).may() == sort_keep::kept_may(may, is, n, old(flow).cols.kept().2),
            final(flow).cols.layout() == old(flow).cols.layout(),
            final(flow).cols.kept() == old(flow).cols.kept(),
            final(flow).aggregated == old(flow).aggregated,
    )]
    fn keep_in_order(&self, flow: &mut Flow, at: ByteSpan, rows: Limit<u32>, order: Order) {
        proof_decl! { let ghost was = *flow; }
        proof_decl! { let ghost (given, count) = (order, rows); }
        let input = std::mem::replace(&mut flow.plan, Plan::named(""));
        let node = input.keep(rows, Keys::None, order);
        flow.plan = placed::plan(&self.s, node, at);
        proof! {
            let (query, cols, present) = (self.query@, was.cols.layout(), was.cols.kept().0);
            let lost = was.cols.kept().2;
            let members = seq![
                ("input"@, was.plan.formal()),
                ("n"@, count.formal()),
                ("per"@, formal::Json::List(Seq::empty())),
                ("order"@, given.formal()),
            ];
            let none = Seq::<Term>::empty();
            assert(each(none)->List_0 =~= Seq::<formal::Json>::empty());
            assert(seq![("input"@, was.plan.formal()), ("n"@, count.formal()), ("per"@, each(Seq::<Term>::empty()))]
                + Seq::<(Seq<char>, formal::Json)>::empty() + seq![("order"@, given.formal())] =~= members);
            sort_keep::lemma_kept(node.formal(), was.plan.formal(), self.plans(), query, cols, present, may,
                given, count.formal(), n, found, sources, was.cols.kept().1, lost, is);
            let made = sort_keep::kept_may(may, is, n, lost);
            flow.said@ = made;
            flow::sets::lemma_as_flows(flow.plan.formal(), node.formal(), self.plans(), flow.shape(query), made);
        }
    }

    /// The key of one field of `order_by`, its keys behind those there are, and the
    /// column it is kept in among those to set, where it is kept in one. The second
    /// answer says whether the order still has what it reads.
    #[verus_spec(r =>
        with
            Ghost(all): Ghost<Seq<By>>,
            Ghost(made): Ghost<sort_made::Made>,
            Ghost(first): Ghost<nat>,
            Ghost(lost): Ghost<bool>
        requires
            made.found.len() < all.len(),
            all[made.found.len() as int] == by,
            by.field@.len() > 0,
            old(set)@ == made.set,
            keeps == (old(self).ahead && room),
            room ==> old(self).orders < usize::MAX,
            sort_made::so_far(old(self).plans(), old(self).query@, cols.layout(), cols.kept().0, all,
                old(order)@, reverse, keeps, lost, first, old(self).orders as nat, made),
        ensures
            final(self).plans() == old(self).plans(),
            final(self).query == old(self).query,
            final(self).ahead == old(self).ahead,
            final(self).orders <= old(self).orders + 1,
            sort_made::so_far(old(self).plans(), old(self).query@, cols.layout(), cols.kept().0, all,
                final(order)@, reverse, keeps, lost || !r.1, first, final(self).orders as nat,
                sort_made::grown(made, r.0.says(), sort_keys::source_of(cols.layout(), all[made.found.len() as int].field@),
                    final(set)@, final(self).orders as nat)),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    #[expect(
        clippy::too_many_arguments,
        reason = "the parts of the order being made"
    )]
    fn next_key(
        &mut self,
        cols: &Columns,
        at: ByteSpan,
        by: By,
        room: bool,
        keeps: bool,
        reverse: bool,
        order: &mut Vec<(Term, Choice<Dir>, Choice<Place>)>,
        set: &mut Vec<(String, Term)>,
    ) -> (SortKey, bool) {
        proof_decl! {
            let ghost (plans, query, layout) = (self.plans(), self.query@, cols.layout());
            let ghost present = cols.kept().0;
            let ghost name = by.field@;
            let ghost source = sort_keys::source_of(layout, name);
            let ghost last = self.orders as nat;
        }
        proof! { lemma_columns_of(cols.made.of(), "@timestamp"@); }
        let time =
            by.field.as_str() == TIMESTAMP && !cols.made.contains(TIMESTAMP) && !cols.no_time;
        let (column, read, numeric) = if time {
            let read = placed::term(&self.s, Term::field(TIME, None), at);
            proof! { sort_keys::lemma_reads_time(plans, query, layout, read, name); }
            (TIME.to_owned(), read, true)
        } else {
            if room {
                self.orders += 1;
            }
            let (read, numeric) = self.field(&by.field, cols, at);
            (order_column(self.orders), read, numeric)
        };
        proof! {
            if time {
                sort_keys::lemma_time_column();
            } else {
                sort_names::lemma_order_name(self.orders as nat);
            }
            assert(time == sort_keys::timed(layout, name));
            if !time {
                sort_keys::lemma_reads_field(plans, query, layout, read, name);
            }
        }
        let kept = time || keeps;
        let key = SortKey {
            column,
            descending: by.descending,
            compared: match (by.number, numeric) {
                _ if time => Compared::AsTheyAre,
                (true, true) => Compared::AsTheyAre,
                (true, false) => Compared::Mixed,
                (false, _) => Compared::Texts,
            },
            present: time || cols.present.contains(&by.field),
            field: by.field,
        };
        let term = if time || !kept {
            read.again()
        } else {
            placed::term(&self.s, Term::field(&key.column, None), at)
        };
        proof_decl! {
            let ghost column = key.says().0;
            let ghost says = if time || !kept {
                source
            } else {
                sorts::column_says(column)
            };
        }
        proof! {
            if time || !kept {
                sort_keys::lemma_written_alike(plans, query, layout, read, term, source);
            } else {
                sorts::lemma_column_worth(plans, query, layout, term, column);
            }
        }
        proof_decl! { let ghost before = order@; }
        proof_with! { Ghost(layout), Ghost(says) }
        self.sort_key(&key, term, at, reverse, order);
        proof_decl! { let ghost mut given = None::<(String, Term)>; }
        if kept && !time {
            let column = key.column.clone();
            proof! { given = Some((column, read)); }
            set.push((column, read));
        }
        proof! {
            let more = order@.skip(before.len() as int);
            assert(order@ =~= before + more);
            sort_made::lemma_step(plans, query, layout, present, all, before, more, reverse, keeps,
                lost, first, last, self.orders as nat, made, key.says(), says, given);
        }
        (key, kept)
    }

    /// One key of an order, whose column `read` reads.
    #[expect(clippy::too_many_lines, reason = "much of it is the proof")]
    #[verus_spec(
        with Ghost(cols): Ghost<meaning::Layout>, Ghost(says): Ghost<flow::Says>
        requires
            flow::worth_there(self.plans(), self.query@, cols, read, says),
        ensures
            final(order)@.len() >= old(order)@.len(),
            final(order)@.take(old(order)@.len() as int) == old(order)@,
            sorts::key_says(
                self.plans(),
                self.query@,
                cols,
                final(order)@.skip(old(order)@.len() as int),
                key.says(),
                reverse,
                says,
            ),
    )]
    fn sort_key(
        &self,
        key: &SortKey,
        read: Term,
        at: ByteSpan,
        reverse: bool,
        order: &mut Vec<(Term, Choice<Dir>, Choice<Place>)>,
    ) {
        proof_decl! {
            let ghost (plans, query) = (self.plans(), self.query@);
            let ghost (was, given, way) = (order@, read, key.says());
        }
        let direction = if key.descending == reverse {
            Dir::Asc
        } else {
            Dir::Desc
        };
        let missing = if key.present {
            Choice::of(Place::Last)
        } else {
            self.either("sort_missing")
        };
        proof! {
            lemma_picks_word(direction);
            lemma_picks_word(Place::Last);
            reveal_strlit("cql:");
            reveal_strlit("sort_missing");
            reveal_strlit("sort_text");
            reveal_strlit("sort_case");
            reveal_strlit("cql:sort_missing");
            reveal_strlit("cql:sort_text");
            reveal_strlit("cql:sort_case");
            assert("cql:"@ + "sort_missing"@ =~= "cql:sort_missing"@);
            assert("cql:"@ + "sort_text"@ =~= "cql:sort_text"@);
        }
        if matches!(key.compared, Compared::AsTheyAre) {
            order.push((read, Choice::of(direction), missing));
            proof! {
                let more = order@.skip(was.len() as int);
                assert(order@.take(was.len() as int) =~= was);
                assert(more =~= seq![order@[was.len() as int]]);
                assert forall|e: Env| #[trigger] sorts::keys_read(more, e, ways::parts(e, way, reverse)) by {}
                assert forall|w: World, here: Scope, i: int|
                    has_plans(w, plans) && sound(ground(w), query, cols, here.row) && 0 <= i < more.len()
                    implies #[trigger] worth(w, more[i].0, here,
                        ways::values_of(w.env, way, says(asked(ground(w), query, cols, here.row)))[i]) by {
                    assert(worth(w, given, here, says(asked(ground(w), query, cols, here.row))));
                }
            }
            return;
        }
        proof_decl! {
            let ghost mut there_cases = Seq::<(Predicate, Term)>::empty();
            let ghost mut chosen = given;
            let ghost mut number_first = given;
            let ghost mut number_made = given;
        }
        if matches!(key.compared, Compared::Mixed) {
            // A row without the field stands before the numbers and the texts, or
            // behind both, and not between them.
            let there = placed::put(&self.s, Predicate::present(read.again()), at);
            let one = Term::constant(Constant::Int(1));
            proof_decl! { let ghost made = one; }
            let one = placed::term(&self.s, one, at);
            proof! {
                assert forall|y: means::Term| #[trigger] says_term(one.formal(), y) implies y
                    == means::Term::Const(Value::Int(1)) by {
                    assert(says_term(made.formal(), y));
                    lemma_constant_is(Constant::Int(1), y->Const_0);
                }
                there_cases = seq![(there, one)];
            }
            let cases = vec![(there, one)];
            proof! { assert(cases@ =~= there_cases); }
            let there = Term::choose(cases, None);
            proof! { chosen = there; }
            let there = placed::term(&self.s, there, at);
            order.push((there, Choice::of(Dir::Asc), self.either("sort_missing")));
            // Values that are no numbers are put in the order of their text.
            let args = vec![read.again()];
            proof! {
                assert(args@.len() == 1);
                assert(args@[0].formal() == given.formal());
                assert(args@.map_values(|t: Term| t.formal()) =~= seq![given].map_values(|t: Term| t.formal()));
            }
            let number = Term::call("cast", args);
            proof! { number_first = number; }
            let number = number.with("to", Cast::Real);
            proof! { number_made = number; }
            let number = placed::term(&self.s, number, at);
            order.push((number, Choice::of(direction), self.either("sort_text")));
        }
        let again = read.again();
        let args = vec![read];
        proof! {
            assert(args@.len() == 1);
            assert(args@[0] == given);
            assert(args@ =~= seq![given]);
        }
        let text = Term::call("cast", args);
        proof_decl! { let ghost text_first = text; }
        let text = text.with("to", Cast::Str);
        proof_decl! { let ghost text_made = text; }
        let text = placed::term(&self.s, text, at);
        proof_decl! { let ghost text_placed = text; }
        let args = vec![text];
        proof! {
            assert(args@.len() == 1);
            assert(args@[0] == text_placed);
            assert(args@ =~= seq![text_placed]);
        }
        let lower = Term::call("lower", args);
        proof_decl! { let ghost lower_first = lower; }
        let folds = self.folds();
        proof_decl! {
            let ghost case = folds.formal();
            let ghost why = choose|why: Unknown| why.name() == "cql:sort_case"@
                && case == sort_terms::either_json(why, formal::Json::Str("simple"@), formal::Json::Str("ascii"@));
        }
        let lower = lower.with("case", folds);
        proof_decl! { let ghost lower_made = lower; }
        let mut last = placed::term(&self.s, lower, at);
        proof_decl! {
            let ghost last_text = last;
            let ghost (mut whole_first, mut whole_made, mut whole_placed) = (given, given, given);
            let ghost (mut number_is, mut number_was, mut number_at) = (given, given, given);
            let ghost mut cases_of = Seq::<(Predicate, Term)>::empty();
            let ghost mut chosen_of = given;
        }
        if matches!(key.compared, Compared::Mixed) {
            // Numbers that are equal are tied, for the next field to decide: only
            // what is no number goes on to its text. A whole number goes on to its
            // exact value, which a double may not hold.
            let args = vec![again.again()];
            proof! {
                assert(args@.len() == 1);
                assert(args@[0].formal() == given.formal());
                assert(args@.map_values(|t: Term| t.formal()) =~= seq![given].map_values(|t: Term| t.formal()));
            }
            let number = Term::call("cast", args);
            proof! { number_is = number; }
            let number = number.with("to", Cast::Real);
            proof! { number_was = number; }
            let number = placed::term(&self.s, number, at);
            proof! { number_at = number; }
            let there = placed::put(&self.s, Predicate::present(number), at);
            let args = vec![again];
            proof! {
                assert(args@.len() == 1);
                assert(args@[0].formal() == given.formal());
                assert(args@.map_values(|t: Term| t.formal()) =~= seq![given].map_values(|t: Term| t.formal()));
            }
            let whole = Term::call("cast", args);
            proof! { whole_first = whole; }
            let whole = whole.with("to", Cast::Int);
            proof! { whole_made = whole; }
            let whole = placed::term(&self.s, whole, at);
            proof! {
                whole_placed = whole;
                cases_of = seq![(there, whole)];
            }
            let cases = vec![(there, whole)];
            proof! { assert(cases@ =~= cases_of); }
            let either = Term::choose(cases, Some(last));
            proof! { chosen_of = either; }
            last = placed::term(&self.s, either, at);
        }
        order.push((last, Choice::of(direction), missing));
        proof! {
            let n = was.len() as int;
            let more = order@.skip(n);
            assert(order@.take(n) =~= was);
            assert forall|e: Env| #[trigger] sorts::keys_read(more, e, ways::parts(e, way, reverse)) by {
                if way.2 is Mixed {
                    assert(more =~= seq![order@[n], order@[n + 1], order@[n + 2]]);
                    lemma_picks_word(Dir::Asc);
                } else {
                    assert(more =~= seq![order@[n]]);
                }
            }
            sort_reads::lemma_text_term(plans, query, cols, given, says, text_first, text_made,
                text_placed, lower_first, lower_made, why, case, last_text);
            if way.2 is Mixed {
                assert(more =~= seq![order@[n], order@[n + 1], order@[n + 2]]);
                sort_reads::lemma_there_term(plans, query, cols, given, says, chosen, there_cases,
                    order@[n].0);
                sort_reads::lemma_number_term(plans, query, cols, given, says, number_first,
                    number_made, order@[n + 1].0);
                sort_reads::lemma_number_term(plans, query, cols, given, says, number_is,
                    number_was, number_at);
                sort_reads::lemma_whole_term(plans, query, cols, given, says, whole_first,
                    whole_made, whole_placed);
                sort_reads::lemma_tie_term(plans, query, cols, says, number_at, whole_placed,
                    last_text, chosen_of, cases_of, more.last().0);
            } else {
                assert(more =~= seq![order@[n]]);
            }
            assert forall|w: World, here: Scope, i: int|
                has_plans(w, plans) && sound(ground(w), query, cols, here.row) && 0 <= i < more.len()
                implies #[trigger] worth(w, more[i].0, here,
                    ways::values_of(w.env, way, says(asked(ground(w), query, cols, here.row)))[i]) by {}
        }
    }

    /// The reading of a value that nobody states, with these two candidates.
    #[verus_spec(r =>
        ensures
            forall|e: Env, v: Place|
                v == sort_terms::taken_of(e, "cql:"@ + name@, Place::First, Place::Last)
                    ==> #[trigger] picks::<Place>(r.formal(), e, v),
    )]
    fn either(&self, name: &str) -> Choice<Place> {
        let why = self.open_value(name);
        let r = Choice::open(&why, Place::First, Place::Last);
        proof! {
            Place::First.lemma_reads();
            Place::Last.lemma_reads();
            sort_terms::lemma_picks_open::<Place>(why, Place::First, Place::Last);
        }
        r
    }

    /// Why a value is open, as the profile names it.
    #[verus_spec(r =>
        ensures
            r.name() == "cql:"@ + name@,
    )]
    fn open_value(&self, name: &str) -> Unknown {
        let mut id = "cql:".to_owned();
        id.push_str(name);
        Unknown::new(&id, &because(self.profile, name))
    }

    /// The letters that a sort of texts takes for the same.
    #[verus_spec(r =>
        ensures
            exists|why: Unknown| why.name() == "cql:sort_case"@ && #[trigger] sort_terms::either_json(
                why,
                formal::Json::Str("simple"@),
                formal::Json::Str("ascii"@),
            ) == r.formal(),
    )]
    pub(super) fn folds(&self) -> Choice<&'static str> {
        let why = self.open_value("sort_case");
        let r = Choice::open(&why, "simple", "ascii");
        proof! {
            reveal_strlit("cql:");
            reveal_strlit("sort_case");
            reveal_strlit("cql:sort_case");
            assert("cql:"@ + "sort_case"@ =~= "cql:sort_case"@);
            assert(sort_terms::either_json(why, formal::Json::Str("simple"@), formal::Json::Str("ascii"@))
                == r.formal());
        }
        r
    }

    /// The `limit` of a function that keeps rows.
    pub(super) fn rows(&self, call: &Call) -> Option<Limit<u32>> {
        match call.get("limit") {
            None => Some(Limit::by(From::Default, ROWS)),
            Some(limit) => match limit.literal()?.as_str() {
                "max" => Some(Limit::stated(MOST_ROWS)),
                n => n.parse().ok().map(Limit::stated),
            },
        }
    }

    /// `head()` and `tail()`.
    pub(super) fn ends(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) {
        let Some(rows) = self.rows(call).filter(|_| call.only(&["limit"])) else {
            return self.box_call(call, flow, at);
        };
        let Some(order) = self.ends_order(flow, at, call.name == "tail") else {
            return self.box_call(call, flow, at);
        };
        self.node(flow, at, |plan| plan.keep(rows, Keys::None, order));
        flow.aggregated = true;
    }

    /// The order `head()` takes the first rows of, and `tail()` the last: that of
    /// the time of the events, whatever order a `sort()` left. Rows that have no time
    /// are an error of the vendor's; those are taken in the order they stand in.
    pub(super) fn ends_order(
        &mut self,
        flow: &mut Flow,
        at: ByteSpan,
        tail: bool,
    ) -> Option<Order> {
        let cols = &flow.cols;
        let ingested = cols.made.contains(INGESTED) || !cols.changed;
        let field = if !cols.no_time || cols.made.contains(TIMESTAMP) {
            // Which of the two a row goes by is then its own.
            if cols.no_time && ingested {
                return None;
            }
            TIMESTAMP
        } else if ingested {
            INGESTED
        } else {
            return self.order_of(flow, at, tail);
        };
        let by = By {
            field: field.to_owned(),
            descending: false,
            number: true,
        };
        Some(self.order_by(flow, at, vec![by], tail))
    }

    /// The words of a parameter that takes one, or one for each field.
    fn words(&self, call: &Call, parameter: &str, default: &str) -> Option<Vec<String>> {
        let words: Vec<String> = call
            .all(parameter)
            .iter()
            .map(|a| a.literal().map(|w| w.to_ascii_lowercase()))
            .collect::<Option<_>>()?;
        Some(if words.is_empty() {
            vec![default.to_owned()]
        } else {
            words
        })
    }

    /// The keys `sort()` and `table()` order by.
    fn sort_keys(&self, call: &Call, parameter: &str, default: &str) -> Option<Vec<By>> {
        let mut fields: Vec<String> = call
            .all(parameter)
            .iter()
            .map(|a| a.literal())
            .collect::<Option<_>>()?;
        if fields.is_empty() {
            fields.push(default.to_owned());
        }
        let orders = self.words(call, "order", "desc")?;
        let types = self.words(call, "type", "number")?;
        let reverse = call.flag("reverse", false)?;
        fields
            .into_iter()
            .enumerate()
            .map(|(i, column)| {
                let descending = match orders.get(i).or_else(|| orders.first())?.as_str() {
                    "desc" | "descending" => true,
                    "asc" | "ascending" => false,
                    _ => return None,
                };
                let number = match types.get(i).or_else(|| types.first())?.as_str() {
                    "number" => true,
                    "string" => false,
                    _ => return None,
                };
                Some(By {
                    field: column,
                    descending: descending != reverse,
                    number,
                })
            })
            .collect()
    }

    pub(super) fn sort(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) {
        let keys = self.sort_keys(call, "field", "_count");
        let rows = self.rows(call);
        let (Some(keys), Some(rows), true) = (
            keys,
            rows,
            call.only(&["field", "order", "type", "reverse", "limit"]),
        ) else {
            return self.box_call(call, flow, at);
        };
        let order = self.order_by(flow, at, keys, false);
        self.keep_in_order(flow, at, rows, order);
        flow.aggregated = true;
    }

    pub(super) fn table(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) {
        let names = self
            .names(call, "fields")
            .filter(|n| !n.is_empty() && n.iter().all(|name| !name.is_empty()));
        let keys = self.sort_keys(call, "sortby", TIMESTAMP);
        let rows = self.rows(call);
        let (Some(names), Some(keys), Some(rows), true) = (
            names,
            keys,
            rows,
            call.only(&["fields", "sortby", "order", "type", "reverse", "limit"]),
        ) else {
            return self.box_call(call, flow, at);
        };
        let order = self.order_by(flow, at, keys, false);
        self.keep_in_order(flow, at, rows, order);
        self.only(flow, at, names);
        flow.aggregated = true;
    }
}

#[cfg(test)]
mod tests {
    use super::because;

    #[test]
    fn an_open_value_says_why_as_the_profile_does() {
        let profile = crate::cql::profile().expect("the profile of CQL reads");
        let why = because(profile, "sort_missing");
        assert!(!why.is_empty());
        assert_eq!(why, profile.unknown("sort_missing").reason);
    }
}
