//! Stages that set, rename, drop and order columns and rows.
//!
//! Verus: pending #5245

#[cfg(verus_keep_ghost)]
use crate::form::Value as Part;
use crate::form::{Choice, Constant, From, Keys, Limit, Op, Order, Plan, Predicate, Term, Unknown};
use crate::index;
#[cfg(verus_keep_ghost)]
use crate::made::{Reads, each, says_plan, says_term};
use crate::placed;
use crate::profile::Profile;
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, ground, has_plans};
#[cfg(verus_keep_ghost)]
use crate::told::{
    gives, lemma_constant_is, lemma_plain_gives, tests, true_when, type_said, worth,
};
use crate::words::{Dir, Fraction, Kind as Cast, Place};
use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Scope};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::cast;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Value, one};
use vstd::prelude::*;

use super::filter::RAW;
#[cfg(verus_keep_ghost)]
use super::flow::maps::{lemma_sets, says_map};
#[cfg(verus_keep_ghost)]
use super::flow::sort_terms::{self, lemma_picks_word, picks};
#[cfg(verus_keep_ghost)]
use super::flow::{
    self, asked, sort_keep, sort_keys, sort_made, sort_names, sort_nodes, sort_ready, sorts, sound,
    ways,
};
#[cfg(verus_keep_ghost)]
use super::flow::{sort_number, sort_reads};
#[cfg(verus_keep_ghost)]
use super::lemma_columns_of;
#[cfg(verus_keep_ghost)]
use super::lemma_no_list_is;
#[cfg(verus_keep_ghost)]
use super::meaning::{self, Asked, args_of};
use super::names::{bare, listed};
#[cfg(verus_keep_ghost)]
use super::stages::digits;
#[cfg(verus_keep_ghost)]
use super::stages::read::orders;
use super::steps::sorts::{limit_written, time_written};
use super::steps::written::given;
use super::values::plain_pattern;
use super::{Columns, Flow, Lowerer};
#[cfg(verus_keep_ghost)]
use crate::made::nodes::{by_whom, lemma_count};
use opentide_cql::reading::Call;

/// The columns a module keeps through a `project`: the event's own.
pub(super) const EVENT: [&str; 4] = ["$time", "$arrived", "$id", "$source"];

/// The field that orders events, and the column that holds it.
#[verus_verify]
const TIMESTAMP: &str = "@timestamp";
#[verus_verify]
const TIME: &str = "$time";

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
pub(super) fn order_column(n: usize) -> String {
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

    /// The first of what a key says is its column.
    pub(in crate::cql) proof fn lemma_says_column(self)
        ensures
            self.says().0 == self.column@,
    {
    }
}

/// All that a key says.
pub(super) proof fn lemma_says_of_key(key: SortKey)
    ensures
        key.says() == (key.column@, key.descending, key.compared, key.present),
{
}

/// What a key says of its column.
pub(super) proof fn lemma_column_of_key(key: SortKey)
    ensures
        key.says().0 == key.column@,
{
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
    /// `splitString()` without `index`: a list, which `split()` may take apart.
    // unproved(pending #5245): behind the entry of `splitString()` in `steps`
    pub(super) fn split_list(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) {
        let by = call.literal("by").and_then(|by| plain_pattern(&by));
        let field = match call.get("field") {
            // Backticks quote a name and are no part of it.
            Some(field) => field.literal().map(|name| bare(&name)),
            None => Some(RAW.to_owned()),
        };
        let column = call.output().map(|name| bare(&name));
        let (Some(by), Some(field), Some(column), true) =
            (by, field, column, call.only(&["field", "by", "as"]))
        else {
            return self.box_call(call, flow, at);
        };
        // The page does not say whether the elements past those written stay.
        if flow.cols.lists.contains(&column) {
            return self.box_call(call, flow, at);
        }
        let read = self.read(&field, &flow.cols, at).0;
        let by = self.at(Term::text(&by), at);
        let parts = self.at(Term::call("split", vec![read, by]), at);
        flow.cols.set_list(&column);
        self.node(flow, at, |plan| plan.map(vec![(listed(&column), parts)]));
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
                sort_reads::lemma_settled_column(plans, query, cols, column, says);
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
            final(self).depth == old(self).depth,
            final(self).ahead == old(self).ahead,
            !ways::columns(final(flow).cols.kept().1).contains("$event"@),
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
        let count = by.len();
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
                count == all.len(),
                *flow == was,
                self.plans() == plans,
                self.query == old(self).query,
                self.query@ == query,
                self.depth == old(self).depth,
                self.ahead == ahead,
                forall|k: int| 0 <= k < made.found.len() ==> (#[trigger] made.found[k]).0 != "$event"@,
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
                let ghost source = sort_keys::source_of(cols, by, i == all.len() - 1);
                let ghost before = made;
            }
            let final_key = keys.len() == count - 1;
            proof_with! { Ghost(all), Ghost(made), Ghost(first), Ghost(lost) }
            let (key, kept) = self.next_key(
                &flow.cols, at, by, final_key, room, keeps, reverse, &mut order, &mut set,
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
            let kept = flow.cols.kept().1;
            assert(!ways::columns(kept).contains("$event"@)) by {
                if ways::columns(kept).contains("$event"@) {
                    let k = choose|k: int| 0 <= k < ways::columns(kept).len() && ways::columns(kept)[k] == "$event"@;
                    assert(kept[k] == made.found[k]);
                }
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
    pub(in crate::cql) fn keep_in_order(
        &self,
        flow: &mut Flow,
        at: ByteSpan,
        rows: Limit<u32>,
        order: Order,
    ) {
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
                given, count.formal(), n, found, sources, was.cols.kept().1, lost, is, false);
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
            final_key == (made.found.len() == all.len() - 1),
            old(set)@ == made.set,
            keeps == (old(self).ahead && room),
            room ==> old(self).orders < usize::MAX,
            sort_made::so_far(old(self).plans(), old(self).query@, cols.layout(), cols.kept().0, all,
                old(order)@, reverse, keeps, lost, first, old(self).orders as nat, made),
        ensures
            final(self).plans() == old(self).plans(),
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            final(self).ahead == old(self).ahead,
            r.0.says().0 != "$event"@,
            final(self).orders <= old(self).orders + 1,
            sort_made::so_far(old(self).plans(), old(self).query@, cols.layout(), cols.kept().0, all,
                final(order)@, reverse, keeps, lost || !r.1, first, final(self).orders as nat,
                sort_made::grown(made, r.0.says(), sort_keys::source_of(cols.layout(), all[made.found.len() as int],
                    made.found.len() == all.len() - 1),
                    final(set)@, final(self).orders as nat)),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    #[expect(
        clippy::too_many_arguments,
        clippy::fn_params_excessive_bools,
        reason = "the parts of the order being made"
    )]
    fn next_key(
        &mut self,
        cols: &Columns,
        at: ByteSpan,
        by: By,
        final_key: bool,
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
            let ghost asked = by;
            let ghost source = sort_keys::source_of(layout, by, final_key);
            let ghost last = self.orders as nat;
        }
        proof! {
            lemma_columns_of(cols.made.of(), "@timestamp"@);
            reveal_strlit("@timestamp");
            lemma_no_list_is(cols.lists.of(), "@timestamp"@);
        }
        // The column of the time is finer than the field, which is in milliseconds:
        // only a last key may go by it.
        let time = final_key
            && by.number
            && by.field.as_str() == TIMESTAMP
            && !cols.made.contains(TIMESTAMP)
            && !cols.no_time;
        let (column, read, numeric) = if time {
            let read = placed::term(&self.s, Term::field(TIME, None), at);
            proof! { sort_keys::lemma_reads_time(plans, query, layout, read, asked, final_key); }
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
            assert(time == sort_keys::timed_key(layout, asked, final_key));
            // The column that keeps the event is none of the keys'.
            reveal_strlit("$event");
            reveal_strlit("$time");
            reveal_strlit("$order");
            assert("$event"@[1] == 'e' && "$time"@[1] == 't');
            assert(!time ==> sort_names::order_name(self.orders as nat)[1] == 'o');
            assert(column@ != "$event"@);
            if !time {
                sort_keys::lemma_reads_field(plans, query, layout, read, asked, final_key);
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
        proof! { sort_keys::lemma_settled_next(plans, query, layout, asked, final_key, time, kept, column, says); }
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
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    #[expect(clippy::too_many_lines, reason = "much of it is the proof")]
    // Its own query: beside the rest of the module it is near the limit of the Linux solver.
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    #[verus_spec(
        with Ghost(cols): Ghost<meaning::Layout>, Ghost(says): Ghost<flow::Says>
        requires
            flow::worth_there(self.plans(), self.query@, cols, read, says),
            sort_reads::settled_says(self.plans(), self.query@, cols, says),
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
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    #[cfg_attr(verus_keep_ghost, verifier::rlimit(60))]
    pub(super) fn sort_key(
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
        }
        if matches!(key.compared, Compared::Mixed) {
            proof_with! { Ghost(cols), Ghost(says) }
            self.mixed_keys(&read, direction, at, order);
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
            let ghost why = choose|why: Unknown| #[trigger] why.name() == "cql:sort_case"@
                && case == sort_terms::either_json(why, formal::Json::Str("simple"@), formal::Json::Str("ascii"@));
        }
        let lower = lower.with("case", folds);
        proof_decl! { let ghost lower_made = lower; }
        let mut last = placed::term(&self.s, lower, at);
        proof! {
            sort_reads::lemma_text_term(plans, query, cols, given, says, text_first, text_made,
                text_placed, lower_first, lower_made, why, case, last);
        }
        if matches!(key.compared, Compared::Mixed) {
            proof! {
                assert(again.formal() == given.formal());
                assert forall|w: World, here: Scope|
                    has_plans(w, plans) && #[trigger] sound(ground(w), query, cols, here.row)
                        implies worth(w, again, here,
                            says(asked(ground(w), query, cols, here.row))) by {
                    assert(worth(w, given, here, says(asked(ground(w), query, cols, here.row))));
                }
            }
            proof_with! { Ghost(cols), Ghost(says) }
            let tied = self.tied(&again, last, at);
            last = tied;
        }
        proof_decl! { let ghost last_of = last; }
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
            if way.2 is Mixed {
                assert(more =~= seq![order@[n], order@[n + 1], order@[n + 2]]);
            } else {
                assert(more =~= seq![order@[n]]);
            }
            assert(more.last().0 == last_of);
            assert forall|w: World, here: Scope, i: int|
                has_plans(w, plans) && sound(ground(w), query, cols, here.row) && 0 <= i < more.len()
                implies #[trigger] worth(w, more[i].0, here,
                    ways::values_of(w.env, way, says(asked(ground(w), query, cols, here.row)))[i]) by {}
        }
    }

    /// The two keys that stand before the text of a field that holds numbers and
    /// texts: whether a row has it, then its number.
    #[verus_spec(
        with Ghost(cols): Ghost<meaning::Layout>, Ghost(says): Ghost<flow::Says>
        requires
            flow::worth_there(self.plans(), self.query@, cols, *read, says),
            sort_reads::settled_says(self.plans(), self.query@, cols, says),
        ensures
            final(order)@.len() == old(order)@.len() + 2,
            final(order)@.take(old(order)@.len() as int) =~= old(order)@,
            forall|e: Env|
                #![trigger picks::<Dir>(final(order)@[old(order)@.len() as int].1.formal(), e, Dir::Asc)]
                picks::<Dir>(final(order)@[old(order)@.len() as int].1.formal(), e, Dir::Asc),
            forall|e: Env, v: Place|
                v == sort_terms::taken_of(e, "cql:"@ + "sort_missing"@, Place::First, Place::Last)
                    ==> #[trigger] picks::<Place>(
                    final(order)@[old(order)@.len() as int].2.formal(), e, v),
            forall|e: Env|
                #![trigger picks::<Dir>(final(order)@[old(order)@.len() as int + 1].1.formal(), e, direction)]
                picks::<Dir>(final(order)@[old(order)@.len() as int + 1].1.formal(), e, direction),
            forall|e: Env, v: Place|
                v == sort_terms::taken_of(e, "cql:"@ + "sort_text"@, Place::First, Place::Last)
                    ==> #[trigger] picks::<Place>(
                    final(order)@[old(order)@.len() as int + 1].2.formal(), e, v),
            sort_reads::reads_as(self.plans(), self.query@, cols,
                final(order)@[old(order)@.len() as int].0, says,
                |e: Env, v: Value|
                    if v is Missing || v == Value::List(Seq::empty()) {
                        Value::Missing
                    } else {
                        Value::Int(1)
                    }),
            sort_reads::reads_as(self.plans(), self.query@, cols,
                final(order)@[old(order)@.len() as int + 1].0, says,
                |e: Env, v: Value| ways::number_key(v)),
    )]
    fn mixed_keys(
        &self,
        read: &Term,
        direction: Dir,
        at: ByteSpan,
        order: &mut Vec<(Term, Choice<Dir>, Choice<Place>)>,
    ) {
        proof_decl! {
            let ghost (plans, query) = (self.plans(), self.query@);
            let ghost (was, given) = (order@, *read);
        }
        proof! {
            lemma_picks_word(Dir::Asc);
            lemma_picks_word(direction);
        }
        // A row without the field stands before the numbers and the texts, or
        // behind both, and not between them.
        let there = placed::put(&self.s, Predicate::present(read.again()), at);
        let one = Term::constant(Constant::Int(1));
        proof_decl! { let ghost made = one; }
        let one = placed::term(&self.s, one, at);
        proof_decl! { let ghost cases_of = seq![(there, one)]; }
        proof! {
            assert forall|y: means::Term| #[trigger] says_term(one.formal(), y) implies y
                == means::Term::Const(Value::Int(1)) by {
                assert(says_term(made.formal(), y));
                lemma_constant_is(Constant::Int(1), y->Const_0);
            }
        }
        let cases = vec![(there, one)];
        proof! { assert(cases@ =~= cases_of); }
        let there = Term::choose(cases, None);
        proof_decl! { let ghost chosen = there; }
        let there = placed::term(&self.s, there, at);
        order.push((there, Choice::of(Dir::Asc), self.either("sort_missing")));
        // Values that are no numbers are put in the order of their text.
        proof_with! { Ghost(cols), Ghost(says) }
        let number = self.number_of_key(read, at);
        order.push((number, Choice::of(direction), self.either("sort_text")));
        proof! {
            assert(order@.take(was.len() as int) =~= was);
            sort_reads::lemma_there_term(plans, query, cols, given, says, chosen, cases_of,
                order@[was.len() as int].0);
        }
    }

    /// The last key of such a field: numbers that are equal are tied, for the next
    /// field to decide, and only what is no number goes on to its text.
    #[verus_spec(r =>
        with Ghost(cols): Ghost<meaning::Layout>, Ghost(says): Ghost<flow::Says>
        requires
            flow::worth_there(self.plans(), self.query@, cols, *read, says),
            sort_reads::settled_says(self.plans(), self.query@, cols, says),
            sort_reads::reads_as(self.plans(), self.query@, cols, last, says,
                |e: Env, v: Value| ways::in_letters(e, v)),
        ensures
            sort_reads::reads_as(self.plans(), self.query@, cols, r, says,
                |e: Env, v: Value| ways::tie(e, v)),
    )]
    fn tied(&self, read: &Term, last: Term, at: ByteSpan) -> Term {
        proof_decl! {
            let ghost (plans, query) = (self.plans(), self.query@);
            let ghost text = last;
        }
        proof_with! { Ghost(cols), Ghost(says) }
        let number = self.number_of_key(read, at);
        proof_decl! { let ghost number_of = number; }
        let there = placed::put(&self.s, Predicate::present(number), at);
        let one = Term::constant(Constant::Int(1));
        proof_decl! { let ghost made = one; }
        let one = placed::term(&self.s, one, at);
        proof_decl! { let ghost (one_of, cases_of) = (one, seq![(there, one)]); }
        proof! {
            assert forall|y: means::Term| #[trigger] says_term(one.formal(), y) implies y
                == means::Term::Const(Value::Int(1)) by {
                assert(says_term(made.formal(), y));
                lemma_constant_is(Constant::Int(1), y->Const_0);
            }
        }
        let cases = vec![(there, one)];
        proof! { assert(cases@ =~= cases_of); }
        let either = Term::choose(cases, Some(last));
        proof_decl! { let ghost chosen = either; }
        let tied = placed::term(&self.s, either, at);
        proof! {
            sort_reads::lemma_tie_term(plans, query, cols, says, number_of, one_of, text,
                chosen, cases_of, tied);
        }
        tied
    }

    /// Whether a value is a bool, which is a text to LogScale.
    #[verus_spec(r =>
        with Ghost(cols): Ghost<meaning::Layout>, Ghost(says): Ghost<flow::Says>
        requires
            flow::worth_there(self.plans(), self.query@, cols, *read, says),
            sort_reads::settled_says(self.plans(), self.query@, cols, says),
        ensures
            forall|w: World, here: Scope|
                has_plans(w, self.plans()) && #[trigger] sound(ground(w), self.query@, cols, here.row)
                    ==> true_when(w, r, here,
                        one(says(asked(ground(w), self.query@, cols, here.row))) is Bool),
    )]
    fn is_bool(&self, read: &Term, at: ByteSpan) -> Predicate {
        proof_decl! {
            let ghost (plans, query) = (self.plans(), self.query@);
            let ghost given = *read;
        }
        let args = vec![read.again()];
        proof! {
            assert(args@.len() == 1);
            assert(args@[0].formal() == given.formal());
            assert(args@.map_values(|t: Term| t.formal()) =~= seq![given].map_values(|t: Term| t.formal()));
        }
        let kind = Term::call("type_of", args);
        proof_decl! { let ghost kind_first = kind; }
        let kind = placed::term(&self.s, kind, at);
        let name = Term::text("bool");
        proof_decl! { let ghost name_first = name; }
        let name = placed::term(&self.s, name, at);
        proof_decl! { let ghost (kind_of, name_of) = (kind, name); }
        let names = vec![name];
        proof! { assert(names@ =~= seq![name_of]); }
        let boolean = index::test(kind, Op::Eq(None), names);
        proof_decl! { let ghost tested = boolean; }
        let boolean = placed::put(&self.s, boolean, at);
        proof_decl! { let ghost boolean_of = boolean; }
        proof! {
            assert forall|p: means::Predicate| #[trigger] crate::made::says(boolean_of.formal(), p)
                implies tests(p, kind_of, Op::Eq(None), seq![name_of]) by {
                assert(crate::made::says(tested.formal(), p));
            }
            assert forall|w: World, here: Scope|
                has_plans(w, plans) && #[trigger] sound(ground(w), query, cols, here.row)
                    implies true_when(w, boolean_of, here,
                        one(says(asked(ground(w), query, cols, here.row))) is Bool) by {
                let v = says(asked(ground(w), query, cols, here.row));
                assert(worth(w, given, here, v));
                sort_number::lemma_type_worth(w, kind_first, given, here, v);
                assert(worth(w, kind_of, here, type_said(v)));
                assert(worth(w, name_of, here, Value::Str("bool"@))) by {
                    assert forall|x: means::Term| #[trigger] says_term(name_of.formal(), x)
                        implies gives(w, x, here, Value::Str("bool"@)) by {
                        assert(says_term(name_first.formal(), x));
                        lemma_plain_gives(w, x, here, Value::Str("bool"@));
                    }
                }
                assert(one(v) == v);
                sort_number::lemma_is_bool(w, boolean_of, kind_of, name_of, Op::Eq(None), here, v);
            }
        }
        boolean
    }

    /// The number that a value is, exactly: a whole number that fits, else the
    /// double. A bool is a text to LogScale, and so is no number.
    #[verus_spec(r =>
        with Ghost(cols): Ghost<meaning::Layout>, Ghost(says): Ghost<flow::Says>
        requires
            flow::worth_there(self.plans(), self.query@, cols, *read, says),
            sort_reads::settled_says(self.plans(), self.query@, cols, says),
        ensures
            sort_reads::reads_as(self.plans(), self.query@, cols, r, says,
                |e: Env, v: Value| ways::number_key(v)),
    )]
    pub(in crate::cql) fn number_of_key(&self, read: &Term, at: ByteSpan) -> Term {
        proof_decl! {
            let ghost (plans, query) = (self.plans(), self.query@);
            let ghost given = *read;
        }
        proof_with! { Ghost(cols), Ghost(says) }
        let boolean = self.is_bool(read, at);
        let none = Term::constant(Constant::Missing);
        proof_decl! { let ghost none_first = none; }
        let none = placed::term(&self.s, none, at);
        let args = vec![read.again()];
        proof! {
            assert(args@.len() == 1);
            assert(args@[0].formal() == given.formal());
            assert(args@.map_values(|t: Term| t.formal()) =~= seq![given].map_values(|t: Term| t.formal()));
        }
        let whole = Term::call("cast", args);
        proof_decl! { let ghost whole_first = whole; }
        let whole = whole.with("to", Cast::Int);
        proof_decl! { let ghost whole_typed = whole; }
        let whole = whole.with("fraction", Fraction::Missing);
        proof_decl! { let ghost whole_made = whole; }
        let whole = placed::term(&self.s, whole, at);
        let args = vec![read.again()];
        proof! {
            assert(args@.len() == 1);
            assert(args@[0].formal() == given.formal());
            assert(args@.map_values(|t: Term| t.formal()) =~= seq![given].map_values(|t: Term| t.formal()));
        }
        let double = Term::call("cast", args);
        proof_decl! { let ghost double_first = double; }
        let double = double.with("to", Cast::Real);
        proof_decl! { let ghost double_made = double; }
        let double = placed::term(&self.s, double, at);
        let there = placed::put(&self.s, Predicate::present(whole.again()), at);
        proof_decl! { let ghost cases_of = seq![(boolean, none), (there, whole)]; }
        proof_decl! { let ghost (boolean_of, none_of, there_of, whole_of, double_of) = (boolean, none, there, whole, double); }
        let cases = vec![(boolean, none), (there, whole)];
        proof! { assert(cases@ =~= cases_of); }
        let chosen = Term::choose(cases, Some(double));
        proof_decl! { let ghost chosen_of = chosen; }
        let made = placed::term(&self.s, chosen, at);
        proof! {
            assert forall|y: means::Term| #[trigger] says_term(none_of.formal(), y) implies y
                == means::Term::Const(Value::Missing) by {
                assert(says_term(none_first.formal(), y));
                lemma_constant_is(Constant::Missing, y->Const_0);
            }
            assert forall|w: World, here: Scope|
                has_plans(w, plans) && #[trigger] sound(ground(w), query, cols, here.row)
                    implies worth(w, whole_of, here,
                        cast(says(asked(ground(w), query, cols, here.row)), Cast::Int, None, Fraction::Missing)) by {
                let v = says(asked(ground(w), query, cols, here.row));
                assert(worth(w, given, here, v));
                sort_number::lemma_exact_worth(w, whole_first, whole_typed, whole_made, given, here, v);
            }
            sort_reads::lemma_number_term(plans, query, cols, given, says, double_first, double_made, double_of);
            sort_number::lemma_number_choice(plans, query, cols, says, boolean_of, none_of, there_of,
                whole_of, double_of, chosen_of, cases_of, made);
        }
        made
    }

    /// The number that a value is, as a double: what an aggregate adds, and a calculation
    /// starts from. A bool is a text to LogScale, and so is no number.
    #[verus_spec(r =>
        with Ghost(cols): Ghost<meaning::Layout>, Ghost(says): Ghost<flow::Says>
        requires
            flow::worth_there(self.plans(), self.query@, cols, *read, says),
            sort_reads::settled_says(self.plans(), self.query@, cols, says),
        ensures
            sort_reads::reads_as(self.plans(), self.query@, cols, r, says,
                |e: Env, v: Value| ways::real_key(v)),
    )]
    pub(in crate::cql) fn real_of_key(&self, read: &Term, at: ByteSpan) -> Term {
        proof_decl! {
            let ghost (plans, query) = (self.plans(), self.query@);
            let ghost given = *read;
        }
        proof_with! { Ghost(cols), Ghost(says) }
        let boolean = self.is_bool(read, at);
        let none = Term::constant(Constant::Missing);
        proof_decl! { let ghost none_first = none; }
        let none = placed::term(&self.s, none, at);
        let args = vec![read.again()];
        proof! {
            assert(args@.len() == 1);
            assert(args@[0].formal() == given.formal());
            assert(args@.map_values(|t: Term| t.formal()) =~= seq![given].map_values(|t: Term| t.formal()));
        }
        let double = Term::call("cast", args);
        proof_decl! { let ghost double_first = double; }
        let double = double.with("to", Cast::Real);
        proof_decl! { let ghost double_made = double; }
        let double = placed::term(&self.s, double, at);
        proof_decl! { let ghost cases_of = seq![(boolean, none)]; }
        proof_decl! { let ghost (boolean_of, none_of, double_of) = (boolean, none, double); }
        let cases = vec![(boolean, none)];
        proof! { assert(cases@ =~= cases_of); }
        let chosen = Term::choose(cases, Some(double));
        proof_decl! { let ghost chosen_of = chosen; }
        let made = placed::term(&self.s, chosen, at);
        proof! {
            assert forall|y: means::Term| #[trigger] says_term(none_of.formal(), y) implies y
                == means::Term::Const(Value::Missing) by {
                assert(says_term(none_first.formal(), y));
                lemma_constant_is(Constant::Missing, y->Const_0);
            }
            sort_reads::lemma_number_term(plans, query, cols, given, says, double_first, double_made, double_of);
            sort_number::lemma_real_choice(plans, query, cols, says, boolean_of, none_of,
                double_of, chosen_of, cases_of, made);
        }
        made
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
    pub(super) fn open_value(&self, name: &str) -> Unknown {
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
    #[verus_spec(r =>
        ensures
            r matches Some(l) ==> orders::limit_given(args_of(*call)) is Some && sorts::counts(
                l.formal(),
                orders::limit_given(args_of(*call))->0,
            ),
    )]
    pub(super) fn rows(&self, call: &Call) -> Option<Limit<u32>> {
        let n = limit_written(call)?;
        let rows = if given(call, "limit").is_none() {
            Limit::by(From::Default, n)
        } else {
            Limit::stated(n)
        };
        proof! {
            assert forall|c: means::Choice<nat>| #[trigger] form::count(rows.formal()) == Some(c)
                implies c == means::Choice::Set(n as nat) by {
                lemma_count(n, c);
                if rows.formal() != n.formal() {
                    assert(rows.formal() == by_whom(n.formal(), From::Default));
                }
            }
        }
        Some(rows)
    }

    /// The order `head()` takes the first rows of, and `tail()` the last: that of
    /// the time of the events, whatever order a `sort()` left. None where no one column
    /// has it.
    pub(super) fn ends_order(
        &mut self,
        flow: &mut Flow,
        at: ByteSpan,
        tail: bool,
    ) -> Option<Order> {
        // Where no one column has the time of a row, a row may have none: "the search
        // will report the error" (functions-tail), which no module says.
        let field = time_written(&flow.cols)?;
        let by = By {
            field: field.to_owned(),
            descending: false,
            number: true,
        };
        Some(self.order_by(flow, at, vec![by], tail))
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
