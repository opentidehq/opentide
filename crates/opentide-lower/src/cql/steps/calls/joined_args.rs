//! What `join()` and `!join()` read of their arguments, and what the pages say of a call
//! read so (`stages::read::joins::join_says`). For [`joined_all`](super::joined_all).
use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_cql::reading::Arg;
use opentide_cql::reading::Call;
use vstd::prelude::*;

use super::super::super::names::chars_of;
use super::super::super::steps::written::{given, text_written};
use super::super::super::{Columns, Flow, Lowerer};
use crate::form::{From, Limit};

#[cfg(verus_keep_ghost)]
use super::super::super::flow::Stage;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::chain::first_layout;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::joins_all::{keyed, mark};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::joins_made::read_stays;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::ways::columns as way_columns;
#[cfg(verus_keep_ghost)]
use super::super::super::meaning::{args_of, argument, column_of};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::joins::{join_limit, join_max};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::columns::{names_given, of_parameters, once_each, spelled};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::joins::{
    braced, either_word, inner, join_says, joined, names_or_none, number_given, source_of,
    stage_tried,
};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::orders::counted;
#[cfg(verus_keep_ghost)]
use super::super::super::steps::sorts::lemma_no_count;
#[cfg(verus_keep_ghost)]
use super::super::chain::staged;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use crate::made::nodes::by_whom;
#[cfg(verus_keep_ghost)]
use opentide_cql::reading::Pipeline;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;

verus! {

/// The parameters that a call of `join()` may write here.
pub(super) open spec fn taken_parameters() -> Seq<Text> {
    seq!["query"@, "field"@, "key"@, "include"@, "mode"@, "max"@, "limit"@, "start"@, "end"@]
}

/// What the pages say of a call whose arguments are read as here.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_says_joined(
    query: Text,
    call: Call,
    depth: nat,
    negated: bool,
    pipeline: Pipeline,
    query_arg: Arg,
    under: Stage,
    fields: Seq<Text>,
    names: Seq<Text>,
    include: Seq<Text>,
    max: nat,
    limit: nat,
    left: bool,
)
    requires
        !call.stray,
        of_parameters(args_of(call), taken_parameters()),
        once_each(args_of(call)),
        names_given(args_of(call), "field"@) == Some(fields),
        if argument(args_of(call), "key"@) is Some {
            names_given(args_of(call), "key"@) == Some(names)
        } else {
            names == fields
        },
        names_or_none(args_of(call), "include"@) == Some(include),
        number_given(args_of(call), "max"@, join_max(), 1, None) == Some(max),
        number_given(args_of(call), "limit"@, join_limit(), 1, Some(200000)) == Some(limit),
        either_word(args_of(call), "mode"@, "inner"@, "left"@) == Some(left),
        negated ==> argument(args_of(call), "mode"@) is None,
        argument(args_of(call), "query"@) == Some(query_arg),
        braced(query_arg) == Some(pipeline),
        inner(query, first_layout(), pipeline, depth, under),
        fields.len() > 0,
        names.len() == fields.len(),
    ensures
        join_says(
            query,
            call,
            depth,
            negated,
            joined(
                source_of(query, args_of(call)),
                under,
                fields,
                names,
                include,
                max,
                limit,
                left,
                negated,
            ),
        ),
{
    let args = args_of(call);
    let taken = taken_parameters();
    let all = seq![
        "field"@,
        "key"@,
        "include"@,
        "max"@,
        "limit"@,
        "mode"@,
        "query"@,
        "start"@,
        "end"@,
        "repo"@,
        "view"@,
        "live"@,
    ];
    assert forall|k: int| 0 <= k < args.len() implies all.contains((#[trigger] args[k]).0) by {
        assert(taken.contains(args[k].0));
        let j = choose|j: int| 0 <= j < taken.len() && taken[j] == args[k].0;
        assert(all[6] == taken[0] && all[0] == taken[1] && all[1] == taken[2] && all[2]
            == taken[3]);
        assert(all[5] == taken[4] && all[3] == taken[5] && all[4] == taken[6] && all[7]
            == taken[7]);
        assert(all[8] == taken[8]);
    }
    assert(of_parameters(args, all));
    assert(stage_tried(under));
    reveal_with_fuel(join_says, 2);
}

} // verus!
/// A whole number from 1 as it is written, up to `most`.
#[expect(clippy::manual_range_contains, reason = "what Verus reads")]
#[expect(clippy::cast_lossless, reason = "Verus reads the casts")]
#[expect(
    clippy::cast_possible_truncation,
    reason = "the number is at most `most`"
)]
#[verus_spec(r =>
    ensures
        r matches Some(n) ==> t_counts(text@, n as nat) && 1 <= n <= most,
)]
fn whole_from_one(text: &str, most: u32) -> Option<u32> {
    let all = chars_of(text);
    if all.is_empty() {
        return None;
    }
    // The count so far, held at one above the most.
    let past: u64 = most as u64 + 1;
    let mut n: u64 = 0;
    let mut at = 0;
    proof! { assert(text@.take(0) =~= Seq::empty()); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            at <= all@.len(),
            all@ == text@,
            past == most + 1,
            n <= past,
            counted(text@.take(at as int)) matches Some(c) && n == if c <= most {
                c
            } else {
                past as nat
            },
        decreases all@.len() - at,
    ))]
    while at < all.len() {
        let c = all[at];
        proof! {
            assert(text@.take(at + 1).drop_last() =~= text@.take(at as int));
            assert(text@.take(at + 1).last() == c);
        }
        if !('0' <= c && c <= '9') {
            proof! { lemma_no_count(text@, at + 1); }
            return None;
        }
        let digit = c as u64 - '0' as u64;
        n = n * 10 + digit;
        if n > most as u64 {
            n = past;
        }
        at += 1;
    }
    proof! { assert(text@.take(at as int) =~= text@); }
    if n < 1 || n > most as u64 {
        None
    } else {
        Some(n as u32)
    }
}

verus! {

/// A text that writes a whole number.
pub(super) open spec fn t_counts(t: Text, n: nat) -> bool {
    t.len() > 0 && counted(t) == Some(n)
}

} // verus!
/// `max` or `limit`: the number, and the limit that the module writes for it, which says
/// whether the query states it.
#[verus_spec(r =>
    requires
        1 <= left_out <= most,
    ensures
        r matches Some((limit, n)) ==> number_given(args_of(*call), parameter@, left_out as nat, 1, None)
            == Some(n as nat) && 1 <= n <= most
            && (limit.formal() == n.formal() || limit.formal() == by_whom(n.formal(), From::Default)),
)]
pub(super) fn number_written(
    call: &Call,
    parameter: &str,
    left_out: u32,
    most: u32,
) -> Option<(Limit<u32>, u32)> {
    match given(call, parameter) {
        None => {
            let limit = Limit::by(From::Default, left_out);
            proof! { assert(limit.formal() =~= by_whom(left_out.formal(), From::Default)); }
            Some((limit, left_out))
        }
        Some(arg) => {
            let text = text_written(arg)?;
            let n = whole_from_one(text.as_str(), most)?;
            Some((Limit::stated(n), n))
        }
    }
}

/// Whether `mode` asks for a left join: "inner" or "left", and "inner" where it is not
/// given.
#[verus_spec(r =>
    ensures
        r matches Some(left) ==> either_word(args_of(*call), "mode"@, "inner"@, "left"@) == Some(left),
)]
pub(super) fn mode_written(call: &Call) -> Option<bool> {
    proof! {
        reveal_strlit("inner");
        reveal_strlit("left");
    }
    let Some(arg) = given(call, "mode") else {
        return Some(false);
    };
    let word = text_written(arg)?;
    if word.as_str() == "inner" {
        Some(false)
    } else if word.as_str() == "left" {
        Some(true)
    } else {
        None
    }
}

/// Whether no column that keeps the order of a sort is one that a join writes: `$k<n>`
/// for a key, or `$hit`.
#[verus_spec(r =>
    ensures
        r ==> apart_from_join(way_columns(cols.kept().1)),
)]
pub(super) fn order_apart(cols: &Columns) -> bool {
    let mut next = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            next <= cols.sorted@.len(),
            forall|i: int| 0 <= i < next ==> not_of_a_join((#[trigger] cols.sorted@[i]).column@),
        decreases cols.sorted@.len() - next,
    ))]
    while next < cols.sorted.len() {
        let column = cols.sorted[next].column.as_str();
        proof! {
            reveal_strlit("$hit");
        }
        if column == "$hit"
            || (column.unicode_len() >= 2 && column.get_char(0) == '$' && column.get_char(1) == 'k')
        {
            return false;
        }
        next += 1;
    }
    proof! {
        let ways = cols.kept().1;
        let of = way_columns(ways);
        assert(ways.len() == cols.sorted@.len());
        assert forall|i: int| 0 <= i < of.len() implies not_of_a_join(#[trigger] of[i]) by {
            assert(ways[i] == cols.sorted@[i].says());
            cols.sorted@[i].lemma_says_column();
        }
        assert forall|i: nat| !of.contains(#[trigger] keyed(i as int)) by {
            if of.contains(keyed(i as int)) {
                let j = choose|j: int| 0 <= j < of.len() && of[j] == keyed(i as int);
                assert(not_of_a_join(of[j]));
                assert(keyed(i as int)[0] == '$' && keyed(i as int)[1] == 'k');
            }
        }
        if of.contains(mark()) {
            let j = choose|j: int| 0 <= j < of.len() && of[j] == mark();
            assert(not_of_a_join(of[j]));
        }
        assert forall|i: int| 0 <= i implies !of.contains(#[trigger] keyed(i)) by {
            assert(!of.contains(keyed((i as nat) as int)));
        }
    }
    true
}

verus! {

/// A column that is neither the mark nor one of a key.
spec fn not_of_a_join(c: Text) -> bool {
    c != "$hit"@ && !(c.len() >= 2 && c[0] == '$' && c[1] == 'k')
}

/// No column of these is one that a join writes.
pub(super) open spec fn apart_from_join(of: Seq<Text>) -> bool {
    &&& !of.contains(mark())
    &&& forall|i: int| 0 <= i ==> !of.contains(#[trigger] keyed(i))
}

} // verus!
/// Whether the column of a field still holds it in a row that a left join found nothing
/// for: `@timestamp`, `@ingesttimestamp` and `@id` are read from the event until a stage
/// has set them.
#[verus_spec(r =>
    ensures
        r ==> read_stays(cols.layout(), name@),
)]
pub(super) fn stays_read(cols: &Columns, name: &str) -> bool {
    proof! {
        super::super::super::lemma_columns_of(cols.made.of(), name@);
        reveal_strlit("@timestamp");
        reveal_strlit("@ingesttimestamp");
        reveal_strlit("@id");
    }
    cols.made.contains(name)
        || (name != "@timestamp" && (cols.changed || (name != "@ingesttimestamp" && name != "@id")))
}

#[verus_verify]
impl Lowerer<'_> {
    /// The flow over the events that the subquery of a call reads. A call that gives
    /// `start` or `end` is left to the vendor.
    #[verus_spec(r =>
        requires
            of_parameters(args_of(*call), taken_parameters()),
        ensures
            r matches Some(f) ==> f.told(self.query@, self.plans()) && staged(f)
                && f.cols.layout() == first_layout() && f.may() == source_of(self.query@, args_of(*call)),
    )]
    pub(super) fn of_subquery(&self, call: &Call, at: ByteSpan) -> Option<Flow> {
        if given(call, "start").is_some() || given(call, "end").is_some() {
            return None;
        }
        let flow = self.subquery_flow(at);
        proof! {
            let args = args_of(*call);
            reveal_strlit("repo");
            reveal_strlit("view");
            lemma_not_taken(args, "repo"@);
            lemma_not_taken(args, "view"@);
        }
        Some(flow)
    }
}

verus! {

/// Where every argument is of a parameter taken here, `repo` and `view` have none.
proof fn lemma_not_taken(args: Seq<(Text, Arg)>, name: Text)
    requires
        of_parameters(args, taken_parameters()),
        name == "repo"@ || name == "view"@,
    ensures
        argument(args, name) is None,
    decreases args.len(),
{
    reveal_strlit("repo");
    reveal_strlit("view");
    reveal_strlit("query");
    reveal_strlit("field");
    reveal_strlit("key");
    reveal_strlit("include");
    reveal_strlit("mode");
    reveal_strlit("max");
    reveal_strlit("limit");
    reveal_strlit("start");
    reveal_strlit("end");
    if args.len() > 0 {
        let taken = taken_parameters();
        let rest = args.skip(1);
        assert(taken.contains(args[0].0));
        let j = choose|j: int| 0 <= j < taken.len() && taken[j] == args[0].0;
        assert(taken[j].len() != name.len() || taken[j][0] != name[0]);
        assert forall|i: int| 0 <= i < rest.len() implies taken.contains(
            (#[trigger] rest[i]).0,
        ) by {
            assert(rest[i] == args[i + 1]);
        }
        lemma_not_taken(rest, name);
    }
}

} // verus!
