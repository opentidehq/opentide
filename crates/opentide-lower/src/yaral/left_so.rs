//! What `returned::lemma_returned` asks of the lowering that `assemble` leaves is so of each rule
//! that reads events.
//!
//! The theorem of a whole rule needs that some input of the lowering that is left has a time and none
//! is a stage's rows, that no thing of `match` is one for which the joined rows are tested, and that
//! no count is taken from the rows in the end. Each is proved of every ordinary rule that reads some
//! events ([`lemma_leaves_so`]), the last where neither `outcome` nor `condition` has a part that may
//! be counted ([`counts_nothing`]). So none is a premise, and what is left of them is that no number
//! of the query is too large for the module.
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::json as formal;
use opentide_semantics::value::Text;
use opentide_yaral::reading::{Kind, Line, Part, Query, Says, Window as Matched};
use vstd::prelude::*;

use super::Lowering;
use super::clauses::timed_unsplit;
use super::exists::{counts_variable, line_counts, may_count, part_counts};
use super::fields::Input;
use super::fits::comes_from;
use super::handing::lemma_all_assigned;
use super::joins::events_at;
use super::lines::{Steps, are_lines};
use super::lone::{own_line, reads_only};
use super::meaning::stages::events::{Ctx as Pages, source_of};
use super::meaning::stages::reads::{from_of, sides, variables};
use super::ordinary::{
    Made as Lines, compared, lemma_events_made, made_right, ordinary_lines, var_of,
};
use super::parts::{children, lemma_child_below, preorder, preorders_under};
use super::plans::{equals_in_line, equals_one};
use super::query::{Read, assembled_by, read_by};
use super::read_vars::lemma_names_variables;
use super::returned::is_ordinary_rule;
use super::sourced::inputs_sourced;
use super::started::{
    are_found, has_var, in_match, is_new, joins_some, keys_said, lemma_groups, lemma_names_read,
    lemma_starts, names_field, names_first, names_input, nothing_later, said_by,
};
use super::stood::{
    assigns, defined, defines, is_line, is_test, line_at, plain_lines, plain_query,
};
use super::tied::{
    are_tied, lemma_query_grown, lemma_query_made, lemma_same_inputs, lemma_tied_grown,
};
use super::whole::{Joining, Made, Whole, asks_a_value, is_made, of_a_column, says_values};
use super::zeroed::{lemma_zero_found, sources_meant, zeros_plain};

verus! {

/// Whether a rule reads some events or detections.
pub(super) open spec fn reads_events(ctx: Pages) -> bool {
    exists|v: Text| #[trigger]
        variables(ctx.query).contains(v) && (source_of(ctx, v) is Events || source_of(
            ctx,
            v,
        ) is Detections)
}

/// Whether a part is none that may be counted: no `#x`, and neither a placeholder nor a field of
/// one.
pub(super) open spec fn part_uncounted(query: Query, part: Part) -> bool {
    match part.is {
        Kind::Count(_) => false,
        Kind::Variable(v) => !assigns(query, v@),
        Kind::Field(path) => path.of@.len() > 0 ==> !assigns(query, path.of@),
        _ => true,
    }
}

/// Whether a line has none.
pub(super) open spec fn line_uncounted(query: Query, line: Line) -> bool {
    match line.says {
        Says::Cross(variables) => forall|i: int|
            0 <= i < variables@.len() ==> !assigns(query, (#[trigger] variables@[i])@),
        _ => said_by(line) matches Some(expr) ==> forall|i: int|
            0 <= i < preorder(expr).len() ==> part_uncounted(query, #[trigger] preorder(expr)[i]),
    }
}

/// Whether no line of `outcome` or `condition` has one.
pub(super) open spec fn counts_nothing(query: Query) -> bool {
    &&& forall|k: int|
        0 <= k < query.outcome@.len() ==> line_uncounted(query, #[trigger] query.outcome@[k])
    &&& forall|k: int|
        0 <= k < query.condition@.len() ==> line_uncounted(query, #[trigger] query.condition@[k])
}

/// Then the lowering counts nothing, as each of its placeholders is assigned by a line.
proof fn lemma_counts_no_line(l: Lowering, query: Query)
    requires
        counts_nothing(query),
        forall|name: Text| #[trigger] l.placeholders.at(name) is Some ==> assigns(query, name),
    ensures
        !may_count(l, query),
{
    assert forall|line: Line| line_uncounted(query, line) implies !#[trigger] line_counts(
        l,
        line,
    ) by {
        if line_counts(l, line) {
            if let Says::Cross(variables) = line.says {
                let i = choose|i: int|
                    0 <= i < variables@.len() && counts_variable(l, (#[trigger] variables@[i])@);
                assert(!assigns(query, variables@[i]@));
            } else {
                let expr = said_by(line)->0;
                let i = choose|i: int|
                    0 <= i < preorder(expr).len() && part_counts(l, #[trigger] preorder(expr)[i]);
                assert(part_uncounted(query, preorder(expr)[i]));
            }
        }
    }
}

/// Each part of a test of one event is one too.
proof fn lemma_reads_within(part: Part, v: Text)
    requires
        reads_only(part, v),
    ensures
        forall|k: int|
            0 <= k < preorder(part).len() ==> reads_only(#[trigger] preorder(part)[k], v),
    decreases part, 1nat, 0nat,
{
    let n = children(part).len();
    lemma_reads_under(part, v, n);
    let under = preorders_under(part, n);
    assert(preorder(part) =~= seq![part] + under);
    assert forall|k: int| 0 <= k < preorder(part).len() implies reads_only(
        #[trigger] preorder(part)[k],
        v,
    ) by {
        if k > 0 {
            assert(preorder(part)[k] == under[k - 1]);
        }
    }
}

proof fn lemma_reads_under(part: Part, v: Text, n: nat)
    requires
        n <= children(part).len(),
        reads_only(part, v),
    ensures
        forall|k: int|
            0 <= k < preorders_under(part, n).len() ==> reads_only(
                #[trigger] preorders_under(part, n)[k],
                v,
            ),
    decreases part, 0nat, n,
{
    if n > 0 {
        let one = children(part)[n - 1];
        lemma_child_below(part, n - 1);
        lemma_reads_under(part, v, (n - 1) as nat);
        lemma_reads_within(one, v);
        let before = preorders_under(part, (n - 1) as nat);
        let all = preorders_under(part, n);
        assert(all =~= before + preorder(one));
        assert forall|k: int| 0 <= k < all.len() implies reads_only(#[trigger] all[k], v) by {
            if k >= before.len() {
                assert(all[k] == preorder(one)[k - before.len()]);
            } else {
                assert(all[k] == before[k]);
            }
        }
    }
}

/// No line of an ordinary query gives a variable the column of a data table.
#[verifier::spinoff_prover]
proof fn lemma_no_column(query: Query, name: Text)
    requires
        ordinary_lines(query),
    ensures
        !of_a_column(query, name),
{
    if of_a_column(query, name) {
        let i = choose|i: int|
            0 <= i < query.events@.len() && equals_in_line(#[trigger] query.events@[i], name);
        assert(is_line(query, i));
        let part = line_at(query, i);
        let m = choose|m: int|
            0 <= m < preorder(part).len() && equals_one(#[trigger] preorder(part)[m], name, false);
        let one = preorder(part)[m];
        if defined(part) is None {
            assert(is_test(query, i));
            let path = compared(part)->0;
            assert(own_line(part, path));
            lemma_reads_within(part, path.of@);
            assert(reads_only(one, path.of@));
            assert(sides(one).len() == 0);
        } else {
            lemma_sides_of_definition(part, m);
        }
    }
}

/// A line that gives a placeholder a field has no other `=` in it.
proof fn lemma_sides_of_definition(part: Part, m: int)
    requires
        defined(part) is Some,
        0 <= m < preorder(part).len(),
    ensures
        forall|name: Text| !#[trigger] equals_one(preorder(part)[m], name, false),
{
    if let Kind::Compare(a, _, b, _) = part.is {
        let under = children(part);
        assert(under =~= seq![*a, *b]);
        assert(children(*a).len() == 0 && children(*b).len() == 0);
        assert(preorder(*a) =~= seq![*a] && preorder(*b) =~= seq![*b]);
        lemma_child_below(part, 0);
        lemma_child_below(part, 1);
        assert(under[0] == *a && under[1] == *b);
        assert(preorders_under(part, 0) =~= Seq::empty());
        assert(preorders_under(part, 1) =~= seq![*a]);
        assert(preorders_under(part, 2) =~= seq![*a, *b]);
        assert(preorder(part) =~= seq![part, *a, *b]);
        assert(!(a.is is Column) && !(b.is is Column));
        assert(sides(*a).len() == 0 && sides(*b).len() == 0);
    }
}

/// No thing that an ordinary rule groups by is one for which its joined rows are tested.
#[verifier::spinoff_prover]
proof fn lemma_values_none(m: Lines, ctx: Pages, l: Lowering)
    requires
        made_right(m, ctx.query),
        plain_query(ctx),
        ordinary_lines(ctx.query),
        sources_meant(m, ctx),
        zeros_plain(ctx),
        keys_said(l, ctx.query),
        l.placeholders == m.mid.placeholders,
    ensures
        !says_values(l, ctx.query),
{
    let query = ctx.query;
    if says_values(l, query) {
        let y = choose|y: Text| #[trigger] asks_a_value(l, query, y);
        lemma_no_column(query, y);
        lemma_all_assigned(
            m.was,
            m.mid,
            m.is,
            query,
            m.lines,
            m.at,
            m.used,
            m.none,
            m.had,
            m.sides,
            m.steps,
            m.by,
            y,
        );
        let c = choose|c: int| #[trigger] defines(query, c, y);
        assert(!names_field(query, y));
        assert(in_match(query, y));
        lemma_zero_found(m, ctx, l, y);
    }
}

/// Each input of `events` is read from what the meaning reads its variable from.
#[verifier::spinoff_prover]
proof fn lemma_sources_so(m: Lines, ctx: Pages, inputs: Seq<Input>)
    requires
        m.was.inputs@ == inputs,
        plain_query(ctx),
        joins_some(ctx.query),
        ctx.query.matched@.len() <= 1,
        are_found(inputs, ctx.query),
        inputs_sourced(ctx.query, inputs),
    ensures
        sources_meant(m, ctx),
{
    let query = ctx.query;
    let some = choose|v: Text| #[trigger] names_input(query, v);
    assert forall|i: int| 0 <= i < m.was.inputs@.len() implies comes_from(
        (#[trigger] m.was.inputs@[i]).source,
        source_of(ctx, var_of(m, i)),
    ) && variables(query).contains(var_of(m, i)) by {
        let v = inputs[i].var@;
        assert(names_input(query, some) ==> names_input(query, inputs[i].var@));
        lemma_names_variables(query, v);
        assert(source_of(ctx, v) == from_of(query, Set::empty(), v));
    }
}

/// No thing that such a rule groups by is one for which its joined rows are tested.
#[verifier::spinoff_prover]
proof fn lemma_values_so<'a, 's, 'p>(
    before: Lowering<'a, 's>,
    end: Lowering<'a, 's>,
    of: Whole<'a, 's>,
    made: Made<'a, 's>,
    j: formal::Json,
    ctx: Pages,
    asked: Matched,
    read: Read<'p>,
)
    requires
        assembled_by(before, end, of, made, j, ctx.query, read),
        is_ordinary_rule(ctx, asked),
        is_new(before),
        are_lines(made.first, ctx.query.outcome@, made.grouped),
    ensures
        !says_values(of.l, ctx.query),
{
    hide(is_made);
    hide(zeros_plain);
    let query = ctx.query;
    let (first, then) = lemma_query_grown(before, of, made, j, query, read);
    lemma_starts(before, first, then, query, made.first, read);
    lemma_names_read(before, first, then, query, made.first, read);
    assert(names_first(before, query, first, read.names@));
    assert(nothing_later(query) && query.setup@.len() == 0);
    lemma_events_made(first, then, query, read.events, read.events);
    let m = choose|m: Lines| #[trigger]
        made_right(m, query) && m.l == then && m.was.inputs == first.inputs;
    lemma_same_inputs(m, query);
    lemma_sources_so(m, ctx, first.inputs@);
    lemma_values_none(m, ctx, of.l);
}

/// What `assemble` leaves of an ordinary rule: no thing of `match` is one for which the joined rows
/// are tested, some input has a time where the rule reads events, and nothing is counted that no line
/// may ask for.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_leaves_so<'a, 's, 'p>(
    before: Lowering<'a, 's>,
    end: Lowering<'a, 's>,
    of: Whole<'a, 's>,
    made: Made<'a, 's>,
    j: formal::Json,
    ctx: Pages,
    asked: Matched,
    read: Read<'p>,
)
    requires
        assembled_by(before, end, of, made, j, ctx.query, read),
        is_ordinary_rule(ctx, asked),
        is_new(before),
        are_lines(before, ctx.query.outcome@, true),
    ensures
        !says_values(end, ctx.query),
        reads_events(ctx) ==> timed_unsplit(end),
        counts_nothing(ctx.query) ==> of.counted.len() == 0,
        end.session.source() == before.session.source(),
        end.profile == before.profile,
{
    hide(is_made);
    hide(zeros_plain);
    let query = ctx.query;
    lemma_groups(before, query, made.first, read);
    assert(are_lines(made.first, query.outcome@, made.grouped)) by {
        let (first, then) = choose|first: Lowering, then: Lowering| #[trigger]
            read_by(before, first, then, query, made.first, read);
        lemma_starts(before, first, then, query, made.first, read);
    }
    assert(made.first.session.source() == before.session.source() && made.first.profile
        == before.profile) by {
        let (first, then) = choose|first: Lowering, then: Lowering| #[trigger]
            read_by(before, first, then, query, made.first, read);
        lemma_starts(before, first, then, query, made.first, read);
    }
    lemma_values_so(before, end, of, made, j, ctx, asked, read);
    assert(end == (Lowering { session: end.session, ..of.l }));
    if says_values(end, query) {
        let name = choose|name: Text| #[trigger] asks_a_value(end, query, name);
        assert(asks_a_value(of.l, query, name));
    }
    let (steps, parts, lines, join) = lemma_query_made(before, of, made, j, query, read);
    lemma_tied_grown(of, made, query, steps, parts, lines, join);
    if reads_events(ctx) {
        lemma_timed_so(of, made, ctx, steps, parts, lines, join);
        assert(end.inputs == join.l.inputs);
        let i = choose|i: int| #[trigger] events_at(join.l, i);
        assert(events_at(end, i));
        assert forall|i: int| 0 <= i < end.inputs@.len() implies !((
        #[trigger] end.inputs@[i]).source is Stage) by {
            assert(!(join.l.inputs@[i].source is Stage));
        }
    }
    if counts_nothing(query) {
        lemma_uncounted_so(of, made, query, steps, parts, lines, join);
    }
}

/// The inputs of the joins have a time and are no stage's rows.
#[verifier::spinoff_prover]
proof fn lemma_timed_so(
    of: Whole,
    made: Made,
    ctx: Pages,
    steps: Steps,
    parts: Seq<Part>,
    lines: Lines,
    join: Joining,
)
    requires
        are_tied(of, made, ctx.query, steps, parts, lines, join),
        plain_query(ctx),
        ctx.query.matched@.len() <= 1,
        reads_events(ctx),
    ensures
        timed_unsplit(join.l),
{
    let query = ctx.query;
    let v = choose|v: Text| #[trigger]
        variables(query).contains(v) && (source_of(ctx, v) is Events || source_of(
            ctx,
            v,
        ) is Detections);
    lemma_names_variables(query, v);
    assert(names_input(query, v));
    assert(has_var(lines.was.inputs@, v));
    let i = choose|i: int|
        0 <= i < lines.was.inputs@.len() && (#[trigger] lines.was.inputs@[i]).var@ == v;
    assert(join.l.inputs@[i].var@ == v);
    assert(source_of(ctx, v) == from_of(query, Set::empty(), v));
    assert(events_at(join.l, i));
    assert forall|i: int| 0 <= i < join.l.inputs@.len() implies !((
    #[trigger] join.l.inputs@[i]).source is Stage) by {
        assert(comes_from(
            join.l.inputs@[i].source,
            from_of(query, Set::empty(), join.l.inputs@[i].var@),
        ));
    }
}

/// Nothing is counted of a query that asks for no count.
#[verifier::spinoff_prover]
proof fn lemma_uncounted_so(
    of: Whole,
    made: Made,
    query: Query,
    steps: Steps,
    parts: Seq<Part>,
    lines: Lines,
    join: Joining,
)
    requires
        are_tied(of, made, query, steps, parts, lines, join),
        plain_lines(query),
        counts_nothing(query),
    ensures
        of.counted.len() == 0,
{
    assert forall|name: Text| #[trigger] join.l.placeholders.at(name) is Some implies assigns(
        query,
        name,
    ) by {
        lemma_all_assigned(
            lines.was,
            lines.mid,
            lines.is,
            query,
            lines.lines,
            lines.at,
            lines.used,
            lines.none,
            lines.had,
            lines.sides,
            lines.steps,
            lines.by,
            name,
        );
    }
    lemma_counts_no_line(join.l, query);
}

} // verus!
