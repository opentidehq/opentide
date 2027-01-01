//! There is a query that is the rule of `yaral::rule_asked`.
//!
//! What is proved ([`example`]): a query with the lines of that rule can be made, as the reader
//! makes one, and is it (`rule_asked::is_rule_of_two`). So what the theorems ask of a query alone,
//! which `rule_asked::lemma_rule_asked` has of such a rule, holds of one all at once.
//!
//! Of everything that `ruled::lemma_rule_gives` asks at once of such a rule (`ruled::is_asked`),
//! [`lemma_mostly_asked`] shows what is asked of the query, and `is_left_asked` is the rest: of the
//! lowering what is no theorem yet, and of the world all. That some events meet the rest is not
//! shown.
//!
//! Only code that Verus alone reads: a normal build has none of it.
use opentide_core::ByteSpan;
use opentide_yaral::reading::{
    Argument, Call, Kind, Line, Matched, Part, Path, Query, Says, Sign, Step, Window, WindowKind,
};
use vstd::prelude::*;

use super::Lowering;
use super::aggs_read::has_function;
use super::allowed::aggregates_alone;
use super::clauses::timed_unsplit;
use super::conditions::lines_covered;
use super::exists::denies_none;
use super::fits::input_of;
use super::joins::all_there;
use super::lines::{Steps, are_lines};
use super::meaning::stages::conditions::may_lack;
use super::meaning::stages::copies::groups_read;
use super::meaning::stages::events::{Ctx as Pages, source_of};
use super::meaning::stages::groups::{spans_of, window_of};
use super::meaning::stages::reads::{match_by, variables};
use super::ordinary::{Made as Lines, ordinary_lines};
use super::query::{Read, has_joins};
use super::rule_asked::{is_rule_of_two, lemma_rule_asked, names_told};
use super::ruled::{Given, Grouped, is_asked, is_fed, is_grouped};
use super::started::{is_new, joins_two, names_plain, starts_plainly};
use super::stood::{keeps_case, plain_lines};
use super::tied::are_tied;
use super::whole::{Joining, Made, Whole, is_plan_of, says_values};
use crate::told::{rows::within, second};
use opentide_semantics::env::Scope;
use opentide_semantics::json as formal;
use opentide_semantics::meaning::World;
use opentide_semantics::value::Text;
use vstd::std_specs::btree::btree_set_inv;

verus! {

/// Whether a part is a field of a variable.
spec fn is_read(part: Part, var: &str) -> bool {
    part.is matches Kind::Field(path) && path.known && path.of@ == var@
}

fn field(var: &str, a: &str, b: &str, at: ByteSpan) -> (r: Part)
    ensures
        is_read(r, var),
{
    let steps = vec![Step::Name(a.to_owned()), Step::Name(b.to_owned())];
    Part { at, is: Kind::Field(Path { of: var.to_owned(), steps, known: true }) }
}

fn variable(name: &str, at: ByteSpan) -> (r: Part)
    ensures
        r.is matches Kind::Variable(x) && x@ == name@,
{
    Part { at, is: Kind::Variable(name.to_owned()) }
}

fn compared(left: Part, sign: Sign, right: Part, at: ByteSpan) -> (r: Part)
    ensures
        r.at == at,
        r.is matches Kind::Compare(a, by, b, nocase) && *a == left && by == sign && *b == right
            && !nocase,
{
    Part { at, is: Kind::Compare(Box::new(left), sign, Box::new(right), false) }
}

fn line(at: ByteSpan, part: Part) -> (r: Line)
    ensures
        r.at == at,
        r.says == Says::Part(part),
{
    Line { at, says: Says::Part(part) }
}

/// The field that a part is.
spec fn path_of(part: Part) -> Path {
    match part.is {
        Kind::Field(path) => path,
        _ => arbitrary(),
    }
}

/// The rule of two events that share `$ip`.
fn example(at: ByteSpan) -> (r: Query)
    ensures
        exists|a: Path, b: Path, login: Path, id: Path| #[trigger]
            is_rule_of_two(r, a, b, login, id, "ip"@) && names_told(a, b, "ip"@),
{
    let first = field("e1", "principal", "ip", at);
    let second = field("e2", "principal", "ip", at);
    let kind = field("e1", "metadata", "event_type", at);
    let id = field("e1", "metadata", "id", at);
    let ghost (a, b, login, of) = (path_of(first), path_of(second), path_of(kind), path_of(id));
    let text = Part { at, is: Kind::Text(vec!["USER_LOGIN".to_owned()]) };
    let events =
        vec![
        line(at, compared(first, Sign::Eq, variable("ip", at), at)),
        line(at, compared(second, Sign::Eq, variable("ip", at), at)),
        line(at, compared(kind, Sign::Eq, text, at)),
    ];
    let window = Window { at, seconds: Some(300), kind: WindowKind::Hop };
    let matched = vec![Matched { at, by: vec![variable("ip", at)], window: Some(window) }];
    let id = Argument { at, name: None, value: Some(id), value_at: Some(at) };
    let count = Call { name: "count".to_owned(), args: vec![id], nocase: false };
    let count = Part { at, is: Kind::Call(count) };
    let outcome = vec![line(at, compared(variable("n", at), Sign::Eq, count, at))];
    let three = Part { at, is: Kind::Int(3) };
    let more = compared(variable("n", at), Sign::Gt, three, at);
    let all = vec![variable("e1", at), variable("e2", at), more];
    let condition = vec![line(at, Part { at, is: Kind::And(all) })];
    let r = Query {
        at,
        events,
        matched,
        outcome,
        condition,
        options: Vec::new(),
        export: Vec::new(),
        dedup: Vec::new(),
        order: Vec::new(),
        limit: Vec::new(),
        limit_unsaid: false,
        select: Vec::new(),
        unselect: Vec::new(),
        setup: Vec::new(),
    };
    proof {
        reveal_strlit("e1");
        reveal_strlit("e2");
        assert("e1"@[1] != "e2"@[1]);
        reveal_strlit("n");
        reveal_strlit("ip");
        assert(a.of@ != b.of@);
        assert("ip"@[0] != "e1"@[0] && "ip"@[0] != "e2"@[0]);
        assert("n"@.len() == 1 && "ip"@.len() == 2);
        assert(names_told(a, b, "ip"@));
        assert(is_rule_of_two(r, a, b, login, of, "ip"@));
    }
    r
}

/// Whether however the code joined the events, the world gives the joins their rows.
spec fn is_fed_so<'a, 's, 'p>(
    of: Whole<'a, 's>,
    made: Made<'a, 's>,
    ctx: Pages,
    asked: Window,
    w: World,
    at: Scope,
) -> bool {
    forall|
        steps: Steps<'a, 's>,
        parts: Seq<Part>,
        lines: Lines<'a, 's, 'p>,
        join: Joining<'a, 's, 'p>,
    | #[trigger]
        are_tied(of, made, ctx.query, steps, parts, lines, join) ==> exists|f: Given, g: Grouped|
         #[trigger]
            is_grouped(g, f, ctx, w, at, of, made, steps, lines, join) && is_fed(
                f,
                ctx,
                w,
                asked,
                made.window->0,
                lines,
                join,
            ) && within(at, f.s)
}

/// What [`is_asked`] still asks of the rule where the code has lowered it: of the lowering what is
/// no theorem yet, and of the world all.
spec fn is_left_asked<'a, 's, 'p>(
    of: Whole<'a, 's>,
    made: Made<'a, 's>,
    ctx: Pages,
    asked: Window,
    w: World,
    at: Scope,
    a: Path,
    b: Path,
    ip: Text,
) -> bool {
    &&& window_of(ctx.query) == Some(
        asked,
    )
    // The lowering: `Lowering::scan` finds the two events alone, no one of them may be absent, each
    // has a time, and no test asks for a value.
    &&& input_of(made.first, a.of@) matches Some(n) && 0 <= n <= usize::MAX
    &&& input_of(made.first, b.of@) matches Some(n) && 0 <= n <= usize::MAX
    &&& input_of(made.first, ip) is None
    &&& !made.first.outcomes.has(ip)
    &&& has_function(made.first, "count"@)
    &&& all_there(made.last)
    &&& btree_set_inv(&made.first.optional)
    &&& timed_unsplit(made.first)
    &&& !says_values(
        of.l,
        ctx.query,
    )
    // The world: the letter case, no event twice, and the events and what the joins are given.
    &&& keeps_case(ctx)
    &&& !second(ctx.base.env, "yaral:same_event"@)
    &&& forall|v: Text| #[trigger]
        variables(ctx.query).contains(v) ==> !(source_of(ctx, v) is Graph)
    &&& spans_of(ctx, asked).len() > 0
    &&& w.env == ctx.base.env
    &&& is_fed_so(of, made, ctx, asked, w, at)
}

/// What is asked of the query is so of the rule.
#[verifier::spinoff_prover]
proof fn lemma_lines_asked(
    l: Lowering,
    query: Query,
    a: Path,
    b: Path,
    login: Path,
    id: Path,
    ip: Text,
)
    requires
        is_rule_of_two(query, a, b, login, id, ip),
        names_told(a, b, ip),
        input_of(l, a.of@) matches Some(n) && 0 <= n <= usize::MAX,
        input_of(l, b.of@) matches Some(n) && 0 <= n <= usize::MAX,
        input_of(l, ip) is None,
        !l.outcomes.has(ip),
        has_function(l, "count"@),
    ensures
        may_lack(query) == Set::<Text>::empty(),
        groups_read(query).len() == 0,
        plain_lines(query),
        ordinary_lines(query),
        starts_plainly(query),
        joins_two(query),
        names_plain(query),
        match_by(query).len() > 0,
        match_by(query)[0].is is Variable,
        are_lines(l, query.outcome@, true),
        lines_covered(query.condition@),
        denies_none(query),
        aggregates_alone(query),
        window_of(query) matches Some(w) && w.kind is Hop && w.seconds == Some(300i64),
{
    hide(input_of);
    hide(has_function);
    hide(names_told);
    hide(is_rule_of_two);
    hide(may_lack);
    hide(groups_read);
    hide(plain_lines);
    hide(ordinary_lines);
    hide(starts_plainly);
    hide(joins_two);
    hide(names_plain);
    hide(match_by);
    hide(window_of);
    hide(are_lines);
    hide(lines_covered);
    hide(denies_none);
    hide(aggregates_alone);
    hide(super::ordinary::finds_inputs);
    hide(super::stood::one_each);
    hide(super::plans::ends_there);
    hide(super::group_row::in_turn);
    assert(window_of(query) matches Some(w) && w.kind is Hop && w.seconds == Some(300i64)) by {
        reveal(is_rule_of_two);
    }
    lemma_rule_asked(l, query, a, b, login, id, ip);
}

/// The rule meets what `ruled::lemma_rule_gives` asks of it but for what is left.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
proof fn lemma_mostly_asked<'a, 's, 'p>(
    before: Lowering<'a, 's>,
    of: Whole<'a, 's>,
    made: Made<'a, 's>,
    j: formal::Json,
    ctx: Pages,
    read: Read<'p>,
    asked: Window,
    w: World,
    at: Scope,
    a: Path,
    b: Path,
    login: Path,
    id: Path,
    ip: Text,
)
    requires
        is_rule_of_two(ctx.query, a, b, login, id, ip),
        names_told(a, b, ip),
        is_new(before),
        is_plan_of(of, made, j, ctx.query),
        has_joins(before, of, made, ctx.query, read),
        is_left_asked(of, made, ctx, asked, w, at, a, b, ip),
    ensures
        is_asked(before, of, made, j, ctx, read, asked, w, at),
        aggregates_alone(ctx.query),
{
    hide(is_plan_of);
    hide(has_joins);
    hide(is_rule_of_two);
    hide(names_told);
    hide(is_new);
    hide(all_there);
    hide(timed_unsplit);
    hide(says_values);
    hide(spans_of);
    hide(are_tied);
    hide(is_grouped);
    hide(is_fed);
    hide(starts_plainly);
    hide(joins_two);
    hide(names_plain);
    hide(are_lines);
    hide(lines_covered);
    hide(denies_none);
    hide(aggregates_alone);
    hide(ordinary_lines);
    hide(plain_lines);
    hide(may_lack);
    hide(groups_read);
    hide(variables);
    hide(source_of);
    hide(keeps_case);
    hide(input_of);
    hide(has_function);
    hide(match_by);
    hide(window_of);
    hide(is_fed_so);
    hide(btree_set_inv);
    hide(within);
    lemma_lines_asked(made.first, ctx.query, a, b, login, id, ip);
    assert(forall|
        steps: Steps<'a, 's>,
        parts: Seq<Part>,
        lines: Lines<'a, 's, 'p>,
        join: Joining<'a, 's, 'p>,
    | #[trigger]
        are_tied(of, made, ctx.query, steps, parts, lines, join) ==> exists|f: Given, g: Grouped|
         #[trigger]
            is_grouped(g, f, ctx, w, at, of, made, steps, lines, join) && is_fed(
                f,
                ctx,
                w,
                asked,
                made.window->0,
                lines,
                join,
            ) && within(at, f.s)) by {
        reveal(is_fed_so);
    }
}

} // verus!
