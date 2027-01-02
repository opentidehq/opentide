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
use super::depths::shallow;
use super::exists::denies_none;
use super::fits::input_of;
use super::headed::{is_own_name, names_stand_apart};
use super::lines::{are_lines, is_bare};
use super::lone_example::{lemma_leaf_off, lemma_off};
use super::meaning::asked::Root;
use super::meaning::stages::conditions::may_lack;
use super::meaning::stages::copies::groups_read;
use super::meaning::stages::events::{Ctx as Pages, source_of};
use super::meaning::stages::groups::{spans_of, window_of};
use super::meaning::stages::outcomes::argument;
use super::meaning::stages::reads::{crossed, is_table, match_by, reads_root, variables};
use super::ordinary::ordinary_lines;
use super::parts::{children, values_of};
use super::query::{Read, Root0, has_joins};
use super::read_vars::{all_plain, lemma_crossed, lemma_uses_wanted, lists_plain};
use super::rule_asked::{is_rule_of_two, lemma_rule_asked, names_told, said};
use super::ruled::{is_asked, is_fed_so};
use super::shown::{name_in, part_in};
use super::sourced::{
    Want, lemma_none_wanted, lemma_root_read, named_root, query_wanted, reads_wanted, sources_plain,
};
use super::started::said_by;
use super::started::{
    asks_each, is_new, joins_two, may_name, names_apart, names_plain, starts_plainly,
};
use super::stood::{keeps_case, line_at, plain_lines};
use super::totalled::totals_alone;
use super::whole::{Made, Whole, is_plan_of, says_values};
use super::zeroed::{values_plain, values_typed, zeros_plain, zeros_typed};
use crate::told::second;
use opentide_semantics::env::Scope;
use opentide_semantics::json as formal;
use opentide_semantics::meaning::World;
use opentide_semantics::value::Text;

verus! {

/// Whether a part is a field of a variable.
pub(super) open spec fn is_read(part: Part, var: &str) -> bool {
    part.is matches Kind::Field(path) && path.known && path.of@ == var@
}

pub(super) fn field(var: &str, a: &str, b: &str, at: ByteSpan) -> (r: Part)
    ensures
        is_read(r, var),
        r.at == at,
        r.is matches Kind::Field(path) && path.known && path.of@ == var@ && path.steps@.len() == 2
            && (path.steps@[0] matches Step::Name(x) && x@ == a@) && (
        path.steps@[1] matches Step::Name(y) && y@ == b@),
{
    let steps = vec![Step::Name(a.to_owned()), Step::Name(b.to_owned())];
    Part { at, is: Kind::Field(Path { of: var.to_owned(), steps, known: true }) }
}

pub(super) fn variable(name: &str, at: ByteSpan) -> (r: Part)
    ensures
        r.at == at,
        r.is matches Kind::Variable(x) && x@ == name@,
{
    Part { at, is: Kind::Variable(name.to_owned()) }
}

pub(super) fn compared(left: Part, sign: Sign, right: Part, at: ByteSpan) -> (r: Part)
    ensures
        r.at == at,
        r.is matches Kind::Compare(a, by, b, nocase) && *a == left && by == sign && *b == right
            && !nocase,
{
    Part { at, is: Kind::Compare(Box::new(left), sign, Box::new(right), false) }
}

pub(super) fn line(at: ByteSpan, part: Part) -> (r: Line)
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

/// The rule of two events that share `$ip`, with the count at a place of its own.
fn example(at: ByteSpan, count_at: ByteSpan) -> (r: Query)
    requires
        at != count_at,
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
    let count = Part { at: count_at, is: Kind::Call(count) };
    let outcome = vec![line(at, compared(variable("n", at), Sign::Eq, count, at))];
    let three = Part { at, is: Kind::Int(3) };
    let n = variable("n", at);
    let ghost (left, right) = (n, three);
    let more = compared(n, Sign::Gt, three, at);
    let (one, two) = (variable("e1", at), variable("e2", at));
    let ghost (x, y, z) = (one, two, more);
    let both = Part { at, is: Kind::And(vec![one, two, more]) };
    let ghost whole = both;
    proof {
        lemma_leaf_off(left, count_at);
        lemma_leaf_off(right, count_at);
        assert(children(z) =~= seq![left, right]);
        lemma_off(z, count_at);
        lemma_leaf_off(x, count_at);
        lemma_leaf_off(y, count_at);
        assert(children(whole) =~= seq![x, y, z]);
        lemma_off(whole, count_at);
    }
    let condition = vec![line(at, both)];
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

/// The names of the rule stand apart, and its one aggregate stands alone.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_rule_named(query: Query, a: Path, b: Path, login: Path, id: Path, ip: Text)
    requires
        is_rule_of_two(query, a, b, login, id, ip),
        names_told(a, b, ip),
        is_own_name(ip),
    ensures
        names_stand_apart(query),
        totals_alone(query),
{
    let line = query.outcome@[0];
    reveal_strlit("n");
    reveal_strlit("window_start");
    reveal_strlit("window_end");
    assert("n"@.len() == 1 && "n"@[0] == 'n');
    assert(said(line).is matches Kind::Compare(..));
    assert(name_in(line) == "n"@);
    assert(is_own_name("n"@));
    assert forall|c: int, v: Text|
        0 <= c < match_by(query).len() && #[trigger] may_name(match_by(query)[c], v) implies v
        == ip by {
        assert(c == 0);
    }
    let of = part_in(line);
    if let Kind::Call(call) = of.is {
        let arg = call.args@[0].value->0;
        assert(argument(call, 0) == Some(arg));
        assert(children(arg).len() == 0);
        assert(shallow(arg, 1));
    }
    assert(is_bare(of));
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
    // The lowering: `Lowering::scan` finds the two events alone, each
    // has a time, no test asks for a value, and no thing of `match` is an entity's type or the like.
    &&& input_of(made.first, a.of@) matches Some(n) && 0 <= n <= usize::MAX
    &&& input_of(made.first, b.of@) matches Some(n) && 0 <= n <= usize::MAX
    &&& input_of(made.first, ip) is None
    &&& !made.first.outcomes.has(ip)
    &&& has_function(made.first, "count"@)
    &&& timed_unsplit(made.first)
    &&& !says_values(of.l, ctx.query)
    &&& of.counted.len()
        == 0
    // The name of the placeholder is no bound's and has no dot.
    &&& is_own_name(ip)
    // No stage is before it.
    &&& ctx.data.stages.dom() == Set::<
        Text,
    >::empty()
    // What is asked of the filters of the zero values of `match`, of the query and of the events.
    &&& zeros_plain(ctx)
    &&& values_plain(ctx)
    &&& values_typed(ctx)
    &&& zeros_typed(
        ctx,
    )
    // The world: the letter case, no event twice, and the events and what the joins are given.
    &&& keeps_case(ctx)
    &&& !ctx.base.search
    &&& !second(ctx.base.env, "yaral:same_event"@)
    &&& forall|v: Text| #[trigger]
        variables(ctx.query).contains(v) ==> !(source_of(ctx, v) is Graph)
    &&& spans_of(ctx, asked).len() > 0
    &&& w.env == ctx.base.env
    // The lowering that is left.
    &&& of.then.session.large().len() == 0
    &&& is_fed_so(of, made, ctx, asked, w, at)
}

/// A comparison of two such parts has no `in` with a list that reads something.
proof fn lemma_sides_plain(part: Part)
    requires
        part.is matches Kind::Compare(a, _, b, _) && all_plain(*a) && all_plain(*b),
    ensures
        all_plain(part),
{
    if let Kind::Compare(a, _, b, _) = part.is {
        assert(children(part) =~= seq![*a, *b]);
    }
}

/// The rule has no list to look in and no `left join`.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_rule_lists(query: Query, a: Path, b: Path, login: Path, id: Path, ip: Text)
    requires
        is_rule_of_two(query, a, b, login, id, ip),
    ensures
        lists_plain(query),
{
    assert forall|i: int| 0 <= i < 3 implies all_plain(#[trigger] line_at(query, i)) by {
        let part = line_at(query, i);
        assert(i == 0 || i == 1 || i == 2);
        if let Kind::Compare(l, _, r, _) = part.is {
            assert(children(*l).len() == 0 && children(*r).len() == 0);
            lemma_sides_plain(part);
        }
    }
    assert forall|k: int| 0 <= k < 3 implies (#[trigger] query.events@[k]).says == Says::Part(
        line_at(query, k),
    ) by {}
    let line = said(query.outcome@[0]);
    if let Kind::Compare(l, _, r, _) = line.is {
        assert(children(*l).len() == 0);
        assert(all_plain(*l));
        assert(r.is is Call);
        if let Kind::Call(call) = r.is {
            let args = call.args@;
            let arg = args[0].value->Some_0;
            assert(args.last() == args[0] && args.drop_last().len() == 0);
            assert(children(*r) =~= seq![arg]) by {
                reveal_with_fuel(values_of, 2);
            }
            assert(children(arg).len() == 0);
            assert(all_plain(arg));
            assert(all_plain(*r));
        }
        lemma_sides_plain(line);
    }
    let all = said(query.condition@[0]);
    if let Kind::And(of) = all.is {
        if let Kind::Compare(l, _, r, _) = of@[2].is {
            assert(children(*l).len() == 0 && children(*r).len() == 0);
        }
        lemma_sides_plain(of@[2]);
        assert(children(of@[0]).len() == 0 && children(of@[1]).len() == 0);
        assert forall|i: int| 0 <= i < children(all).len() implies all_plain(
            #[trigger] children(all)[i],
        ) by {
            assert(i == 0 || i == 1 || i == 2);
        }
    }
}

/// Whether a path is of an event's own fields: its variable is no table's, and its first name is
/// none that says another source.
pub(super) open spec fn of_events(path: Path) -> bool {
    !is_table(path.of@) && named_root(path) is None
}

/// A field of an event, or a part that is no field and has nothing under it, reads no other source.
proof fn lemma_leaf_plain(part: Part, w: Want)
    requires
        !(w is Of) && !(w is Read),
        children(part).len() == 0,
        match part.is {
            Kind::Field(path) => of_events(path),
            Kind::Column(..) => false,
            _ => true,
        },
    ensures
        !reads_wanted(part, w),
{
    lemma_none_wanted(part, w);
}

/// So does a comparison of two such parts.
proof fn lemma_compare_plain(part: Part, w: Want)
    requires
        part.is matches Kind::Compare(a, _, b, _) && !reads_wanted(*a, w) && !reads_wanted(*b, w),
    ensures
        !reads_wanted(part, w),
{
    if let Kind::Compare(a, _, b, _) = part.is {
        assert(children(part) =~= seq![*a, *b]);
        lemma_none_wanted(part, w);
    }
}

/// The rule reads events alone.
#[verifier::spinoff_prover]
proof fn lemma_rule_read(query: Query, a: Path, b: Path, login: Path, id: Path, ip: Text, w: Want)
    requires
        is_rule_of_two(query, a, b, login, id, ip),
        of_events(a) && of_events(b) && of_events(login) && of_events(id),
        !(w is Of) && !(w is Read),
    ensures
        !query_wanted(query, w),
{
    hide(reads_wanted);
    assert forall|i: int| 0 <= i < 3 implies !reads_wanted(#[trigger] line_at(query, i), w) by {
        let part = line_at(query, i);
        assert(i == 0 || i == 1 || i == 2);
        if let Kind::Compare(l, _, r, _) = part.is {
            lemma_leaf_plain(*l, w);
            lemma_leaf_plain(*r, w);
            lemma_compare_plain(part, w);
        }
    }
    assert forall|k: int| 0 <= k < 3 implies (said_by(#[trigger] query.events@[k]) matches Some(
        part,
    ) ==> part == line_at(query, k)) by {}
    let line = said(query.outcome@[0]);
    if let Kind::Compare(l, _, r, _) = line.is {
        lemma_leaf_plain(*l, w);
        if let Kind::Call(call) = r.is {
            let args = call.args@;
            let arg = args[0].value->Some_0;
            assert(args.last() == args[0] && args.drop_last().len() == 0);
            assert(children(*r) =~= seq![arg]) by {
                reveal_with_fuel(values_of, 2);
            }
            lemma_leaf_plain(arg, w);
            lemma_none_wanted(*r, w);
        }
        lemma_compare_plain(line, w);
    }
    let all = said(query.condition@[0]);
    if let Kind::And(of) = all.is {
        if let Kind::Compare(l, _, r, _) = of@[2].is {
            lemma_leaf_plain(*l, w);
            lemma_leaf_plain(*r, w);
        }
        lemma_compare_plain(of@[2], w);
        lemma_leaf_plain(of@[0], w);
        lemma_leaf_plain(of@[1], w);
        assert forall|i: int| 0 <= i < children(all).len() implies !reads_wanted(
            #[trigger] children(all)[i],
            w,
        ) by {
            assert(i == 0 || i == 1 || i == 2);
        }
        lemma_none_wanted(all, w);
    }
    lemma_leaf_plain(match_by(query)[0], w);
    assert(query.matched@[0].by@ =~= match_by(query));
}

/// So its reads say their sources plainly.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_rule_sources(query: Query, a: Path, b: Path, login: Path, id: Path, ip: Text)
    requires
        is_rule_of_two(query, a, b, login, id, ip),
        lists_plain(query),
        of_events(a) && of_events(b) && of_events(login) && of_events(id),
    ensures
        sources_plain(query),
{
    lemma_rule_read(query, a, b, login, id, ip, Want::Misshapen);
    lemma_uses_wanted(query, Want::Misshapen);
    assert forall|v: Text|
        !(#[trigger] reads_root(query, v, Root::Graph) && reads_root(
            query,
            v,
            Root::Detection,
        )) by {
        lemma_rule_read(query, a, b, login, id, ip, Want::From(v, Root0::Graph));
        lemma_root_read(query, v);
    }
    assert forall|v: Text| #[trigger] crossed(query.events@).contains(v) implies !is_table(v) by {
        lemma_crossed(query.events@, v);
        assert forall|k: int| 0 <= k < 3 implies (#[trigger] query.events@[k]).says is Part by {}
    }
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
        asks_each(query),
        names_plain(query),
        lists_plain(query),
        names_apart(query),
        match_by(query).len() > 0,
        match_by(query)[0].is is Variable,
        are_lines(l, query.outcome@, true),
        lines_covered(query.condition@),
        denies_none(query),
        aggregates_alone(query),
        window_of(query) matches Some(w) && w.kind is Hop && w.seconds == Some(300i64),
{
    assert(window_of(query) matches Some(w) && w.kind is Hop && w.seconds == Some(300i64));
    lemma_rule_asked(l, query, a, b, login, id, ip);
    lemma_rule_lists(query, a, b, login, id, ip);
}

/// The rule meets what `ruled::lemma_rule_gives` asks of it but for what is left.
#[verifier::spinoff_prover]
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
        of_events(a) && of_events(b) && of_events(login) && of_events(id),
    ensures
        is_asked(before, of, made, j, ctx, read, asked, w, at),
        aggregates_alone(ctx.query),
{
    lemma_rule_named(ctx.query, a, b, login, id, ip);
    lemma_lines_asked(made.first, ctx.query, a, b, login, id, ip);
    lemma_rule_sources(ctx.query, a, b, login, id, ip);
}

} // verus!
