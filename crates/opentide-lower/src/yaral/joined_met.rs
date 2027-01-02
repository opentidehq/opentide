//! The events of a run give the rule of two joined events all that `returned::source_feeds` asks.
//!
//! `yaral::lone_met` says it of a counting rule of one event. Here the rule is that of
//! `yaral::rule_asked` ([`is_joined_rule`]), and what its run gives ([`joined_gives`]) is asked of each
//! event alone: what the lines about its variable read of it is there, and the address is a text.
//! Which events stand in one row is not asked. What is proved ([`lemma_joined_met`]): whatever
//! `assemble` may say that the plan was made of, the events give the joins their rows and the `group`
//! what the pages read.
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::env::{Scope, Tuple};
use opentide_semantics::json as formal;
use opentide_semantics::meaning::World;
use opentide_semantics::value::{Record, Text, Value, one};
use opentide_yaral::reading::{Kind, Part, Path, Query, Says, Window as Matched};
use vstd::prelude::*;

use super::Lowering;
use super::aboved::lemma_row_picks;
use super::allowed::aggregates_alone;
use super::conditions::lines_covered;
use super::example::{lemma_rule_lists, lemma_rule_named, lemma_rule_sources, of_events};
use super::exists::denies_none;
use super::group_row::in_turn;
use super::handing::{lemma_given_own, lemma_seen_own};
use super::headed::{is_own_name, names_stand_apart};
use super::joined_fed::{joined_asked, lemma_joined_fed, lemma_joined_members};
use super::joined_grouped::{lemma_joined_grouped, member_told};
use super::laid_fits::is_single;
use super::left_so::{counts_nothing, line_uncounted, part_uncounted};
use super::lines::{Steps, are_lines};
use super::lone_fed::{events_read, reads_text, rule_of_events, run_read, starts_fit};
use super::lone_rule::{
    all_of, lemma_all_of, lemma_count_lists, lemma_countable_has, lemma_said_all, says_all,
};
use super::meaning::asked::From;
use super::meaning::fields::{field_value, looked, own_column, record, seen, steps_of};
use super::meaning::stages::conditions::{countable, may_lack};
use super::meaning::stages::copies::groups_read;
use super::meaning::stages::data::Source;
use super::meaning::stages::events::{
    Bound, Ctx as Pages, Held, Member, Picks, asked_at, asked_of, assigned, bind_lines,
    bind_rounds, bind_ways, joined, ready, source_of,
};
use super::meaning::stages::groups::{Span, keeps, nanos, window_of};
use super::meaning::stages::reads::{is_table, match_by, sides, variables};
use super::meaning::{typing, value};
use super::members::{lemma_variables_once, member_of, options_of};
use super::ordinary::{
    Made as Lines, assigned_once, compared, is_choice, literal_compared, literal_lines,
    literal_tree, only, ordinary_lines,
};
use super::parts::{children, preorder, preorders, values_of};
use super::plans::ends_there;
use super::query::{Read, assembled_by};
use super::read_vars::{lemma_names_variables, lists_plain};
use super::relaid::{part_bare, part_plain, path_plain, reading, reads_plainly, said_parts};
use super::returned::{is_ordinary_rule, source_feeds};
use super::row_keys::is_of;
use super::rule_asked::{
    is_rule_of_two, lemma_rule_asks, lemma_rule_condition, lemma_rule_denies, lemma_rule_names,
    lemma_rule_requires, lemma_rule_starts, names_told, said,
};
use super::ruled::{Given, Grouped, ends_fit, is_fed, is_fed_so, is_grouped, own_of};
use super::sourced::{named_root, sources_plain};
use super::spans::{Lie, lies};
use super::started::{
    are_found, asks_each, has_var, is_new, joins_some, lemma_groups, names_apart, names_input,
    names_plain, starts_plainly,
};
use super::stood::{
    all_given, assigns, bare_ask, defined, defines, given_by, holds_of, is_test, keeps_case,
    lemma_aside, lemma_held_there, lemma_lines_hold, line_at, plain_lines, plain_query,
};
use super::tied::{are_named, are_tied};
use super::totalled::totals_alone;
use super::whole::{Joining, Made, Whole};
use super::windowed::any_row;
use super::zeroed::values_typed;
use crate::told::rows::within;

verus! {

/// Whether a path is a plain field of an event.
pub(super) open spec fn is_event_field(path: Path) -> bool {
    path_plain(path) && named_root(path) is None && !is_table(path.of@)
}

/// Whether a query is the rule of two events, of plain fields: `a` and `b` are the fields that are
/// `$ip`, `login` the one that is compared and `id` the one that is counted.
pub(super) open spec fn is_joined_rule(
    query: Query,
    a: Path,
    b: Path,
    login: Path,
    id: Path,
    ip: Text,
) -> bool {
    &&& is_rule_of_two(query, a, b, login, id, ip)
    &&& names_told(a, b, ip)
    &&& is_own_name(ip) && is_single(ip)
    &&& is_event_field(a) && is_event_field(b) && is_event_field(login) && is_event_field(id)
    &&& query.options@.len() == 0
}

/// Whether each event of a variable has a text in a field.
pub(super) open spec fn gives_text(ctx: Pages, path: Path) -> bool {
    forall|b: Bound| #[trigger]
        is_choice(ctx, only(path.of@, b)) ==> field_value(
            bare_ask(ctx, only(path.of@, b)),
            path,
        ) is Str
}

/// Whether each event of a variable has one value in a field.
pub(super) open spec fn gives_one(ctx: Pages, path: Path) -> bool {
    forall|b: Bound| #[trigger]
        is_choice(ctx, only(path.of@, b)) ==> {
            let q = bare_ask(ctx, only(path.of@, b));
            &&& !(field_value(q, path) is Missing)
            &&& one(field_value(q, path)) == field_value(q, path)
            &&& own_column(From::Events, steps_of(path)) matches Some(name) ==> !(looked(
                record(seen(q, path.of@)),
                name,
            ) is Missing)
        }
}

/// Whether a run gives such a rule what it asks: it is what the pages ask with, each of its events
/// is a plain row with what the lines read, an address and a value to count, and its windows are of
/// times that fit.
pub(super) open spec fn joined_gives(
    ctx: Pages,
    asked: Matched,
    w: World,
    lie: Lie,
    a: Path,
    b: Path,
    id: Path,
) -> bool {
    &&& run_read(ctx, w)
    &&& source_of(ctx, a.of@) is Events && source_of(ctx, b.of@) is Events
    &&& events_read(ctx, a.of@) && events_read(ctx, b.of@)
    &&& gives_text(ctx, a) && gives_text(ctx, b) && gives_one(ctx, id)
    &&& values_typed(ctx)
    &&& lies(ctx.base.env, asked, lie)
    &&& asked.seconds matches Some(n) && nanos(n as int) <= i64::MAX
    &&& starts_fit(ctx, lie)
    &&& ends_fit(ctx)
}

// ---- The query by itself
/// A comparison of two parts with nothing under them, and each in it, are so where all three are.
proof fn lemma_sides_all(part: Part, p: spec_fn(Part) -> bool)
    requires
        part.is matches Kind::Compare(a, _, b, _) && p(*a) && p(*b) && children(*a).len() == 0
            && children(*b).len() == 0,
        p(part),
    ensures
        all_of(part, p),
{
    if let Kind::Compare(a, _, b, _) = part.is {
        lemma_all_of(*a, p);
        lemma_all_of(*b, p);
        assert(children(part) =~= seq![*a, *b]);
        lemma_all_of(part, p);
    }
}

/// Its line of `outcome` and its line of `condition` are, all through, what holds of each kind of
/// part that they have.
#[verifier::spinoff_prover]
proof fn lemma_joined_said(
    query: Query,
    a: Path,
    b: Path,
    login: Path,
    id: Path,
    ip: Text,
    o: spec_fn(Part) -> bool,
    c: spec_fn(Part) -> bool,
)
    requires
        is_joined_rule(query, a, b, login, id, ip),
        forall|part: Part|
            part.is is Compare || (part.is matches Kind::Call(call) && call.name@ == "count"@) || (
            part.is matches Kind::Variable(x) && x@ == "n"@) || part.is == Kind::Field(id)
                ==> #[trigger] o(part),
        forall|part: Part|
            part.is is And || part.is is Compare || part.is is Int || (
            part.is matches Kind::Variable(x) && (x@ == a.of@ || x@ == b.of@ || x@ == "n"@))
                ==> #[trigger] c(part),
    ensures
        says_all(query.outcome@[0], o),
        says_all(query.condition@[0], c),
{
    let line = said(query.outcome@[0]);
    assert(says_all(query.outcome@[0], o)) by {
        if let Kind::Compare(named, _, of, _) = line.is {
            if let Kind::Call(call) = of.is {
                let arg = call.args@[0].value->0;
                assert(children(arg).len() == 0);
                lemma_all_of(arg, o);
                assert(children(*of) =~= seq![arg]) by {
                    reveal_with_fuel(values_of, 2);
                }
                lemma_all_of(*of, o);
                assert(children(*named).len() == 0);
                lemma_all_of(*named, o);
                assert(children(line) =~= seq![*named, *of]);
                lemma_all_of(line, o);
            }
        }
    }
    let all = said(query.condition@[0]);
    assert(says_all(query.condition@[0], c)) by {
        if let Kind::And(of) = all.is {
            assert(children(of@[0]).len() == 0 && children(of@[1]).len() == 0);
            lemma_all_of(of@[0], c);
            lemma_all_of(of@[1], c);
            if let Kind::Compare(left, _, right, _) = of@[2].is {
                assert(children(*left).len() == 0 && children(*right).len() == 0);
                lemma_sides_all(of@[2], c);
            }
            assert forall|i: int| 0 <= i < children(all).len() implies all_of(
                #[trigger] children(all)[i],
                c,
            ) by {
                assert(i == 0 || i == 1 || i == 2);
            }
            lemma_all_of(all, c);
        }
    }
}

/// No part of its `outcome` or its `condition` may be counted.
#[verifier::spinoff_prover]
proof fn lemma_joined_uncounted(query: Query, a: Path, b: Path, login: Path, id: Path, ip: Text)
    requires
        is_joined_rule(query, a, b, login, id, ip),
        forall|x: Text| #[trigger] assigns(query, x) ==> x == ip,
    ensures
        counts_nothing(query),
{
    let p = |part: Part| part_uncounted(query, part);
    assert(!assigns(query, a.of@) && !assigns(query, b.of@) && !assigns(query, "n"@));
    assert(id.of@ == a.of@);
    lemma_joined_said(query, a, b, login, id, ip, p, p);
    assert forall|k: int| 0 <= k < query.outcome@.len() implies line_uncounted(
        query,
        #[trigger] query.outcome@[k],
    ) by {
        assert(k == 0);
        assert forall|n: int|
            0 <= n < preorder(said(query.outcome@[0])).len() implies part_uncounted(
            query,
            #[trigger] preorder(said(query.outcome@[0]))[n],
        ) by {
            assert(p(preorder(said(query.outcome@[0]))[n]));
        }
    }
    assert forall|k: int| 0 <= k < query.condition@.len() implies line_uncounted(
        query,
        #[trigger] query.condition@[k],
    ) by {
        assert(k == 0);
        assert forall|n: int|
            0 <= n < preorder(said(query.condition@[0])).len() implies part_uncounted(
            query,
            #[trigger] preorder(said(query.condition@[0]))[n],
        ) by {
            assert(p(preorder(said(query.condition@[0]))[n]));
        }
    }
}

/// The rule reads plain fields alone, and none in its `condition`.
#[verifier::spinoff_prover]
proof fn lemma_joined_reads(query: Query, a: Path, b: Path, login: Path, id: Path, ip: Text)
    requires
        is_joined_rule(query, a, b, login, id, ip),
    ensures
        reads_plainly(query),
{
    let (p, q) = (|part: Part| part_plain(part), |part: Part| part_bare(part));
    lemma_count_lists();
    assert forall|i: int| 0 <= i < query.events@.len() implies says_all(
        #[trigger] query.events@[i],
        p,
    ) by {
        let part = line_at(query, i);
        assert(i == 0 || i == 1 || i == 2);
        if let Kind::Compare(left, _, right, _) = part.is {
            lemma_sides_all(part, p);
        }
    }
    lemma_said_all(query.events@, p);
    lemma_joined_said(query, a, b, login, id, ip, p, q);
    assert forall|i: int| 0 <= i < query.outcome@.len() implies says_all(
        #[trigger] query.outcome@[i],
        p,
    ) by {
        assert(i == 0);
    }
    lemma_said_all(query.outcome@, p);
    assert forall|i: int| 0 <= i < query.condition@.len() implies says_all(
        #[trigger] query.condition@[i],
        q,
    ) by {
        assert(i == 0);
    }
    lemma_said_all(query.condition@, q);
    let by = match_by(query);
    assert(children(by[0]).len() == 0);
    lemma_all_of(by[0], p);
    assert forall|k: int| 0 <= k < preorders(by).len() implies p(#[trigger] preorders(by)[k]) by {
        super::started::lemma_read_of(by, k);
        let (i, n) = choose|i: int, n: int|
            0 <= i < by.len() && 0 <= n < preorder(by[i]).len() && #[trigger] preorder(by[i])[n]
                == preorders(by)[k];
        assert(all_of(by[i], p));
    }
    let (one, two) = (said_parts(query.events@), preorders(by));
    assert forall|k: int| 0 <= k < reading(query).len() implies part_plain(
        #[trigger] reading(query)[k],
    ) by {
        if k < one.len() {
            assert(p(one[k]));
        } else if k < one.len() + two.len() {
            assert(p(two[k - one.len()]));
        } else {
            assert(p(said_parts(query.outcome@)[k - one.len() - two.len()]));
        }
    }
    assert forall|k: int| 0 <= k < said_parts(query.condition@).len() implies part_bare(
        #[trigger] said_parts(query.condition@)[k],
    ) by {
        assert(q(said_parts(query.condition@)[k]));
    }
}

/// Its lines of `events` are the two that assign the placeholder and one that compares a field.
#[verifier::spinoff_prover]
proof fn lemma_joined_lines(query: Query, a: Path, b: Path, login: Path, id: Path, ip: Text)
    requires
        is_joined_rule(query, a, b, login, id, ip),
    ensures
        plain_lines(query),
        assigns(query, ip),
        ordinary_lines(query),
        literal_lines(query),
        assigned_once(query),
        forall|i: int, x: Text| #[trigger]
            defines(query, i, x) ==> x == ip && (i == 0 && defined(line_at(query, i))->Some_0.1 == a
                || i == 1 && defined(line_at(query, i))->Some_0.1 == b),
        defines(query, 0, ip),
        defines(query, 1, ip),
{
    let test = line_at(query, 2);
    super::stood::lemma_two_plain(query, a, b, test, ip);
    assert(defined(test) is None);
    super::ordinary::lemma_literal_own(test, login);
    assert forall|i: int| #[trigger] is_test(query, i) implies compared(line_at(query, i)) is Some
        && literal_tree(line_at(query, i), 0) by {
        assert(i == 2);
        assert(literal_compared(test) == Some(login));
    }
}

/// The rule has what is asked of a query, whatever is lowered of it.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_joined_rule(
    query: Query,
    a: Path,
    b: Path,
    login: Path,
    id: Path,
    ip: Text,
)
    requires
        is_joined_rule(query, a, b, login, id, ip),
    ensures
        forall|v: Text| #[trigger] variables(query).contains(v) <==> v == a.of@ || v == b.of@,
        countable(query).contains(a.of@),
        countable(query).contains(b.of@),
        may_lack(query) == Set::<Text>::empty(),
        groups_read(query).len() == 0,
        plain_lines(query),
        ordinary_lines(query),
        rule_of_events(query),
        assigns(query, ip),
        forall|i: int, x: Text| #[trigger]
            defines(query, i, x) ==> x == ip && (i == 0 && defined(line_at(query, i))->Some_0.1 == a
                || i == 1 && defined(line_at(query, i))->Some_0.1 == b),
        starts_plainly(query),
        joins_some(query),
        asks_each(query),
        names_plain(query),
        lists_plain(query),
        sources_plain(query),
        names_apart(query),
        names_stand_apart(query),
        totals_alone(query),
        aggregates_alone(query),
        denies_none(query),
        counts_nothing(query),
        in_turn(query.outcome@, 1),
        lines_covered(query.condition@),
        ends_there(query),
        query.matched@.len() == 1,
        match_by(query).len() == 1,
        match_by(query)[0].is is Variable,
        window_of(query) matches Some(w) && w.kind is Hop && w.seconds == Some(300i64),
{
    let (x, y) = (a.of@, b.of@);
    lemma_joined_lines(query, a, b, login, id, ip);
    lemma_joined_reads(query, a, b, login, id, ip);
    assert forall|v: Text| #[trigger] assigns(query, v) implies v == ip by {
        let i = choose|i: int| #[trigger] defines(query, i, v);
        assert(defines(query, i, v));
    }
    lemma_joined_uncounted(query, a, b, login, id, ip);
    assert(window_of(query) matches Some(w) && w.kind is Hop && w.seconds == Some(300i64));
    lemma_rule_starts(query, a, b, login, id, ip);
    lemma_rule_names(query, a, b, login, id, ip);
    lemma_rule_requires(query, a, b, login, id, ip);
    lemma_rule_asks(query, a, b, login, id, ip);
    lemma_rule_denies(query, a, b, login, id, ip);
    lemma_rule_condition(query, a, b, login, id, ip);
    lemma_rule_lists(query, a, b, login, id, ip);
    assert(of_events(a) && of_events(b) && of_events(login) && of_events(id));
    lemma_rule_sources(query, a, b, login, id, ip);
    lemma_rule_named(query, a, b, login, id, ip);
    lemma_names_variables(query, x);
    lemma_names_variables(query, y);
    lemma_countable_has(query, x);
    lemma_countable_has(query, y);
    assert(names_input(query, x));
}

// ---- What the placeholders have a type of
/// One line more leaves no type without a value.
proof fn lemma_ways_valued(ctx: Pages, p: Picks, h: Held, n: int, ways: Seq<(Text, Part)>)
    requires
        forall|x: Text| #[trigger] h.typed.dom().contains(x) ==> h.values.dom().contains(x),
    ensures
        forall|x: Text| #[trigger]
            bind_ways(ctx, p, Map::empty(), h, n, ways).typed.dom().contains(x) ==> bind_ways(
                ctx,
                p,
                Map::empty(),
                h,
                n,
                ways,
            ).values.dom().contains(x),
    decreases ways.len(),
{
    if ways.len() > 0 {
        lemma_ways_valued(ctx, p, h, n, ways.skip(1));
        let (v, other) = ways[0];
        if !h.values.contains_key(v) && !h.by.contains(n) && ready(p, h, other) {
            let q = asked_at(ctx, p, Map::empty(), h);
            let then = assigned(h, v, value(q, other, 0), typing(q, other), n);
            assert(bind_ways(ctx, p, Map::empty(), h, n, ways) == then);
            assert(then.typed.dom() == h.typed.dom().insert(v));
            assert(then.values.dom() == h.values.dom().insert(v));
        } else {
            assert(bind_ways(ctx, p, Map::empty(), h, n, ways) == bind_ways(
                ctx,
                p,
                Map::empty(),
                h,
                n,
                ways.skip(1),
            ));
        }
    }
}

/// So do the lines.
proof fn lemma_lines_valued(ctx: Pages, p: Picks, h: Held, n: nat)
    requires
        forall|x: Text| #[trigger] h.typed.dom().contains(x) ==> h.values.dom().contains(x),
    ensures
        ({
            let then = bind_lines(ctx, p, Map::empty(), h, n);
            forall|x: Text| #[trigger]
                then.typed.dom().contains(x) ==> then.values.dom().contains(x)
        }),
    decreases n,
{
    if 0 < n <= ctx.query.events@.len() {
        lemma_lines_valued(ctx, p, h, (n - 1) as nat);
        let done = bind_lines(ctx, p, Map::empty(), h, (n - 1) as nat);
        if let Says::Part(part) = ctx.query.events@[n - 1].says {
            lemma_ways_valued(ctx, p, done, n - 1, sides(part));
        }
    }
}

/// A placeholder that has a type has a value.
proof fn lemma_typed_valued(ctx: Pages, p: Picks, rounds: nat)
    ensures
        ({
            let then = bind_rounds(ctx, p, Map::empty(), rounds);
            forall|x: Text| #[trigger]
                then.typed.dom().contains(x) ==> then.values.dom().contains(x)
        }),
    decreases rounds,
{
    if rounds > 0 {
        lemma_typed_valued(ctx, p, (rounds - 1) as nat);
        lemma_lines_valued(
            ctx,
            p,
            bind_rounds(ctx, p, Map::empty(), (rounds - 1) as nat),
            ctx.query.events@.len(),
        );
    }
}

// ---- The run
/// What the code made of `match` is what such a rule is asked with.
#[verifier::spinoff_prover]
proof fn lemma_asks_so<'a, 's, 'p>(
    before: Lowering<'a, 's>,
    end: Lowering<'a, 's>,
    of: Whole<'a, 's>,
    made: Made<'a, 's>,
    j: formal::Json,
    ctx: Pages,
    asked: Matched,
    read: Read<'p>,
    w: World,
    steps: Steps<'a, 's>,
    parts: Seq<Part>,
    lines: Lines<'a, 's, 'p>,
    join: Joining<'a, 's, 'p>,
    lie: Lie,
    a: Path,
    b: Path,
    login: Path,
    id: Path,
    ip: Text,
)
    requires
        assembled_by(before, end, of, made, j, ctx.query, read),
        are_tied(of, made, ctx.query, steps, parts, lines, join),
        is_ordinary_rule(ctx, asked),
        is_new(before),
        are_lines(before, ctx.query.outcome@, true),
        reads_text(end, ctx),
        is_joined_rule(ctx.query, a, b, login, id, ip),
        joined_gives(ctx, asked, w, lie, a, b, id),
    ensures
        made.window is Some,
        made.by && made.grouped,
        joined_asked(ctx, asked, w, lie, join.l, made.window->0),
{
    lemma_joined_rule(ctx.query, a, b, login, id, ip);
    super::returned::lemma_left(before, end, of, made, j, ctx, asked, read);
    lemma_groups(before, ctx.query, made.first, read);
    assert forall|v: Text| #[trigger] variables(ctx.query).contains(v) implies source_of(
        ctx,
        v,
    ) is Events && events_read(ctx, v) by {
        assert(v == a.of@ || v == b.of@);
    }
}

/// A joined row of the rule has one address that is a text and one value of the field that is
/// counted.
#[verifier::spinoff_prover]
proof fn lemma_row_told(ctx: Pages, p: Picks, a: Path, b: Path, login: Path, id: Path, ip: Text)
    requires
        is_joined_rule(ctx.query, a, b, login, id, ip),
        plain_lines(ctx.query),
        assigns(ctx.query, ip),
        forall|i: int, x: Text| #[trigger]
            defines(ctx.query, i, x) ==> x == ip && (i == 0 && defined(
                line_at(ctx.query, i),
            )->Some_0.1 == a || i == 1 && defined(line_at(ctx.query, i))->Some_0.1 == b),
        keeps_case(ctx),
        all_given(ctx, p),
        is_choice(ctx, p),
        p.contains_key(a.of@),
        p.contains_key(b.of@),
        gives_text(ctx, a),
        gives_text(ctx, b),
        gives_one(ctx, id),
        id.of@ == a.of@,
    ensures
        member_told(ctx, member_of(ctx, p), a, b, id, ip),
{
    let m = member_of(ctx, p);
    assert(m.picks == p);
    lemma_held_there(ctx, p, ip);
    lemma_lines_hold(ctx, p);
    let h = m.held;
    let c = choose|c: int| #[trigger] holds_of(ctx, p, h, ip, c);
    assert(defines(ctx.query, c, ip));
    let path = defined(line_at(ctx.query, c))->Some_0.1;
    assert(path == a || path == b);
    let v = path.of@;
    lemma_one_of(ctx, p, v);
    lemma_given_own(ctx, p, v, c);
    assert(given_by(ctx, only(v, p[v]), c) == field_value(bare_ask(ctx, only(v, p[v])), path));
    assert(h.values[ip] is Str);
    assert(!h.typed.dom().contains("n"@)) by {
        if h.typed.contains_key("n"@) {
            lemma_typed_valued(ctx, p, ctx.query.events@.len());
            assert(h.values.contains_key("n"@)) by {
                assert(h.typed.dom().contains("n"@));
            }
            let d = choose|d: int| #[trigger] holds_of(ctx, p, h, "n"@, d);
            assert(defines(ctx.query, d, "n"@));
        }
    }
    let x = a.of@;
    lemma_one_of(ctx, p, x);
    let one_a = only(x, p[x]);
    lemma_seen_own(ctx, variables(ctx.query), p, one_a, x);
    let (q, r) = (bare_ask(ctx, p), bare_ask(ctx, one_a));
    assert(seen(q, x) == seen(r, x));
    assert(field_value(q, id) == field_value(r, id));
    lemma_aside(ctx, p, h, id);
    assert(asked_of(ctx, m) == asked_at(ctx, p, Map::empty(), h));
    assert(seen(asked_of(ctx, m), x) == seen(q, x));
}

/// A variable that a choice has is chosen alone by what it has there.
proof fn lemma_one_of(ctx: Pages, p: Picks, v: Text)
    requires
        is_choice(ctx, p),
        p.contains_key(v),
    ensures
        is_choice(ctx, only(v, p[v])),
{
    assert forall|u: Text| #[trigger] only(v, p[v]).dom().contains(u) implies options_of(
        ctx,
        any_row(),
    )(u).contains(only(v, p[v])[u]) by {
        assert(u == v);
        assert(p.dom().contains(v));
    }
}

/// Such a rule has two inputs, so the code joins two.
#[verifier::spinoff_prover]
proof fn lemma_two_inputs<'a, 's, 'p>(
    of: Whole<'a, 's>,
    made: Made<'a, 's>,
    query: Query,
    steps: Steps<'a, 's>,
    parts: Seq<Part>,
    lines: Lines<'a, 's, 'p>,
    join: Joining<'a, 's, 'p>,
    a: Path,
    b: Path,
    login: Path,
    id: Path,
    ip: Text,
)
    requires
        is_joined_rule(query, a, b, login, id, ip),
        are_tied(of, made, query, steps, parts, lines, join),
    ensures
        1 < join.links.len(),
{
    let (x, y) = (a.of@, b.of@);
    lemma_joined_rule(query, a, b, login, id, ip);
    super::ruled::lemma_tied_joins(of, made, query, steps, parts, lines, join);
    assert(x != y);
    lemma_names_variables(query, x);
    lemma_names_variables(query, y);
    assert(variables(query).contains(x) && variables(query).contains(y));
    assert(are_found(lines.was.inputs@, query) && join.l.inputs@.len() == lines.was.inputs@.len())
        by {
        reveal(are_named);
    }
    assert(has_var(lines.was.inputs@, x) && has_var(lines.was.inputs@, y));
}

/// Each joined row of a window of such a rule has one address and one value of the field that is
/// counted.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_joined_told(
    ctx: Pages,
    span: Option<Span>,
    mem: Member,
    a: Path,
    b: Path,
    login: Path,
    id: Path,
    ip: Text,
)
    requires
        is_joined_rule(ctx.query, a, b, login, id, ip),
        plain_query(ctx),
        gives_text(ctx, a),
        gives_text(ctx, b),
        gives_one(ctx, id),
        all_given(ctx, mem.picks),
        joined(ctx, keeps(ctx, span)).contains(mem),
    ensures
        member_told(ctx, mem, a, b, id, ip),
{
    hide(plain_query);
    hide(gives_text);
    hide(gives_one);
    hide(member_told);
    let query = ctx.query;
    let (x, y) = (a.of@, b.of@);
    lemma_joined_rule(query, a, b, login, id, ip);
    lemma_variables_once(ctx);
    let vars = variables(query);
    assert(vars.contains(x) && vars.contains(y));
    lemma_row_picks(ctx, vars, span, mem);
    let m = choose|m: int| 0 <= m < vars.len() && vars[m] == x;
    let n = choose|n: int| 0 <= n < vars.len() && vars[n] == y;
    assert(mem.picks.contains_key(vars[m]) && mem.picks.contains_key(vars[n]));
    lemma_row_told(ctx, mem.picks, a, b, login, id, ip);
}

/// Each joined row that is given to the groups of such a rule has one address and one value of
/// the field that is counted.
#[verifier::spinoff_prover]
proof fn lemma_rows_told(
    ctx: Pages,
    own: spec_fn(Option<Span>) -> spec_fn(Tuple, Member) -> bool,
    a: Path,
    b: Path,
    login: Path,
    id: Path,
    ip: Text,
)
    requires
        is_joined_rule(ctx.query, a, b, login, id, ip),
        plain_query(ctx),
        gives_text(ctx, a),
        gives_text(ctx, b),
        gives_one(ctx, id),
        forall|row: Record, span: Option<Span>, mem: Member|
            #![trigger is_of(ctx, own, row, span, mem)]
            is_of(ctx, own, row, span, mem) ==> all_given(ctx, mem.picks),
    ensures
        forall|row: Record, span: Option<Span>, mem: Member|
            #![trigger is_of(ctx, own, row, span, mem)]
            is_of(ctx, own, row, span, mem) ==> member_told(ctx, mem, a, b, id, ip),
{
    hide(plain_query);
    hide(gives_text);
    hide(gives_one);
    hide(member_told);
    assert forall|row: Record, span: Option<Span>, mem: Member|
        #![trigger is_of(ctx, own, row, span, mem)]
        is_of(ctx, own, row, span, mem) implies member_told(ctx, mem, a, b, id, ip) by {
        lemma_joined_told(ctx, span, mem, a, b, login, id, ip);
    }
}

/// The events of such a run are given to the joins that the code made of such a rule, and its
/// groups can be asked what stands above them.
#[verifier::spinoff_prover]
proof fn lemma_given_so<'a, 's, 'p>(
    before: Lowering<'a, 's>,
    end: Lowering<'a, 's>,
    of: Whole<'a, 's>,
    made: Made<'a, 's>,
    j: formal::Json,
    ctx: Pages,
    asked: Matched,
    read: Read<'p>,
    w: World,
    at: Scope,
    steps: Steps<'a, 's>,
    parts: Seq<Part>,
    lines: Lines<'a, 's, 'p>,
    join: Joining<'a, 's, 'p>,
    lie: Lie,
    a: Path,
    b: Path,
    login: Path,
    id: Path,
    ip: Text,
) -> (f: Given)
    requires
        assembled_by(before, end, of, made, j, ctx.query, read),
        is_ordinary_rule(ctx, asked),
        is_new(before),
        are_lines(before, ctx.query.outcome@, true),
        reads_text(end, ctx),
        is_joined_rule(ctx.query, a, b, login, id, ip),
        joined_gives(ctx, asked, w, lie, a, b, id),
        are_tied(of, made, ctx.query, steps, parts, lines, join),
    ensures
        is_grouped(Grouped { m: 1 }, f, ctx, w, at, of, made, steps, lines, join),
        is_fed(f, ctx, w, asked, made.window->0, lines, join),
        f.s == at,
{
    let query = ctx.query;
    let (x, y) = (a.of@, b.of@);
    lemma_asks_so(
        before,
        end,
        of,
        made,
        j,
        ctx,
        asked,
        read,
        w,
        steps,
        parts,
        lines,
        join,
        lie,
        a,
        b,
        login,
        id,
        ip,
    );
    lemma_joined_rule(query, a, b, login, id, ip);
    super::ruled::lemma_tied_joins(of, made, query, steps, parts, lines, join);
    lemma_two_inputs(of, made, query, steps, parts, lines, join, a, b, login, id, ip);
    let f = lemma_joined_fed(of, made, steps, parts, lines, join, ctx, asked, w, at, lie);
    lemma_joined_members(f, of, made, steps, parts, lines, join, ctx, asked, w);
    lemma_rows_told(ctx, own_of(f, ctx, lines, join), a, b, login, id, ip);
    lemma_joined_grouped(
        f,
        of,
        made,
        steps,
        parts,
        lines,
        join,
        ctx,
        asked,
        w,
        at,
        a,
        b,
        login,
        id,
        ip,
    );
    f
}

/// Such a run gives such a rule its rows and its groups, whatever the plan was made of.
#[verifier::spinoff_prover]
proof fn lemma_fed_so<'a, 's, 'p>(
    before: Lowering<'a, 's>,
    end: Lowering<'a, 's>,
    of: Whole<'a, 's>,
    made: Made<'a, 's>,
    j: formal::Json,
    ctx: Pages,
    asked: Matched,
    read: Read<'p>,
    w: World,
    at: Scope,
    lie: Lie,
    a: Path,
    b: Path,
    login: Path,
    id: Path,
    ip: Text,
)
    requires
        assembled_by(before, end, of, made, j, ctx.query, read),
        is_ordinary_rule(ctx, asked),
        is_new(before),
        are_lines(before, ctx.query.outcome@, true),
        reads_text(end, ctx),
        is_joined_rule(ctx.query, a, b, login, id, ip),
        joined_gives(ctx, asked, w, lie, a, b, id),
    ensures
        is_fed_so(of, made, ctx, asked, w, at),
{
    hide(are_tied);
    hide(is_grouped);
    hide(is_fed);
    assert forall|
        steps: Steps<'a, 's>,
        parts: Seq<Part>,
        lines: Lines<'a, 's, 'p>,
        join: Joining<'a, 's, 'p>,
    | #[trigger]
        are_tied(of, made, ctx.query, steps, parts, lines, join) implies exists|
        f: Given,
        g: Grouped,
    | #[trigger]
        is_grouped(g, f, ctx, w, at, of, made, steps, lines, join) && is_fed(
            f,
            ctx,
            w,
            asked,
            made.window->0,
            lines,
            join,
        ) && within(at, f.s) by {
        let f = lemma_given_so(
            before,
            end,
            of,
            made,
            j,
            ctx,
            asked,
            read,
            w,
            at,
            steps,
            parts,
            lines,
            join,
            lie,
            a,
            b,
            login,
            id,
            ip,
        );
        assert(is_grouped(Grouped { m: 1 }, f, ctx, w, at, of, made, steps, lines, join));
    }
}

/// The premise of the source is met by each such rule and each such run.
pub(super) proof fn lemma_joined_met<'a, 's, 'p>(
    before: Lowering<'a, 's>,
    end: Lowering<'a, 's>,
    j: formal::Json,
    ctx: Pages,
    asked: Matched,
    w: World,
    at: Scope,
    lie: Lie,
    a: Path,
    b: Path,
    login: Path,
    id: Path,
    ip: Text,
)
    requires
        is_ordinary_rule(ctx, asked),
        is_new(before),
        are_lines(before, ctx.query.outcome@, true),
        reads_text(end, ctx),
        is_joined_rule(ctx.query, a, b, login, id, ip),
        joined_gives(ctx, asked, w, lie, a, b, id),
    ensures
        source_feeds(before, end, j, ctx, asked, w, at),
{
    hide(is_fed_so);
    assert forall|of: Whole<'a, 's>, made: Made<'a, 's>, read: Read<'p>| #[trigger]
        assembled_by(before, end, of, made, j, ctx.query, read) implies is_fed_so(
        of,
        made,
        ctx,
        asked,
        w,
        at,
    ) by {
        lemma_fed_so(before, end, of, made, j, ctx, asked, read, w, at, lie, a, b, login, id, ip);
    }
}

} // verus!
