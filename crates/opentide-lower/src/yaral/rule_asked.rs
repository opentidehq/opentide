//! That a rule of two events meets the premises of `yaral::entire` that are about the query.
//!
//! The rule is:
//!
//! ```text
//! events:    $e1.principal.ip = $ip
//!            $e2.principal.ip = $ip
//!            $e1.metadata.event_type = "USER_LOGIN"
//! match:     $ip over 5m
//! outcome:   $n = count($e1.metadata.id)
//! condition: $e1 and $e2 and $n > 3
//! ```
//!
//! What is proved ([`lemma_rule_asked`]): its events are required and its only ones, no call of
//! `group` is in it, its lines of `events` are ordinary, `match` lists one thing, and the lines of
//! `outcome` and `condition` are of the kinds that are proved, its one aggregate is the whole of a
//! line, and it asks for an event; so what `tied::lemma_query_made`
//! and `entire::lemma_query_windows` ask of a query holds of it. What they ask of the events, and
//! of the lowering where its code is not proved, is no part of it.
//!
//! Only ghost code: a normal build has none of it.
use opentide_yaral::reading::{Kind, Line, Part, Path, Query, Says, Sign};
use vstd::prelude::*;

use super::Lowering;
use super::aggs_read::has_function;
use super::allowed::aggregates_alone;
use super::conditions::lines_covered;
use super::exists::{asks_an_event, denies_none, is_an_event, is_outcome};
use super::expr::{covered, covered_truth, plain_literal};
use super::fits::input_of;
use super::group_row::in_turn;
use super::lines::{are_lines, assigned, is_bare};
use super::meaning::stages::conditions::{forces, may_lack, required};
use super::meaning::stages::copies::{group_calls, groups_read};
use super::meaning::stages::groups::window_of;
use super::meaning::stages::outcomes::{aggregates, calls_of};
use super::meaning::stages::reads::{
    Use, all_uses, crossed, match_by, once, parts_of, reading_parts, uses, uses_list, variables,
};
use super::ordinary::{compared, ordinary_lines};
use super::parts::children;
use super::plans::ends_there;
use super::rule_met::stands_off;
use super::shown::{is_variable, part_in};
use super::started::{
    asks_each, is_of, joins_two, lemma_read_under, lemma_side_read, line_asks, lines_assign,
    lines_name, match_names_one, names_input, names_plain, part_asks, reads_name, said_by,
    starts_plainly,
};
use super::stood::{assigns, defined, defines, is_test, line_at, of_event, one_each, plain_lines};
use opentide_semantics::value::Text;

verus! {

/// The expression of a line that is one.
pub(super) open spec fn said(line: Line) -> Part {
    match line.says {
        Says::Part(part) => part,
        _ => arbitrary(),
    }
}

/// Whether a query is the rule: `a` and `b` are the fields that are `$ip`, `login` the one that is
/// compared and `id` the one that is counted.
pub(super) open spec fn is_rule_of_two(
    query: Query,
    a: Path,
    b: Path,
    login: Path,
    id: Path,
    ip: Text,
) -> bool {
    let test = line_at(query, 2);
    &&& query.events@.len() == 3
    &&& forall|i: int| 0 <= i < 3 ==> (#[trigger] query.events@[i]).says is Part
    &&& defined(line_at(query, 0)) == Some((ip, a))
    &&& defined(line_at(query, 1)) == Some((ip, b))
    &&& test.is matches Kind::Compare(left, Sign::Eq, right, false) && left.is == Kind::Field(login)
        && plain_literal(*right) && right.is is Text
    &&& of_event(login) && login.of@ == a.of@ && a.of@ != b.of@
    &&& match_by(query).len() == 1 && is_variable(match_by(query)[0], ip)
    &&& window_of(query) matches Some(w) && w.kind is Hop && w.seconds == Some(300i64)
    &&& query.outcome@.len() == 1
    &&& assigned(query.outcome@[0]) is Some && query.outcome@[0].says is Part
    &&& said(query.outcome@[0]).is matches Kind::Compare(named, Sign::Eq, _, _) && is_variable(
        *named,
        "n"@,
    )
    &&& said(query.outcome@[0]).is matches Kind::Compare(_, _, counted, _) && *counted == part_in(
        query.outcome@[0],
    )
    &&& part_in(query.outcome@[0]).is matches Kind::Call(call) && call.name@ == "count"@
        && call.args@.len() == 1 && call.args@[0].name is None && (call.args@[0].value matches Some(
        arg,
    ) && arg.is == Kind::Field(id)) && id.of@ == a.of@
    &&& query.condition@.len() == 1
    &&& query.condition@[0].says matches Says::Part(all) && all.is matches Kind::And(of)
        && of@.len() == 3 && is_variable(of@[0], a.of@) && is_variable(of@[1], b.of@)
        && super::rule_met::is_over(
        of@[2],
        3,
    )
    // The count stands at a place of its own, as in every text that is read.
    &&& stands_off(said(query.condition@[0]), part_in(query.outcome@[0]).at)
    &&& ends_there(query)
    &&& query.setup@.len() == 0
    &&& query.matched@.len() == 1
}

/// Whether the names of the rule are as its writer gives them: no two are one, and no event
/// variable is empty, starts with a `$` or has a dot in it.
pub(super) open spec fn names_told(a: Path, b: Path, ip: Text) -> bool {
    &&& a.of@ != "n"@ && b.of@ != "n"@ && ip != "n"@
    &&& ip != a.of@ && ip != b.of@
    &&& is_plain_name(a.of@) && is_plain_name(b.of@)
}

pub(super) open spec fn is_plain_name(v: Text) -> bool {
    v.len() > 0 && v[0] != '$' && forall|k: int| 0 <= k < v.len() ==> #[trigger] v[k] != '.'
}

/// Whether a part reads no variable but two.
spec fn names_two(part: Part, x: Text, y: Text) -> bool {
    forall|v: Text| #[trigger] reads_name(part, v) ==> v == x || v == y
}

/// What the parts right under a part read it reads, and nothing else where it is no field.
proof fn lemma_names_two(part: Part, x: Text, y: Text)
    requires
        match part.is {
            Kind::Field(path) => path.of@ == x || path.of@ == y,
            Kind::Column(..) => false,
            _ => true,
        },
        forall|i: int|
            0 <= i < children(part).len() ==> names_two(#[trigger] children(part)[i], x, y),
    ensures
        names_two(part, x, y),
{
    assert forall|v: Text| #[trigger] reads_name(part, v) implies v == x || v == y by {
        lemma_read_under(part, v);
        if !is_of(part, v) {
            let i = choose|i: int|
                0 <= i < children(part).len() && reads_name(#[trigger] children(part)[i], v);
            assert(names_two(children(part)[i], x, y));
        }
    }
}

/// The same of a comparison of two parts with nothing under them.
proof fn lemma_sides_two(part: Part, x: Text, y: Text)
    requires
        part.is matches Kind::Compare(a, _, b, _) && names_two(*a, x, y) && names_two(*b, x, y),
    ensures
        names_two(part, x, y),
{
    if let Kind::Compare(a, _, b, _) = part.is {
        assert(children(part) =~= seq![*a, *b]);
        lemma_names_two(part, x, y);
    }
}

/// The lines of the rule read its two events and no other variable.
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
pub(super) proof fn lemma_rule_names(query: Query, a: Path, b: Path, login: Path, id: Path, ip: Text)
    requires
        is_rule_of_two(query, a, b, login, id, ip),
    ensures
        forall|v: Text| #[trigger] names_input(query, v) ==> v == a.of@ || v == b.of@,
        names_input(query, a.of@),
        names_input(query, b.of@),
{
    hide(names_two);
    let (x, y) = (a.of@, b.of@);
    assert forall|i: int| 0 <= i < 3 implies names_two(#[trigger] line_at(query, i), x, y) by {
        let part = line_at(query, i);
        assert(i == 0 || i == 1 || i == 2);
        if let Kind::Compare(l, _, r, _) = part.is {
            assert(children(*l).len() == 0 && children(*r).len() == 0);
            lemma_names_two(*l, x, y);
            lemma_names_two(*r, x, y);
            lemma_sides_two(part, x, y);
        }
    }
    let by = match_by(query)[0];
    lemma_names_two(by, x, y);
    let line = said(query.outcome@[0]);
    if let Kind::Compare(l, _, r, _) = line.is {
        lemma_names_two(*l, x, y);
        if let Kind::Call(call) = r.is {
            let arg = call.args@[0].value->Some_0;
            lemma_names_two(arg, x, y);
            assert(children(*r) =~= seq![arg]) by {
                reveal_with_fuel(super::parts::values_of, 2);
            }
            lemma_names_two(*r, x, y);
        }
        lemma_sides_two(line, x, y);
    }
    let all = said(query.condition@[0]);
    if let Kind::And(of) = all.is {
        lemma_names_two(of@[0], x, y);
        lemma_names_two(of@[1], x, y);
        if let Kind::Compare(l, _, r, _) = of@[2].is {
            lemma_names_two(*l, x, y);
            lemma_names_two(*r, x, y);
        }
        lemma_sides_two(of@[2], x, y);
        assert forall|i: int| 0 <= i < children(all).len() implies names_two(
            #[trigger] children(all)[i],
            x,
            y,
        ) by {
            assert(i == 0 || i == 1 || i == 2);
        }
        lemma_names_two(all, x, y);
    }
    assert forall|v: Text| #[trigger] names_input(query, v) implies v == x || v == y by {
        reveal(names_two);
        if lines_name(query.events@, 3, v) {
            let k = choose|k: int|
                0 <= k < 3 && (said_by(#[trigger] query.events@[k]) matches Some(part)
                    && reads_name(part, v));
            assert(names_two(line_at(query, k), x, y));
        } else if match_names_one(query, 1, v) {
            let parts = query.matched@[0].by@;
            let k = choose|k: int| 0 <= k < parts.len() && reads_name(#[trigger] parts[k], v);
            assert(parts[k] == by);
        }
    }
    lemma_side_read(line_at(query, 0), a);
    lemma_side_read(line_at(query, 1), b);
    assert(said_by(query.events@[0]) == Some(line_at(query, 0)));
    assert(said_by(query.events@[1]) == Some(line_at(query, 1)));
}

/// The rule meets what is asked of the names of a query and of its joins.
pub(super) proof fn lemma_rule_starts(query: Query, a: Path, b: Path, login: Path, id: Path, ip: Text)
    requires
        is_rule_of_two(query, a, b, login, id, ip),
        names_told(a, b, ip),
        plain_lines(query),
    ensures
        starts_plainly(query),
        joins_two(query),
        names_plain(query),
{
    lemma_rule_names(query, a, b, login, id, ip);
    assert(defines(query, 0, ip));
    assert(assigns(query, ip));
    assert forall|i: int, x: Text| #[trigger] defines(query, i, x) implies !names_input(query, x)
        && !lines_assign(query.outcome@, x) by {
        assert(i == 0 || i == 1 || i == 2);
        assert(defined(line_at(query, 2)) is None);
        assert(x == ip);
    }
    assert(names_input(query, a.of@) && names_input(query, b.of@) && a.of@ != b.of@);
}

/// Whether a part has no call of `group`, and reads no variable but two.
spec fn reads_two(x: Text, y: Text) -> spec_fn(Part) -> bool {
    |part: Part|
        group_calls(part).len() == 0 && forall|k: int|
            0 <= k < uses(part, false).len() ==> (#[trigger] uses(part, false)[k]).var == x || uses(
                part,
                false,
            )[k].var == y
}

/// What holds of each of some lists holds of them in one.
pub(super) proof fn lemma_flat<T>(of: Seq<Seq<T>>, p: spec_fn(T) -> bool)
    requires
        forall|i: int, k: int| 0 <= i < of.len() && 0 <= k < of[i].len() ==> p(#[trigger] of[i][k]),
    ensures
        forall|k: int| 0 <= k < of.flatten().len() ==> p(#[trigger] of.flatten()[k]),
    decreases of.len(),
{
    if of.len() > 0 {
        let rest = of.drop_first();
        assert forall|i: int, k: int| 0 <= i < rest.len() && 0 <= k < rest[i].len() implies p(
            #[trigger] rest[i][k],
        ) by {
            assert(rest[i] == of[i + 1]);
            assert(p(of[i + 1][k]));
        }
        lemma_flat(rest, p);
        assert(of.flatten() == of.first() + rest.flatten());
        assert forall|k: int| 0 <= k < of.flatten().len() implies p(#[trigger] of.flatten()[k]) by {
            if k < of[0].len() {
                assert(p(of[0][k]));
            } else {
                assert(of.flatten()[k] == rest.flatten()[k - of[0].len()]);
            }
        }
    }
}

/// Whether something holds of each of a list.
pub(super) open spec fn each_is<T>(of: Seq<T>, p: spec_fn(T) -> bool) -> bool {
    forall|k: int| 0 <= k < of.len() ==> p(#[trigger] of[k])
}

/// The same of all lists of which each holds it.
pub(super) proof fn lemma_flat_all<T>(p: spec_fn(T) -> bool)
    ensures
        forall|of: Seq<Seq<T>>|
            (forall|i: int, k: int|
                0 <= i < of.len() && 0 <= k < of[i].len() ==> p(#[trigger] of[i][k])) ==> each_is(
                #[trigger] of.flatten(),
                p,
            ),
{
    assert forall|of: Seq<Seq<T>>|
        (forall|i: int, k: int|
            0 <= i < of.len() && 0 <= k < of[i].len() ==> p(#[trigger] of[i][k])) implies each_is(
        #[trigger] of.flatten(),
        p,
    ) by {
        lemma_flat(of, p);
    }
}

/// What holds of each of some names holds of each once.
pub(super) proof fn lemma_once_all<T>(names: Seq<T>, p: spec_fn(T) -> bool)
    requires
        each_is(names, p),
    ensures
        each_is(once(names), p),
    decreases names.len(),
{
    if names.len() > 0 {
        let fewer = names.drop_last();
        assert(each_is(fewer, p)) by {
            assert forall|k: int| 0 <= k < fewer.len() implies p(#[trigger] fewer[k]) by {
                assert(p(names[k]));
            }
        }
        lemma_once_all(fewer, p);
        assert(p(names[names.len() - 1]));
        let before = once(fewer);
        assert forall|k: int| 0 <= k < once(names).len() implies p(#[trigger] once(names)[k]) by {
            if k < before.len() {
                assert(p(before[k]));
                assert(once(names)[k] == before[k]);
            }
        }
    }
}

/// Nothing is kept of a list where it is to be of none.
pub(super) proof fn lemma_kept_none<T>(of: Seq<T>, p: spec_fn(T) -> bool)
    requires
        forall|k: int| 0 <= k < of.len() ==> !p(#[trigger] of[k]),
    ensures
        of.filter(p).len() == 0,
    decreases of.len(),
{
    reveal(Seq::filter);
    if of.len() > 0 {
        let fewer = of.drop_last();
        assert forall|k: int| 0 <= k < fewer.len() implies !p(#[trigger] fewer[k]) by {
            assert(!p(of[k]));
        }
        lemma_kept_none(fewer, p);
        assert(!p(of[of.len() - 1]));
    }
}

/// What holds of the expression of each of some lines holds of their parts; and none is a
/// `cross join`.
pub(super) proof fn lemma_line_parts(lines: Seq<Line>, p: spec_fn(Part) -> bool)
    requires
        forall|i: int|
            0 <= i < lines.len() ==> (#[trigger] lines[i]).says is Part && p(said(lines[i])),
    ensures
        each_is(parts_of(lines), p),
        crossed(lines).len() == 0,
    decreases lines.len(),
{
    if lines.len() > 0 {
        let fewer = lines.drop_last();
        assert forall|i: int| 0 <= i < fewer.len() implies (#[trigger] fewer[i]).says is Part && p(
            said(fewer[i]),
        ) by {
            assert(fewer[i] == lines[i]);
        }
        lemma_line_parts(fewer, p);
        let last = lines[lines.len() - 1];
        assert(last.says is Part && p(said(last)));
        let before = parts_of(fewer);
        assert(parts_of(lines) == before.push(said(last)));
        assert forall|k: int| 0 <= k < parts_of(lines).len() implies p(
            #[trigger] parts_of(lines)[k],
        ) by {
            if k < before.len() {
                assert(p(before[k]));
            }
        }
    }
}

/// A variable alone, a field of one of the two events, a literal and a comparison of such.
proof fn lemma_small(part: Part, x: Text, y: Text)
    requires
        match part.is {
            Kind::Variable(_) | Kind::Text(_) | Kind::Int(_) => true,
            Kind::Field(path) => path.of@ == x || path.of@ == y,
            _ => false,
        },
    ensures
        reads_two(x, y)(part),
{
}

proof fn lemma_sides(part: Part, x: Text, y: Text)
    requires
        part.is matches Kind::Compare(a, _, b, _) && reads_two(x, y)(*a) && reads_two(x, y)(*b),
    ensures
        reads_two(x, y)(part),
{
    if let Kind::Compare(a, _, b, _) = part.is {
        let (l, r) = (uses(*a, false), uses(*b, false));
        assert(uses(part, false) == l + r);
        assert forall|k: int| 0 <= k < (l + r).len() implies (#[trigger] (l + r)[k]).var == x || (l
            + r)[k].var == y by {
            if k < l.len() {
                assert(l[k].var == x || l[k].var == y);
            } else {
                assert(r[k - l.len()].var == x || r[k - l.len()].var == y);
            }
        }
    }
}

/// A call of `count` of a field, and an `and` of such parts.
proof fn lemma_wholes(part: Part, x: Text, y: Text)
    requires
        match part.is {
            Kind::Call(call) => call.name@ == "count"@ && forall|i: int|
                0 <= i < call.args@.len() ==> ((#[trigger] call.args@[i]).value matches Some(of)
                    && of.is is Field && reads_two(x, y)(of)),
            Kind::And(of) => forall|i: int|
                0 <= i < of@.len() ==> reads_two(x, y)(#[trigger] of@[i]),
            _ => false,
        },
    ensures
        reads_two(x, y)(part),
{
    reveal_strlit("count");
    reveal_strlit("group");
    reveal_strlit("arrays.");
    assert("count"@[0] != "group"@[0]);
    assert("count"@[0] != "arrays."@[0]);
    let by = |u: Use| u.var == x || u.var == y;
    let none = |c: opentide_yaral::reading::Call| false;
    lemma_flat_all(by);
    lemma_flat_all(none);
    match part.is {
        Kind::Call(call) => {
            assert forall|i: int| 0 <= i < call.args@.len() implies {
                let of = (#[trigger] call.args@[i]).value->Some_0;
                group_calls(of).len() == 0 && uses(of, false).len() == 1 && by(uses(of, false)[0])
            } by {
                let of = call.args@[i].value->Some_0;
                assert(reads_two(x, y)(of));
                assert(uses(of, false)[0].var == x || uses(of, false)[0].var == y);
            }
            assert(each_is(group_calls(part), none));
            assert(each_is(uses(part, false), by));
        },
        Kind::And(of) => {
            assert forall|i: int| 0 <= i < of@.len() implies group_calls(#[trigger] of@[i]).len()
                == 0 && each_is(uses(of@[i], false), by) by {
                assert(reads_two(x, y)(of@[i]));
            }
            assert(each_is(group_calls(part), none));
            assert(uses(part, false) == uses_list(of@, false));
            assert(each_is(uses_list(of@, false), by));
        },
        _ => {},
    }
    if group_calls(part).len() > 0 {
        assert(none(group_calls(part)[0]));
    }
    assert forall|k: int| 0 <= k < uses(part, false).len() implies (#[trigger] uses(
        part,
        false,
    )[k]).var == x || uses(part, false)[k].var == y by {
        assert(by(uses(part, false)[k]));
    }
}

/// The parts of the rule have no call of `group` and read its two events.
#[verifier::rlimit(30)]
proof fn lemma_rule_reads(query: Query, a: Path, b: Path, login: Path, id: Path, ip: Text)
    requires
        is_rule_of_two(query, a, b, login, id, ip),
    ensures
        forall|k: int|
            0 <= k < reading_parts(query).len() ==> reads_two(a.of@, b.of@)(
                #[trigger] reading_parts(query)[k],
            ),
        forall|k: int|
            0 <= k < parts_of(query.condition@).len() ==> reads_two(a.of@, b.of@)(
                #[trigger] parts_of(query.condition@)[k],
            ),
        crossed(query.events@).len() == 0,
{
    hide(reads_two);
    let (x, y) = (a.of@, b.of@);
    let p = reads_two(x, y);
    assert forall|i: int| 0 <= i < 3 implies ((#[trigger] query.events@[i]).says matches Says::Part(
        part,
    ) && p(part)) by {
        let part = line_at(query, i);
        assert(i == 0 || i == 1 || i == 2);
        if let Kind::Compare(l, _, r, _) = part.is {
            lemma_small(*l, x, y);
            lemma_small(*r, x, y);
            lemma_sides(part, x, y);
        }
    }
    lemma_line_parts(query.events@, p);
    lemma_small(match_by(query)[0], x, y);
    let line = said(query.outcome@[0]);
    if let Kind::Compare(l, _, r, _) = line.is {
        lemma_small(*l, x, y);
        if let Kind::Call(call) = r.is {
            lemma_small(call.args@[0].value->Some_0, x, y);
        }
        lemma_wholes(*r, x, y);
        lemma_sides(line, x, y);
    }
    lemma_line_parts(query.outcome@, p);
    let all = said(query.condition@[0]);
    if let Kind::And(of) = all.is {
        lemma_small(of@[0], x, y);
        lemma_small(of@[1], x, y);
        if let Kind::Compare(l, _, r, _) = of@[2].is {
            lemma_small(*l, x, y);
            lemma_small(*r, x, y);
        }
        lemma_sides(of@[2], x, y);
        assert forall|i: int| 0 <= i < of@.len() implies p(#[trigger] of@[i]) by {
            assert(i == 0 || i == 1 || i == 2);
        }
    }
    lemma_wholes(all, x, y);
    lemma_line_parts(query.condition@, p);
}

/// Both events of the rule are there in each detection, and it reads no other.
#[verifier::rlimit(30)]
pub(super) proof fn lemma_rule_requires(query: Query, a: Path, b: Path, login: Path, id: Path, ip: Text)
    requires
        is_rule_of_two(query, a, b, login, id, ip),
    ensures
        forall|v: Text| #[trigger] variables(query).contains(v) ==> v == a.of@ || v == b.of@,
        may_lack(query) == Set::<Text>::empty(),
        groups_read(query).len() == 0,
{
    lemma_rule_reads(query, a, b, login, id, ip);
    let (x, y) = (a.of@, b.of@);
    let parts = reading_parts(query) + parts_of(query.condition@);
    let by = |u: Use| u.var == x || u.var == y;
    let read = parts.map_values(|p: Part| uses(p, false));
    assert forall|i: int, k: int| 0 <= i < read.len() && 0 <= k < read[i].len() implies by(
        #[trigger] read[i][k],
    ) by {
        assert(reads_two(x, y)(parts[i]));
    }
    lemma_flat(read, by);
    let names = all_uses(parts).map_values(|u: Use| u.var) + crossed(query.events@);
    let one = |v: Text| v == x || v == y;
    assert forall|k: int| 0 <= k < names.len() implies one(#[trigger] names[k]) by {
        assert(by(read.flatten()[k]));
    }
    lemma_once_all(names, one);
    let none = |c: opentide_yaral::reading::Call| false;
    let calls = reading_parts(query).map_values(|p: Part| group_calls(p));
    assert forall|i: int, k: int| 0 <= i < calls.len() && 0 <= k < calls[i].len() implies none(
        #[trigger] calls[i][k],
    ) by {
        assert(reads_two(x, y)(reading_parts(query)[i]));
    }
    lemma_flat(calls, none);
    if groups_read(query).len() > 0 {
        assert(none(calls.flatten()[0]));
    }
    assert forall|v: Text| #[trigger] variables(query).contains(v) implies one(v) by {
        let k = choose|k: int| 0 <= k < once(names).len() && once(names)[k] == v;
        assert(one(once(names)[k]));
    }
    let all = said(query.condition@[0]);
    assert(parts_of(query.condition@) =~= seq![all]) by {
        reveal_with_fuel(parts_of, 2);
    }
    assert forall|v: Text| one(v) implies #[trigger] required(query, v) by {
        if let Kind::And(of) = all.is {
            assert(forces(
                query,
                of@[if v == x {
                    0int
                } else {
                    1int
                }],
                v,
            ));
            assert(forces(query, all, v));
        }
        assert(forces(query, parts_of(query.condition@)[0], v));
    }
    let lacks = |v: Text| !required(query, v);
    assert forall|k: int| 0 <= k < variables(query).len() implies !lacks(
        #[trigger] variables(query)[k],
    ) by {
        assert(variables(query).contains(variables(query)[k]));
    }
    lemma_kept_none(variables(query), lacks);
    assert(variables(query).filter(lacks) =~= Seq::empty());
    assert(may_lack(query) =~= Set::<Text>::empty());
}

/// The `condition` is of the kinds that are proved.
#[verifier::rlimit(30)]
pub(super) proof fn lemma_rule_condition(
    query: Query,
    a: Path,
    b: Path,
    login: Path,
    id: Path,
    ip: Text,
)
    requires
        is_rule_of_two(query, a, b, login, id, ip),
    ensures
        lines_covered(query.condition@),
{
    let all = said(query.condition@[0]);
    if let Kind::And(of) = all.is {
        assert(children(all) == of@);
        assert(covered_truth(of@[0], 1));
        assert(covered_truth(of@[1], 1));
        if let Kind::Compare(left, _, right, _) = of@[2].is {
            assert(super::expr::covered_plain(*left, 2));
            assert(super::expr::covered_plain(*right, 2));
            assert(children(of@[2]) =~= seq![*left, *right]);
            assert(super::compare::of_values(of@[2], 1));
        }
        assert(super::compare::covered(of@[2], 1));
        assert(covered_truth(of@[2], 1)) by {
            reveal_with_fuel(covered_truth, 2);
        }
        assert forall|i: int|
            0 <= i < children(all).len() && is_smaller_than(
                children(all)[i],
                all,
            ) implies covered_truth(#[trigger] children(all)[i], 1) by {
            assert(i == 0 || i == 1 || i == 2);
        }
    }
    assert(covered_truth(all, 0));
}

/// The lines of `outcome` and `condition` are of the kinds that are proved.
pub(super) proof fn lemma_rule_covered(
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
        has_function(l, "count"@),
    ensures
        are_lines(l, query.outcome@, true),
        lines_covered(query.condition@),
{
    let counted = part_in(query.outcome@[0]);
    if let Kind::Call(call) = counted.is {
        let arg = call.args@[0].value->Some_0;
        assert(children(arg).len() == 0);
        assert(covered(arg, 1));
    }
    lemma_rule_condition(query, a, b, login, id, ip);
}

/// It holds of no window without events, and its one aggregate is the whole of a line.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_rule_denies(
    query: Query,
    a: Path,
    b: Path,
    login: Path,
    id: Path,
    ip: Text,
)
    requires
        is_rule_of_two(query, a, b, login, id, ip),
        // `$e1` is not the name of the line of `outcome`.
        a.of@ != "n"@,
    ensures
        denies_none(query),
        aggregates_alone(query),
        in_turn(query.outcome@, 1),
        part_in(query.outcome@[0]).is matches Kind::Call(call) && calls_of(query) == seq![
            (part_in(query.outcome@[0]).at, call),
        ],
{
    let all = said(query.condition@[0]);
    if let Kind::And(of) = all.is {
        assert(!is_outcome(query, a.of@));
        assert(is_an_event(query, of@[0]));
        assert(asks_an_event(query, query.condition@[0]));
    }
    let line = query.outcome@[0];
    let part = said(line);
    let count = part_in(line);
    if let (Kind::Compare(left, _, right, _), Kind::Call(call)) = (part.is, count.is) {
        assert(is_bare(count));
        assert(aggregates(*left) =~= Seq::empty());
        assert(aggregates(*right) == seq![(count.at, call)]);
        assert(aggregates(part) =~= seq![(count.at, call)]);
        let parts = parts_of(query.outcome@);
        assert(parts =~= seq![part]) by {
            reveal_with_fuel(parts_of, 2);
        }
        let calls = parts.map_values(|p: Part| aggregates(p));
        assert(calls.drop_first() =~= Seq::empty());
        assert(calls.flatten() =~= aggregates(part)) by {
            assert(calls.flatten() == calls[0] + calls.drop_first().flatten());
        }
        assert(calls_of(query) == calls.flatten());
    }
}

/// Its `condition` asks for each of the two events.
pub(super) proof fn lemma_rule_asks(query: Query, a: Path, b: Path, login: Path, id: Path, ip: Text)
    requires
        is_rule_of_two(query, a, b, login, id, ip),
    ensures
        asks_each(query),
{
    lemma_rule_names(query, a, b, login, id, ip);
    assert forall|v: Text| #[trigger] names_input(query, v) implies exists|k: int|
        0 <= k < query.condition@.len() && line_asks(#[trigger] query.condition@[k], v) by {
        if let Kind::And(of) = said(query.condition@[0]).is {
            assert(part_asks(of@[0], a.of@));
            assert(part_asks(of@[1], b.of@));
        }
        assert(line_asks(query.condition@[0], v));
    }
}

/// The rule meets what the theorems ask of a query.
pub(super) proof fn lemma_rule_asked(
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
        // `Lowering::scan` finds the two events; the profile has `count`.
        input_of(l, a.of@) matches Some(n) && 0 <= n <= usize::MAX,
        input_of(l, b.of@) matches Some(n) && 0 <= n <= usize::MAX,
        input_of(l, ip) is None,
        !l.outcomes.has(ip),
        names_told(a, b, ip),
        has_function(l, "count"@),
    ensures
        may_lack(query) == Set::<Text>::empty(),
        groups_read(query).len() == 0,
        plain_lines(query),
        ordinary_lines(query),
        one_each(l, query),
        super::ordinary::finds_inputs(l, query),
        match_by(query).len() > 0,
        ends_there(query),
        are_lines(l, query.outcome@, true),
        lines_covered(query.condition@),
        denies_none(query),
        aggregates_alone(query),
        in_turn(query.outcome@, 1),
        starts_plainly(query),
        joins_two(query),
        asks_each(query),
        names_plain(query),
        match_by(query)[0].is is Variable,
{
    lemma_rule_denies(query, a, b, login, id, ip);
    super::stood::lemma_ordinary(l, query, a, b, line_at(query, 2), ip);
    super::ordinary::lemma_literal_own(line_at(query, 2), login);
    assert forall|i: int| #[trigger] is_test(query, i) implies compared(line_at(query, i)) == Some(
        login,
    ) by {
        assert(i == 2);
    }
    lemma_rule_requires(query, a, b, login, id, ip);
    lemma_rule_covered(l, query, a, b, login, id, ip);
    lemma_rule_starts(query, a, b, login, id, ip);
    lemma_rule_asks(query, a, b, login, id, ip);
}

} // verus!
