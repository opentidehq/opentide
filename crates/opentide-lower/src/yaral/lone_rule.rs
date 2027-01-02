//! One whole rule of one event meets what the theorem asks of a query.
//!
//! The rule is:
//!
//! ```text
//! events:    $e.principal.hostname = $ip
//!            $e.metadata.product_name = "opentide"
//! match:     $ip over 5m
//! outcome:   $n = count($e.metadata.id)
//!            $a = $n + 1
//!            $b = $n + 2
//! condition: $e and $n > 3
//! ```
//!
//! Any three plain fields of events may stand for its own ([`is_lone_rule`]). What is proved
//! ([`lemma_lone_rule`]): it is the rule of `yaral::lone_grouped`, one of `yaral::lone_fed`, and has
//! what `returned::is_ordinary_rule` asks of the query alone.
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::value::Text;
use opentide_yaral::reading::{Call, Kind, Line, Part, Path, Query, Says, Sign};
use vstd::prelude::*;

use super::aggs_read::has_function;
use super::allowed::aggregates_alone;
use super::conditions::lines_covered;
use super::expr::{covered, covered_truth, plain_literal};
use super::headed::{is_own_name, names_stand_apart};
use super::left_so::{counts_nothing, line_uncounted, part_uncounted};
use super::lines::{are_lines, assigned, is_bare};
use super::lone_fed::rule_of_one;
use super::lone_grouped::counts_field;
use super::match_held::lists_names;
use super::meaning::asked::Root;
use super::meaning::stages::conditions::{countable, forces, may_lack, required};
use super::meaning::stages::copies::{group_calls, groups_read};
use super::meaning::stages::groups::window_of;
use super::meaning::stages::outcomes::{aggregates, argument, calls_of};
use super::meaning::stages::reads::{
    crossed, is_table, match_by, once, parts_of, reading_parts, reads_root, variables,
};
use super::ordinary::{assigned_once, compared, literal_lines, ordinary_lines};
use super::parts::{children, lemma_child_below, lemma_preorder, preorder, preorders, values_of};
use super::plans::ends_there;
use super::query::Root0;
use super::read_vars::{
    all_plain, lemma_crossed, lemma_names_variables, lemma_uses_wanted, lists_plain,
};
use super::relaid::{part_bare, part_plain, path_plain, reading, reads_plainly, said_parts};
use super::rule_asked::{each_is, lemma_flat, lemma_flat_all, lemma_kept_none, said};
use super::rule_met::{is_both, is_over, is_rule, is_sum, stands_off};
use super::shown::{is_variable, name_in, part_in};
use super::sourced::{
    Want, lemma_root_read, named_root, query_wanted, reads_wanted, sources_plain,
};
use super::started::{
    asks_each, joins_some, line_asks, lines_assign, may_name, names_apart, names_input,
    names_plain, part_asks, said_by, starts_plainly,
};
use super::stood::{assigns, defined, defines, is_test, line_at, plain_lines};
use super::totalled::totals_alone;
use super::{Lowering, depths::shallow};

verus! {

// ---- The rule
/// Whether a path is a plain field of the rule's event, as `$e.principal.hostname`.
pub(super) open spec fn is_field(path: Path) -> bool {
    path_plain(path) && path.of@ == "e"@ && named_root(path) is None
}

/// Whether a line of `outcome` is this variable, `=` and an expression.
pub(super) open spec fn gives(line: Line, name: Text) -> bool {
    &&& assigned(line) is Some
    &&& name_in(line) == name
    &&& line.says is Part
    &&& said(line).is matches Kind::Compare(named, Sign::Eq, of, _) && is_variable(*named, name)
        && *of == part_in(line)
}

/// Whether a query is the rule: `host` is the field that is `$ip`, `kind` the one that is compared
/// and `id` the one that is counted.
pub(super) open spec fn is_lone_rule(query: Query, host: Path, kind: Path, id: Path) -> bool {
    let lines = query.outcome@;
    let at = part_in(lines[0]).at;
    &&& is_field(host) && is_field(kind) && is_field(id)
    &&& query.events@.len() == 2
    &&& query.events@[0].says is Part && query.events@[1].says is Part
    &&& defined(line_at(query, 0)) == Some(("ip"@, host))
    &&& line_at(query, 1).is matches Kind::Compare(left, Sign::Eq, right, false) && left.is
        == Kind::Field(kind) && right.is is Text && plain_literal(*right)
    &&& query.matched@.len() == 1
    &&& match_by(query).len() == 1 && is_variable(match_by(query)[0], "ip"@)
    &&& window_of(query) matches Some(w) && w.kind is Hop && w.seconds == Some(300i64)
    &&& lines.len() == 3
    &&& gives(lines[0], "n"@) && gives(lines[1], "a"@) && gives(lines[2], "b"@)
    &&& part_in(lines[0]).is matches Kind::Call(call) && call.name@ == "count"@ && call.args@.len()
        == 1 && call.args@[0].name is None && (call.args@[0].value matches Some(arg) && arg.is
        == Kind::Field(id))
    &&& is_sum(part_in(lines[1]), 1) && is_sum(part_in(lines[2]), 2)
    &&& part_in(lines[1]).at != part_in(lines[2]).at
    &&& stands_off(part_in(lines[1]), at) && stands_off(part_in(lines[2]), at)
    &&& query.condition@.len() == 1
    &&& query.condition@[0].says matches Says::Part(part) && is_both(part) && stands_off(part, at)
    &&& ends_there(query)
    &&& query.setup@.len() == 0
    &&& query.options@.len() == 0
}

// ---- Its parts
/// Whether a part is one of the rule's, but for the parts in it: a field where `fields` lets one
/// stand, and a variable of these names.
spec fn is_node(part: Part, fields: bool, names: Set<Text>) -> bool {
    match part.is {
        Kind::Field(path) => fields && is_field(path),
        Kind::Variable(x) => names.contains(x@),
        Kind::Int(_) | Kind::Text(_) | Kind::Compare(..) | Kind::And(_) | Kind::Math(..) => true,
        Kind::Call(call) => call.name@ == "count"@ && forall|i: int|
            0 <= i < call.args@.len() ==> (#[trigger] call.args@[i]).value is Some,
        _ => false,
    }
}

/// Whether a part and each in it is one.
spec fn is_tree(part: Part, fields: bool, names: Set<Text>) -> bool {
    forall|k: int|
        0 <= k < preorder(part).len() ==> is_node(#[trigger] preorder(part)[k], fields, names)
}

/// Whether a part and each in it are so.
pub(super) open spec fn all_of(part: Part, p: spec_fn(Part) -> bool) -> bool {
    forall|k: int| 0 <= k < preorder(part).len() ==> p(#[trigger] preorder(part)[k])
}

/// A part and each in it are so where it is and what is right under it are.
pub(super) proof fn lemma_all_of(part: Part, p: spec_fn(Part) -> bool)
    requires
        p(part),
        forall|i: int| 0 <= i < children(part).len() ==> all_of(#[trigger] children(part)[i], p),
    ensures
        all_of(part, p),
{
    lemma_preorder(part);
    let all = preorder(part);
    assert forall|k: int| 0 <= k < all.len() implies p(#[trigger] all[k]) by {
        if k > 0 {
            assert(all[k] == preorders(children(part))[k - 1]);
            super::started::lemma_read_of(children(part), k - 1);
            let (i, n) = choose|i: int, n: int|
                0 <= i < children(part).len() && 0 <= n < preorder(children(part)[i]).len()
                    && #[trigger] preorder(children(part)[i])[n] == all[k];
            assert(all_of(children(part)[i], p));
        }
    }
}

/// A part is a tree where it is a node and what is right under it are trees.
proof fn lemma_tree(part: Part, fields: bool, names: Set<Text>)
    requires
        is_node(part, fields, names),
        forall|i: int|
            0 <= i < children(part).len() ==> is_tree(#[trigger] children(part)[i], fields, names),
    ensures
        is_tree(part, fields, names),
{
    let p = |x: Part| is_node(x, fields, names);
    assert forall|i: int| 0 <= i < children(part).len() implies all_of(
        #[trigger] children(part)[i],
        p,
    ) by {
        assert(is_tree(children(part)[i], fields, names));
    }
    lemma_all_of(part, p);
    assert forall|k: int| 0 <= k < preorder(part).len() implies is_node(
        #[trigger] preorder(part)[k],
        fields,
        names,
    ) by {
        assert(p(preorder(part)[k]));
    }
}

/// What is right under a tree is one.
proof fn lemma_under(part: Part, fields: bool, names: Set<Text>, i: int)
    requires
        is_tree(part, fields, names),
        0 <= i < children(part).len(),
    ensures
        is_node(part, fields, names),
        is_tree(children(part)[i], fields, names),
        is_smaller_than(children(part)[i], part),
{
    lemma_preorder(part);
    lemma_child_below(part, i);
    assert(preorder(part)[0] == part);
    let one = children(part)[i];
    assert forall|n: int| 0 <= n < preorder(one).len() implies is_node(
        #[trigger] preorder(one)[n],
        fields,
        names,
    ) by {
        let k = lemma_in_preorders(children(part), i, n);
        assert(preorder(part)[k + 1] == preorder(one)[n]);
    }
}

/// Where a part of one of some parts stands in all of theirs.
proof fn lemma_in_preorders(parts: Seq<Part>, i: int, n: int) -> (k: int)
    requires
        0 <= i < parts.len(),
        0 <= n < preorder(parts[i]).len(),
    ensures
        0 <= k < preorders(parts).len(),
        preorders(parts)[k] == preorder(parts[i])[n],
    decreases parts.len(),
{
    let less = parts.drop_last();
    let last = parts.last();
    assert(preorders(parts) == preorders(less) + preorder(last));
    if i == parts.len() - 1 {
        preorders(less).len() + n
    } else {
        assert(less[i] == parts[i]);
        lemma_in_preorders(less, i, n)
    }
}

// ---- What each tree has
/// No `in` of a tree looks in a list, and no call in one is `group`.
proof fn lemma_tree_plain(part: Part, fields: bool, names: Set<Text>)
    requires
        is_tree(part, fields, names),
    ensures
        all_plain(part),
        group_calls(part).len() == 0,
    decreases part,
{
    lemma_preorder(part);
    assert(preorder(part)[0] == part);
    assert(is_node(part, fields, names));
    assert forall|i: int| 0 <= i < children(part).len() implies all_plain(
        #[trigger] children(part)[i],
    ) && group_calls(children(part)[i]).len() == 0 by {
        lemma_under(part, fields, names, i);
        lemma_tree_plain(children(part)[i], fields, names);
    }
    let none = |c: Call| false;
    lemma_flat_all(none);
    match part.is {
        Kind::And(of) => {
            assert forall|i: int| 0 <= i < of@.len() implies group_calls(#[trigger] of@[i]).len()
                == 0 by {
                assert(children(part)[i] == of@[i]);
            }
            assert(each_is(group_calls(part), none));
        },
        Kind::Compare(a, _, b, _) => {
            assert(children(part)[0] == *a && children(part)[1] == *b);
        },
        Kind::Call(call) => {
            reveal_strlit("count");
            reveal_strlit("group");
            assert("count"@[0] != "group"@[0]);
            assert forall|i: int| 0 <= i < call.args@.len() implies (
            #[trigger] call.args@[i]).value is Some && group_calls(call.args@[i].value->0).len()
                == 0 by {
                super::lone::lemma_values_have(call.args@, i);
                let k = choose|k: int|
                    0 <= k < values_of(call.args@).len() && values_of(call.args@)[k]
                        == call.args@[i].value->0;
                assert(children(part)[k] == call.args@[i].value->0);
            }
            assert(each_is(group_calls(part), none));
        },
        _ => {},
    }
    if group_calls(part).len() > 0 {
        assert(none(group_calls(part)[0]));
    }
}

/// Whether a line says a part, and each part in it is so.
pub(super) open spec fn says_all(line: Line, p: spec_fn(Part) -> bool) -> bool {
    line.says is Part && forall|n: int|
        0 <= n < preorder(said(line)).len() ==> p(#[trigger] preorder(said(line))[n])
}

/// What the parts of some lines all are, if the parts of each of them are.
pub(super) proof fn lemma_said_all(lines: Seq<Line>, p: spec_fn(Part) -> bool)
    requires
        forall|i: int| 0 <= i < lines.len() ==> says_all(#[trigger] lines[i], p),
    ensures
        forall|k: int| 0 <= k < said_parts(lines).len() ==> p(#[trigger] said_parts(lines)[k]),
    decreases lines.len(),
{
    if lines.len() > 0 {
        let less = lines.drop_last();
        assert forall|i: int| 0 <= i < less.len() implies says_all(#[trigger] less[i], p) by {
            assert(less[i] == lines[i]);
        }
        lemma_said_all(less, p);
        let last = lines[lines.len() - 1];
        assert(says_all(last, p));
        assert(said_by(last) == Some(said(last)));
        let before = said_parts(less);
        assert forall|k: int| 0 <= k < said_parts(lines).len() implies p(
            #[trigger] said_parts(lines)[k],
        ) by {
            if k < before.len() {
                assert(p(before[k]));
            } else {
                assert(said_parts(lines)[k] == preorder(said(last))[k - before.len()]);
                assert(p(preorder(said(last))[k - before.len()]));
            }
        }
    }
}

// ---- The parts of the rule
/// The names that stand in `events` and `match`, in `outcome` and in `condition`.
spec fn names_low() -> Set<Text> {
    set!["ip"@]
}

spec fn names_high() -> Set<Text> {
    set!["n"@, "a"@, "b"@]
}

spec fn names_end() -> Set<Text> {
    set!["n"@, "e"@]
}

/// Whether each part that the rule says is a tree.
spec fn has_trees(query: Query) -> bool {
    &&& forall|i: int|
        0 <= i < query.events@.len() ==> (#[trigger] query.events@[i]).says is Part && is_tree(
            said(query.events@[i]),
            true,
            names_low(),
        )
    &&& query.matched@.len() == 1
    &&& match_by(query) == query.matched@[0].by@
    &&& forall|i: int|
        0 <= i < match_by(query).len() ==> is_tree(#[trigger] match_by(query)[i], true, names_low())
    &&& forall|i: int|
        0 <= i < query.outcome@.len() ==> (#[trigger] query.outcome@[i]).says is Part && is_tree(
            said(query.outcome@[i]),
            true,
            names_high(),
        )
    &&& forall|i: int|
        0 <= i < query.condition@.len() ==> (#[trigger] query.condition@[i]).says is Part
            && is_tree(said(query.condition@[i]), false, names_end())
}

/// A part with nothing under it is a tree where it is a node.
proof fn lemma_leaf(part: Part, fields: bool, names: Set<Text>)
    requires
        is_node(part, fields, names),
        children(part).len() == 0,
    ensures
        is_tree(part, fields, names),
{
    lemma_tree(part, fields, names);
}

/// A comparison of two leaves is one.
proof fn lemma_pair(part: Part, fields: bool, names: Set<Text>)
    requires
        part.is matches Kind::Compare(a, _, b, _) && is_tree(*a, fields, names) && is_tree(
            *b,
            fields,
            names,
        ),
    ensures
        is_tree(part, fields, names),
{
    if let Kind::Compare(a, _, b, _) = part.is {
        assert(children(part) =~= seq![*a, *b]);
        lemma_tree(part, fields, names);
    }
}

/// So is `$n + 1`.
proof fn lemma_sum_tree(part: Part, by: int)
    requires
        is_sum(part, by),
    ensures
        is_tree(part, true, names_high()),
{
    if let Kind::Math(first, rest) = part.is {
        lemma_leaf(*first, true, names_high());
        lemma_leaf(rest@[0].1, true, names_high());
        assert(children(part) =~= seq![*first, rest@[0].1]);
        lemma_tree(part, true, names_high());
    }
}

/// The rule's parts are trees.
#[verifier::spinoff_prover]
proof fn lemma_rule_trees(query: Query, host: Path, kind: Path, id: Path)
    requires
        is_lone_rule(query, host, kind, id),
    ensures
        has_trees(query),
{
    hide(is_tree);
    hide(stands_off);
    let (low, high, end) = (names_low(), names_high(), names_end());
    let (first, second) = (line_at(query, 0), line_at(query, 1));
    if let Kind::Compare(a, _, b, _) = first.is {
        lemma_leaf(*a, true, low);
        lemma_leaf(*b, true, low);
        lemma_pair(first, true, low);
    }
    if let Kind::Compare(a, _, b, _) = second.is {
        lemma_leaf(*a, true, low);
        lemma_leaf(*b, true, low);
        lemma_pair(second, true, low);
    }
    assert(said(query.events@[0]) == first && said(query.events@[1]) == second);
    lemma_leaf(match_by(query)[0], true, low);
    assert(match_by(query) =~= query.matched@[0].by@);
    let lines = query.outcome@;
    let of = part_in(lines[0]);
    if let Kind::Call(call) = of.is {
        let arg = call.args@[0].value->0;
        lemma_leaf(arg, true, high);
        assert(children(of) =~= seq![arg]) by {
            reveal_with_fuel(values_of, 2);
        }
        lemma_tree(of, true, high);
    }
    lemma_sum_tree(part_in(lines[1]), 1);
    lemma_sum_tree(part_in(lines[2]), 2);
    assert forall|i: int| 0 <= i < 3 implies (#[trigger] lines[i]).says is Part && is_tree(
        said(lines[i]),
        true,
        high,
    ) by {
        assert(i == 0 || i == 1 || i == 2);
        if let Kind::Compare(named, _, of, _) = said(lines[i]).is {
            lemma_leaf(*named, true, high);
            lemma_pair(said(lines[i]), true, high);
        }
    }
    let all = said(query.condition@[0]);
    if let Kind::And(of) = all.is {
        lemma_leaf(of@[0], false, end);
        if let Kind::Compare(a, _, b, _) = of@[1].is {
            lemma_leaf(*a, false, end);
            lemma_leaf(*b, false, end);
            lemma_pair(of@[1], false, end);
        }
        assert forall|i: int| 0 <= i < children(all).len() implies is_tree(
            #[trigger] children(all)[i],
            false,
            end,
        ) by {
            assert(i == 0 || i == 1);
        }
        lemma_tree(all, false, end);
    }
}

// ---- What the theorem asks of it
/// The rule reads `$e` and no other variable.
#[verifier::spinoff_prover]
proof fn lemma_rule_names(query: Query, host: Path, kind: Path, id: Path)
    requires
        is_lone_rule(query, host, kind, id),
        has_trees(query),
    ensures
        forall|v: Text| #[trigger] names_input(query, v) <==> v == "e"@,
{
    assert forall|v: Text| #[trigger] names_input(query, v) implies v == "e"@ by {}
    super::started::lemma_side_read(line_at(query, 0), host);
    assert(said_by(query.events@[0]) == Some(line_at(query, 0)));
}

/// Its reads say their source plainly.
#[verifier::spinoff_prover]
proof fn lemma_rule_sources(query: Query)
    requires
        has_trees(query),
    ensures
        lists_plain(query),
        sources_plain(query),
{
    assert forall|i: int| 0 <= i < query.events@.len() implies all_plain(
        said(#[trigger] query.events@[i]),
    ) by {
        lemma_tree_plain(said(query.events@[i]), true, names_low());
    }
    assert forall|i: int| 0 <= i < query.outcome@.len() implies all_plain(
        said(#[trigger] query.outcome@[i]),
    ) by {
        lemma_tree_plain(said(query.outcome@[i]), true, names_high());
    }
    assert forall|i: int| 0 <= i < query.condition@.len() implies all_plain(
        said(#[trigger] query.condition@[i]),
    ) by {
        lemma_tree_plain(said(query.condition@[i]), false, names_end());
    }
    assert forall|i: int| 0 <= i < match_by(query).len() implies all_plain(
        #[trigger] match_by(query)[i],
    ) by {
        lemma_tree_plain(match_by(query)[i], true, names_low());
    }
    assert(lists_plain(query));
    lemma_none_read(query, Want::Misshapen);
    lemma_uses_wanted(query, Want::Misshapen);
    assert forall|v: Text|
        !(#[trigger] reads_root(query, v, Root::Graph) && reads_root(
            query,
            v,
            Root::Detection,
        )) by {
        lemma_none_read(query, Want::From(v, Root0::Graph));
        lemma_root_read(query, v);
    }
    assert forall|v: Text| #[trigger] crossed(query.events@).contains(v) implies !is_table(v) by {
        lemma_crossed(query.events@, v);
    }
}

/// None of its reads is misshapen or of another source.
proof fn lemma_none_read(query: Query, w: Want)
    requires
        has_trees(query),
        w is Misshapen || w is From,
    ensures
        !query_wanted(query, w),
{
    lemma_short_names();
    assert forall|part: Part, fields: bool, names: Set<Text>| #[trigger]
        is_tree(part, fields, names) implies !reads_wanted(part, w) by {
        if reads_wanted(part, w) {
            let k = choose|k: int|
                0 <= k < preorder(part).len() && super::sourced::part_wanted(
                    #[trigger] preorder(part)[k],
                    w,
                );
            assert(is_node(preorder(part)[k], fields, names));
        }
    }
}

/// So the rows of `$e` are those of events: no read names another source.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_rule_of_events(query: Query, host: Path, kind: Path, id: Path)
    requires
        is_lone_rule(query, host, kind, id),
    ensures
        !reads_root(query, "e"@, Root::Graph),
        !reads_root(query, "e"@, Root::Detection),
        !is_table("e"@),
{
    hide(is_lone_rule);
    lemma_rule_trees(query, host, kind, id);
    lemma_lone_rule(query, host, kind, id);
    lemma_short_names();
    lemma_none_read(query, Want::From("e"@, Root0::Graph));
    lemma_none_read(query, Want::From("e"@, Root0::Detection));
    lemma_root_read(query, "e"@);
}

/// No part of `outcome` or `condition` is counted but `$n`, which is none of `events`.
#[verifier::spinoff_prover]
proof fn lemma_rule_uncounted(query: Query, host: Path, kind: Path, id: Path)
    requires
        is_lone_rule(query, host, kind, id),
        has_trees(query),
        forall|x: Text| #[trigger] assigns(query, x) ==> x == "ip"@,
    ensures
        counts_nothing(query),
{
    lemma_short_names();
    assert forall|k: int| 0 <= k < query.outcome@.len() implies line_uncounted(
        query,
        #[trigger] query.outcome@[k],
    ) by {
        let part = said(query.outcome@[k]);
        assert(is_tree(part, true, names_high()));
        assert forall|i: int| 0 <= i < preorder(part).len() implies part_uncounted(
            query,
            #[trigger] preorder(part)[i],
        ) by {
            assert(is_node(preorder(part)[i], true, names_high()));
        }
    }
    assert forall|k: int| 0 <= k < query.condition@.len() implies line_uncounted(
        query,
        #[trigger] query.condition@[k],
    ) by {
        let part = said(query.condition@[k]);
        assert(is_tree(part, false, names_end()));
        assert forall|i: int| 0 <= i < preorder(part).len() implies part_uncounted(
            query,
            #[trigger] preorder(part)[i],
        ) by {
            assert(is_node(preorder(part)[i], false, names_end()));
        }
    }
}

/// The names of the rule have one letter but for `$ip`, and no two are one.
proof fn lemma_short_names()
    ensures
        "n"@ =~= seq!['n'],
        "a"@ =~= seq!['a'],
        "b"@ =~= seq!['b'],
        "e"@ =~= seq!['e'],
        "ip"@ =~= seq!['i', 'p'],
{
    reveal_strlit("n");
    reveal_strlit("a");
    reveal_strlit("b");
    reveal_strlit("e");
    reveal_strlit("ip");
}

/// It reads plain fields alone, and none in its `condition`.
#[verifier::spinoff_prover]
proof fn lemma_rule_reads(query: Query)
    requires
        has_trees(query),
        ends_there(query),
    ensures
        reads_plainly(query),
{
    let (p, q) = (|part: Part| part_plain(part), |part: Part| part_bare(part));
    assert forall|part: Part, names: Set<Text>| #[trigger] is_node(part, true, names) implies p(
        part,
    ) by {
        lemma_count_lists();
    }
    assert forall|part: Part, names: Set<Text>| #[trigger] is_node(part, false, names) implies q(
        part,
    ) by {
        lemma_count_lists();
    }
    lemma_said_all(query.events@, p);
    lemma_said_all(query.outcome@, p);
    lemma_said_all(query.condition@, q);
    let by = match_by(query);
    assert forall|k: int| 0 <= k < preorders(by).len() implies p(#[trigger] preorders(by)[k]) by {
        super::started::lemma_read_of(by, k);
        let (i, n) = choose|i: int, n: int|
            0 <= i < by.len() && 0 <= n < preorder(by[i]).len() && #[trigger] preorder(by[i])[n]
                == preorders(by)[k];
        assert(is_tree(by[i], true, names_low()));
        assert(is_node(preorder(by[i])[n], true, names_low()));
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

/// `count` takes no list.
pub(super) proof fn lemma_count_lists()
    ensures
        !super::meaning::stages::reads::takes_lists("count"@),
{
    reveal_strlit("count");
    reveal_strlit("arrays.");
    reveal_strlit("group");
    assert("count"@[0] == 'c' && "arrays."@[0] == 'a');
}

/// Its one event is there in each detection, and no call of `group` is in it.
#[verifier::spinoff_prover]
proof fn lemma_rule_requires(query: Query, host: Path, kind: Path, id: Path)
    requires
        is_lone_rule(query, host, kind, id),
        has_trees(query),
        lists_plain(query),
        forall|v: Text| #[trigger] names_input(query, v) <==> v == "e"@,
    ensures
        forall|v: Text| #[trigger] variables(query).contains(v) <==> v == "e"@,
        countable(query).contains("e"@),
        may_lack(query) == Set::<Text>::empty(),
        groups_read(query).len() == 0,
        asks_each(query),
{
    let e = "e"@;
    lemma_short_names();
    assert forall|v: Text| #[trigger] variables(query).contains(v) <==> v == e by {
        lemma_names_variables(query, v);
    }
    let all = said(query.condition@[0]);
    assert(parts_of(query.condition@) =~= seq![all]) by {
        reveal_with_fuel(parts_of, 2);
    }
    if let Kind::And(of) = all.is {
        assert(forces(query, of@[0], e));
        assert(forces(query, all, e));
        assert(part_asks(of@[0], e));
    }
    assert(forces(query, parts_of(query.condition@)[0], e));
    assert(required(query, e));
    assert(line_asks(query.condition@[0], e));
    let lacks = |v: Text| !required(query, v);
    assert forall|k: int| 0 <= k < variables(query).len() implies !lacks(
        #[trigger] variables(query)[k],
    ) by {
        assert(variables(query).contains(variables(query)[k]));
    }
    lemma_kept_none(variables(query), lacks);
    assert(variables(query).filter(lacks) =~= Seq::empty());
    assert(may_lack(query) =~= Set::<Text>::empty());
    lemma_no_groups(query);
    lemma_countable_has(query, e);
}

proof fn lemma_no_groups(query: Query)
    requires
        has_trees(query),
    ensures
        groups_read(query).len() == 0,
{
    let none = |c: Call| false;
    let parts = reading_parts(query);
    let calls = parts.map_values(|p: Part| group_calls(p));
    let free = |p: Part| group_calls(p).len() == 0;
    assert forall|i: int| 0 <= i < query.events@.len() implies (
    #[trigger] query.events@[i]).says is Part && free(said(query.events@[i])) by {
        lemma_tree_plain(said(query.events@[i]), true, names_low());
    }
    assert forall|i: int| 0 <= i < query.outcome@.len() implies (
    #[trigger] query.outcome@[i]).says is Part && free(said(query.outcome@[i])) by {
        lemma_tree_plain(said(query.outcome@[i]), true, names_high());
    }
    super::rule_asked::lemma_line_parts(query.events@, free);
    super::rule_asked::lemma_line_parts(query.outcome@, free);
    let (one, by) = (parts_of(query.events@), match_by(query));
    assert forall|i: int| 0 <= i < parts.len() implies free(#[trigger] parts[i]) by {
        if i < one.len() {
            assert(free(one[i]));
        } else if i < one.len() + by.len() {
            lemma_tree_plain(by[i - one.len()], true, names_low());
        } else {
            assert(free(parts_of(query.outcome@)[i - one.len() - by.len()]));
        }
    }
    assert forall|i: int, k: int| 0 <= i < calls.len() && 0 <= k < calls[i].len() implies none(
        #[trigger] calls[i][k],
    ) by {
        assert(free(parts[i]));
    }
    lemma_flat(calls, none);
    if groups_read(query).len() > 0 {
        assert(none(calls.flatten()[0]));
    }
}

/// A variable that is no table's row can be counted by its name.
pub(super) proof fn lemma_countable_has(query: Query, v: Text)
    requires
        variables(query).contains(v),
        !is_table(v),
    ensures
        countable(query).contains(v),
{
    let bare = |v: Text|
        if is_table(v) {
            v.skip(1)
        } else {
            v
        };
    let vars = variables(query).map_values(bare);
    let n = choose|n: int| 0 <= n < variables(query).len() && variables(query)[n] == v;
    assert(vars[n] == v);
    let placeholders = parts_of(query.events@).map_values(
        |p: Part| super::meaning::stages::reads::named(p),
    ).flatten();
    assert((vars + placeholders)[n] == v);
    lemma_once_has(vars + placeholders, v);
}

proof fn lemma_once_has(names: Seq<Text>, v: Text)
    requires
        names.contains(v),
    ensures
        once(names).contains(v),
    decreases names.len(),
{
    let n = choose|n: int| 0 <= n < names.len() && names[n] == v;
    let less = names.drop_last();
    if n < less.len() {
        assert(less[n] == v);
        lemma_once_has(less, v);
        let k = choose|k: int| 0 <= k < once(less).len() && once(less)[k] == v;
        assert(once(names)[k] == v);
    } else if once(less).contains(v) {
        let k = choose|k: int| 0 <= k < once(less).len() && once(less)[k] == v;
        assert(once(names)[k] == v);
    } else {
        assert(once(names)[once(less).len() as int] == v);
    }
}

/// Its `condition` is of the kinds that are proved.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_rule_condition(query: Query, host: Path, kind: Path, id: Path)
    requires
        is_lone_rule(query, host, kind, id),
    ensures
        lines_covered(query.condition@),
{
    hide(stands_off);
    let all = said(query.condition@[0]);
    if let Kind::And(of) = all.is {
        assert(children(all) == of@);
        assert(covered_truth(of@[0], 1));
        if let Kind::Compare(left, _, right, _) = of@[1].is {
            assert(super::expr::covered_plain(*left, 2));
            assert(super::expr::covered_plain(*right, 2));
            assert(children(of@[1]) =~= seq![*left, *right]);
            assert(super::compare::of_values(of@[1], 1));
        }
        assert(super::compare::covered(of@[1], 1));
        assert(covered_truth(of@[1], 1)) by {
            reveal_with_fuel(covered_truth, 2);
        }
        assert forall|i: int|
            0 <= i < children(all).len() && is_smaller_than(
                children(all)[i],
                all,
            ) implies covered_truth(#[trigger] children(all)[i], 1) by {
            assert(i == 0 || i == 1);
        }
    }
    assert(covered_truth(all, 0));
}

/// Its lines are of the kinds that are proved.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_rule_covered(l: Lowering, query: Query, host: Path, kind: Path, id: Path)
    requires
        is_lone_rule(query, host, kind, id),
        has_function(l, "count"@),
    ensures
        are_lines(l, query.outcome@, true),
        lines_covered(query.condition@),
{
    hide(stands_off);
    let lines = query.outcome@;
    if let Kind::Call(call) = part_in(lines[0]).is {
        let arg = call.args@[0].value->0;
        assert(children(arg).len() == 0);
        assert(covered(arg, 1));
    }
    lemma_sum_covered(part_in(lines[1]), 1);
    lemma_sum_covered(part_in(lines[2]), 2);
    lemma_rule_condition(query, host, kind, id);
}

proof fn lemma_sum_covered(part: Part, by: int)
    requires
        is_sum(part, by),
    ensures
        covered(part, 0),
        !is_bare(part),
{
    if let Kind::Math(first, rest) = part.is {
        let last = rest@[0].1;
        assert(children(part) =~= seq![*first, last]);
        assert(children(*first).len() == 0 && children(last).len() == 0);
        assert(covered(*first, 1));
        assert(covered(last, 1));
        assert(super::math::covered(part, 0));
    }
}

/// Whether the one aggregate of a rule is the whole of its first line.
pub(super) open spec fn counts_once(query: Query) -> bool {
    &&& calls_of(query).len() == 1
    &&& calls_of(query)[0].0 == part_in(query.outcome@[0]).at
    &&& part_in(query.outcome@[0]).is == Kind::Call(calls_of(query)[0].1)
}

/// Its one aggregate is the whole of a line.
#[verifier::spinoff_prover]
proof fn lemma_rule_totals(query: Query, host: Path, kind: Path, id: Path)
    requires
        is_lone_rule(query, host, kind, id),
        has_trees(query),
    ensures
        aggregates_alone(query),
        counts_once(query),
        totals_alone(query),
        names_stand_apart(query),
{
    lemma_short_names();
    reveal_strlit("window_start");
    reveal_strlit("window_end");
    let lines = query.outcome@;
    lemma_sum_covered(part_in(lines[1]), 1);
    lemma_sum_covered(part_in(lines[2]), 2);
    let at = part_in(lines[0]).at;
    assert(part_in(lines[1]).at != at && part_in(lines[2]).at != at);
    assert forall|k: int| 1 <= k < 3 implies {
        &&& !super::lines::totals_somewhere(part_in(#[trigger] lines[k]))
        &&& aggregates(said(lines[k])).len() == 0
    } by {
        lemma_sum_totals(part_in(lines[k]), k);
        if let Kind::Compare(named, _, of, _) = said(lines[k]).is {
            assert(aggregates(*named).len() == 0);
        }
    }
    let of = part_in(lines[0]);
    if let Kind::Call(call) = of.is {
        let arg = call.args@[0].value->0;
        assert(argument(call, 0) == Some(arg));
        assert(children(arg).len() == 0);
        assert(shallow(arg, 1));
        if let Kind::Compare(named, _, right, _) = said(lines[0]).is {
            assert(aggregates(*named) =~= Seq::empty());
            assert(aggregates(*right) == seq![(of.at, call)]);
            assert(aggregates(said(lines[0])) =~= seq![(of.at, call)]);
        }
        let parts = parts_of(lines);
        assert(parts =~= seq![said(lines[0]), said(lines[1]), said(lines[2])]) by {
            reveal_with_fuel(parts_of, 4);
        }
        let calls = parts.map_values(|p: Part| aggregates(p));
        assert(calls.flatten() =~= seq![(of.at, call)]) by {
            reveal_with_fuel(Seq::flatten, 4);
            assert(calls[1] =~= Seq::empty() && calls[2] =~= Seq::empty());
            assert(calls.drop_first()[0] == calls[1]);
            assert(calls.drop_first().drop_first()[0] == calls[2]);
        }
        assert(calls_of(query) == calls.flatten());
        assert(calls_of(query)[0] == (of.at, call));
    }
    assert forall|i: int, j: int| 0 <= i < j < lines.len() implies part_in(#[trigger] lines[i]).at
        != part_in(#[trigger] lines[j]).at && name_in(lines[i]) != name_in(lines[j]) by {
        assert((i == 0 || i == 1) && (j == 1 || j == 2));
    }
}

proof fn lemma_sum_totals(part: Part, by: int)
    requires
        is_sum(part, by),
    ensures
        !super::lines::totals_somewhere(part),
        aggregates(part).len() == 0,
{
    lemma_sum_tree(part, by);
    if let Kind::Math(first, rest) = part.is {
        let last = rest@[0].1;
        lemma_preorder(part);
        lemma_preorder(*first);
        lemma_preorder(last);
        assert(children(part) =~= seq![*first, last]);
        assert(preorder(*first) =~= seq![*first] && preorder(last) =~= seq![last]);
        assert(preorders(children(part)) =~= seq![*first, last]) by {
            reveal_with_fuel(preorders, 3);
            assert(children(part).drop_last() =~= seq![*first]);
            assert(children(part).drop_last().drop_last() =~= Seq::empty());
        }
        assert(preorder(part) =~= seq![part, *first, last]);
        let none = |c: (opentide_core::ByteSpan, Call)| false;
        lemma_flat_all(none);
        assert(aggregates(*first).len() == 0 && aggregates(last).len() == 0);
        assert(each_is(aggregates(part), none));
        if aggregates(part).len() > 0 {
            assert(none(aggregates(part)[0]));
        }
    }
}

/// What its lines of `events` are.
#[verifier::spinoff_prover]
proof fn lemma_rule_lines(query: Query, host: Path, kind: Path, id: Path)
    requires
        is_lone_rule(query, host, kind, id),
    ensures
        forall|i: int, x: Text| #[trigger] defines(query, i, x) <==> i == 0 && x == "ip"@,
        forall|x: Text| #[trigger] assigns(query, x) <==> x == "ip"@,
        plain_lines(query),
        ordinary_lines(query),
        literal_lines(query),
        assigned_once(query),
{
    let test = line_at(query, 1);
    assert(defined(test) is None);
    assert forall|i: int| #[trigger] is_test(query, i) implies i == 1 by {}
    assert(defines(query, 0, "ip"@));
    if let Kind::Compare(left, _, right, _) = test.is {
        assert(super::meaning::stages::reads::named(*left) =~= Seq::empty());
        assert(super::meaning::stages::reads::named(*right) =~= Seq::empty());
        assert(super::meaning::stages::reads::named(test) =~= Seq::empty());
        assert(super::meaning::stages::reads::sides(test) =~= Seq::empty());
    }
    super::ordinary::lemma_literal_own(test, kind);
    assert(compared(test) == Some(kind));
}

/// The rule has what the theorem asks of a query.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_lone_rule(query: Query, host: Path, kind: Path, id: Path)
    requires
        is_lone_rule(query, host, kind, id),
    ensures
        is_rule(query),
        counts_field(query, id),
        rule_of_one(query, "e"@),
        forall|v: Text| #[trigger] variables(query).contains(v) <==> v == "e"@,
        defined(line_at(query, 0)) == Some(("ip"@, host)),
        forall|i: int, x: Text| #[trigger] defines(query, i, x) <==> i == 0 && x == "ip"@,
        is_field(host) && is_field(kind) && is_field(id),
        may_lack(query) == Set::<Text>::empty(),
        groups_read(query).len() == 0,
        plain_lines(query),
        ordinary_lines(query),
        starts_plainly(query),
        joins_some(query),
        asks_each(query),
        names_plain(query),
        names_apart(query),
        names_stand_apart(query),
        totals_alone(query),
        aggregates_alone(query),
        counts_once(query),
        lists_plain(query),
        sources_plain(query),
        counts_nothing(query),
        ends_there(query),
        match_by(query).len() == 1,
        is_variable(match_by(query)[0], "ip"@),
        window_of(query) matches Some(w) && w.kind is Hop && w.seconds == Some(300i64),
{
    hide(is_rule);
    hide(has_trees);
    hide(names_stand_apart);
    hide(totals_alone);
    hide(stands_off);
    lemma_rule_trees(query, host, kind, id);
    lemma_rule_names(query, host, kind, id);
    lemma_rule_sources(query);
    lemma_rule_lines(query, host, kind, id);
    lemma_rule_uncounted(query, host, kind, id);
    lemma_rule_reads(query);
    lemma_rule_requires(query, host, kind, id);
    lemma_rule_totals(query, host, kind, id);
    lemma_short_names();
    assert(is_rule(query)) by {
        reveal(is_rule);
    }
    assert forall|x: Text| #[trigger] lines_assign(query.outcome@, x) implies x != "ip"@ by {
        let k = choose|k: int|
            0 <= k < query.outcome@.len() && super::started::line_assigns(
                #[trigger] query.outcome@[k],
                x,
            );
        assert(k == 0 || k == 1 || k == 2);
    }
    assert(starts_plainly(query));
    assert(names_input(query, "e"@));
    assert(match_by(query) == query.matched@[0].by@) by {
        reveal(has_trees);
    }
}

/// It sets no option.
pub(super) proof fn lemma_rule_options(query: Query, host: Path, kind: Path, id: Path)
    requires
        is_lone_rule(query, host, kind, id),
    ensures
        query.options@.len() == 0,
{
}

} // verus!
