//! The variables of a query, as the meaning lists them and as the lowering finds its inputs.
//!
//! What is proved: a variable is one of `reads::variables` exactly where the code has an input for
//! it (`started::names_input`, [`lemma_names_variables`]), so the joins of a query are of its
//! variables, each once ([`lemma_all_vars`]). The two read a query in different ways: the meaning
//! by what each kind of part reads (`uses`), the code by every part there is.
//!
//! They differ in two places, which are a premise of the query ([`lists_plain`]): what the list
//! beside `in` reads (`$e.principal.ip in ($f.target.ip, "10.0.0.1")`), which the meaning counts
//! for no read, and a table's column before `in` with nothing before it (`%t.ip in %l.ip`), which
//! the code counts for none; so are the parts that a `left join` stands on.
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::value::Text;
use opentide_yaral::reading::{Argument, Kind, Line, Operator, Part, Query, Says};
use vstd::prelude::*;

use super::meaning::stages::reads::{
    Use, all_uses, crossed, match_by, once, parts_of, reading_parts, table_var, takes_lists, uses,
    uses_list, variables,
};
use super::ordinary::Made as Lines;
use super::paired::vars_of;
use super::parts::{
    children, is_column, lemma_child_below, lemma_preorder, lemma_value_of_one, preorder,
    preorders, values_of,
};
use super::sourced::{
    Want, lines_wanted, match_wanted, one_wanted, part_wanted, parts_wanted, query_wanted,
    reads_wanted, use_wanted,
};
use super::started::{
    are_found, is_of, joins_some, lines_cross, lines_name, match_names_one, names_input, names_one,
    one_names, parts_name, reads_name, said_by,
};
use super::stood::is_joined;
use super::tied::{are_chained, are_named};
use super::whole::Joining;

verus! {

/// Whether an `in` reads what the part before it does and nothing else.
pub(super) open spec fn list_plain(part: Part) -> bool {
    part.is matches Kind::In(a, _, b, _) ==> !(is_column(*a) && a.at.start == part.at.start) && (
    is_column(*b) || forall|v: Text| !#[trigger] reads_name(*b, v))
}

/// Whether each `in` in a part does.
pub(super) open spec fn all_plain(part: Part) -> bool
    decreases part,
{
    &&& list_plain(part)
    &&& forall|i: int|
        0 <= i < children(part).len() && is_smaller_than(children(part)[i], part) ==> all_plain(
            #[trigger] children(part)[i],
        )
}

/// Whether nothing in a part is read as a whole list: there is no `any` or `all`, and no function
/// that takes one.
pub(super) open spec fn takes_none(part: Part) -> bool
    decreases part,
{
    &&& !(part.is is Each)
    &&& (part.is matches Kind::Call(call) ==> !takes_lists(call.name@))
    &&& forall|i: int|
        0 <= i < children(part).len() && is_smaller_than(children(part)[i], part) ==> takes_none(
            #[trigger] children(part)[i],
        )
}

/// Whether the parts of some lines do, and none is a `left join` on something.
pub(super) open spec fn lines_plain(lines: Seq<Line>) -> bool {
    forall|k: int|
        0 <= k < lines.len() ==> match (#[trigger] lines[k]).says {
            Says::Part(part) => all_plain(part),
            Says::Outer(on) => on is None,
            _ => true,
        }
}

/// Whether what a query reads is all that is written in it: the part before each `in` and not the
/// list beside it reads something, and there is no `left join` on something.
pub(super) open spec fn lists_plain(query: Query) -> bool {
    &&& lines_plain(query.events@)
    &&& lines_plain(query.outcome@)
    &&& lines_plain(query.condition@)
    &&& forall|k: int| 0 <= k < match_by(query).len() ==> all_plain(#[trigger] match_by(query)[k])
}

/// Whether one of some reads is what is wanted.
pub(super) open spec fn has_use(read: Seq<Use>, w: Want) -> bool {
    exists|k: int| 0 <= k < read.len() && use_wanted(#[trigger] read[k], w)
}

spec fn some_use(each: Seq<Seq<Use>>, w: Want) -> bool {
    exists|i: int| 0 <= i < each.len() && has_use(#[trigger] each[i], w)
}

proof fn lemma_use_both(a: Seq<Use>, b: Seq<Use>, w: Want)
    ensures
        has_use(a + b, w) == (has_use(a, w) || has_use(b, w)),
{
    let all = a + b;
    if has_use(a, w) {
        let k = choose|k: int| 0 <= k < a.len() && use_wanted(#[trigger] a[k], w);
        assert(all[k] == a[k]);
    }
    if has_use(b, w) {
        let k = choose|k: int| 0 <= k < b.len() && use_wanted(#[trigger] b[k], w);
        assert(all[a.len() + k] == b[k]);
    }
    if has_use(all, w) {
        let k = choose|k: int| 0 <= k < all.len() && use_wanted(#[trigger] all[k], w);
        if k < a.len() {
            assert(a[k] == all[k]);
        } else {
            assert(b[k - a.len()] == all[k]);
        }
    }
}

/// The same lists one after the other are the same, however each is written.
broadcast proof fn lemma_flat_same(a: Seq<Seq<Use>>, b: Seq<Seq<Use>>)
    requires
        a.len() == b.len(),
        forall|i: int| 0 <= i < a.len() ==> #[trigger] a[i] == b[i],
    ensures
        #[trigger] a.flatten() == #[trigger] b.flatten(),
{
    assert(a =~= b);
}

/// What is read in some lists of reads is read in one of them.
proof fn lemma_use_flat(each: Seq<Seq<Use>>, w: Want)
    ensures
        has_use(each.flatten(), w) == some_use(each, w),
    decreases each.len(),
{
    if each.len() > 0 {
        let rest = each.drop_first();
        lemma_use_flat(rest, w);
        lemma_use_both(each.first(), rest.flatten(), w);
        assert(each.flatten() == each.first() + rest.flatten());
        if some_use(each, w) {
            let i = choose|i: int| 0 <= i < each.len() && has_use(#[trigger] each[i], w);
            if i > 0 {
                assert(rest[i - 1] == each[i]);
            }
        }
        if some_use(rest, w) {
            let i = choose|i: int| 0 <= i < rest.len() && has_use(#[trigger] rest[i], w);
            assert(each[i + 1] == rest[i]);
        }
        if has_use(each.first(), w) {
            assert(has_use(each[0], w));
        }
    } else {
        assert(each.flatten().len() == 0);
    }
}

/// Whether one of some parts reads what is wanted.
pub(super) open spec fn some_wanted(parts: Seq<Part>, w: Want) -> bool {
    exists|i: int| 0 <= i < parts.len() && reads_wanted(#[trigger] parts[i], w)
}

spec fn some_reads(parts: Seq<Part>, w: Want) -> bool {
    exists|i: int| 0 <= i < parts.len() && reads_wanted(#[trigger] parts[i], w)
}

/// What the preorders of some parts have one of them has.
proof fn lemma_preorders_name(parts: Seq<Part>, w: Want)
    ensures
        one_wanted(preorders(parts), preorders(parts).len() as int, w) == some_reads(parts, w),
    decreases parts.len(),
{
    if parts.len() > 0 {
        let (rest, last) = (parts.drop_last(), parts.last());
        let (a, b) = (preorders(rest), preorder(last));
        let all = preorders(parts);
        lemma_preorders_name(rest, w);
        assert(all == a + b);
        if one_wanted(all, all.len() as int, w) {
            let k = choose|k: int| 0 <= k < all.len() && part_wanted(#[trigger] all[k], w);
            if k < a.len() {
                assert(part_wanted(a[k], w));
                let i = choose|i: int| 0 <= i < rest.len() && reads_wanted(#[trigger] rest[i], w);
                assert(parts[i] == rest[i]);
            } else {
                assert(part_wanted(b[k - a.len()], w));
                assert(reads_wanted(parts[parts.len() - 1], w));
            }
        }
        if some_reads(parts, w) {
            let i = choose|i: int| 0 <= i < parts.len() && reads_wanted(#[trigger] parts[i], w);
            if i < rest.len() {
                assert(reads_wanted(rest[i], w));
                let k = choose|k: int| 0 <= k < a.len() && part_wanted(#[trigger] a[k], w);
                assert(all[k] == a[k]);
            } else {
                let k = choose|k: int| 0 <= k < b.len() && part_wanted(#[trigger] b[k], w);
                assert(all[a.len() + k] == b[k]);
            }
        }
    }
}

/// A part reads a variable itself, or a part right under it does.
proof fn lemma_name_under(part: Part, w: Want)
    ensures
        reads_wanted(part, w) == (part_wanted(part, w) || some_reads(children(part), w)),
{
    let (all, under) = (preorder(part), preorders(children(part)));
    lemma_preorder(part);
    lemma_preorders_name(children(part), w);
    if reads_wanted(part, w) {
        let k = choose|k: int| 0 <= k < all.len() && part_wanted(#[trigger] all[k], w);
        if k > 0 {
            assert(under[k - 1] == all[k]);
        }
    }
    if part_wanted(part, w) {
        assert(all[0] == part);
    }
    if one_wanted(under, under.len() as int, w) {
        let k = choose|k: int| 0 <= k < under.len() && part_wanted(#[trigger] under[k], w);
        assert(all[k + 1] == under[k]);
    }
}

proof fn lemma_child_plain(part: Part, i: int)
    requires
        all_plain(part),
        0 <= i < children(part).len(),
    ensures
        all_plain(children(part)[i]),
        takes_none(part) ==> takes_none(children(part)[i]),
        is_smaller_than(children(part)[i], part),
{
    lemma_child_below(part, i);
}

/// The reads of some parts one after the other are those of each.
proof fn lemma_parts_use(parts: Seq<Part>, each: Seq<Seq<Use>>, w: Want)
    requires
        each.len() == parts.len(),
        forall|i: int|
            0 <= i < parts.len() ==> has_use(#[trigger] each[i], w) == reads_wanted(parts[i], w),
    ensures
        has_use(each.flatten(), w) == some_reads(parts, w),
{
    lemma_use_flat(each, w);
    if some_use(each, w) {
        let i = choose|i: int| 0 <= i < each.len() && has_use(#[trigger] each[i], w);
        assert(reads_wanted(parts[i], w));
    }
    if some_reads(parts, w) {
        let i = choose|i: int| 0 <= i < parts.len() && reads_wanted(#[trigger] parts[i], w);
        assert(has_use(each[i], w));
    }
}

/// The values of some arguments are those that there are.
proof fn lemma_values_there(args: Seq<Argument>, i: int)
    requires
        0 <= i < args.len(),
        args[i].value is Some,
    ensures
        exists|k: int|
            0 <= k < values_of(args).len() && #[trigger] values_of(args)[k] == args[i].value->0,
    decreases args.len(),
{
    let rest = args.drop_last();
    if i < args.len() - 1 {
        assert(rest[i] == args[i]);
        lemma_values_there(rest, i);
        let k = choose|k: int|
            0 <= k < values_of(rest).len() && #[trigger] values_of(rest)[k] == args[i].value->0;
        assert(values_of(args)[k] == values_of(rest)[k]);
    } else {
        assert(values_of(args)[values_of(args).len() - 1] == args[i].value->0);
    }
}

/// The same of the values of some arguments, where one without a value reads nothing.
proof fn lemma_arguments_use(args: Seq<Argument>, each: Seq<Seq<Use>>, w: Want)
    requires
        each.len() == args.len(),
        forall|i: int|
            0 <= i < args.len() ==> has_use(#[trigger] each[i], w) == (args[i].value is Some
                && reads_wanted(args[i].value->0, w)),
    ensures
        has_use(each.flatten(), w) == some_reads(values_of(args), w),
{
    let all = values_of(args);
    lemma_use_flat(each, w);
    if some_use(each, w) {
        let i = choose|i: int| 0 <= i < each.len() && has_use(#[trigger] each[i], w);
        lemma_values_there(args, i);
        let k = choose|k: int| 0 <= k < all.len() && #[trigger] all[k] == args[i].value->0;
        assert(reads_wanted(all[k], w));
    }
    if some_reads(all, w) {
        let k = choose|k: int| 0 <= k < all.len() && reads_wanted(#[trigger] all[k], w);
        lemma_value_of_one(args, k);
        let i = choose|i: int| 0 <= i < args.len() && (#[trigger] args[i]).value == Some(all[k]);
        assert(has_use(each[i], w));
    }
}

proof fn lemma_one_child(part: Part, w: Want, a: Part)
    requires
        children(part) =~= seq![a],
    ensures
        some_reads(children(part), w) == reads_wanted(a, w),
{
    assert(children(part)[0] == a);
}

/// The parts of a list are read as the one list says.
proof fn lemma_list_use(part: Part, of: Seq<Part>, w: Want, listed: bool)
    requires
        children(part) == of,
        forall|i: int|
            0 <= i < of.len() ==> has_use(uses(#[trigger] of[i], listed), w) == reads_wanted(
                of[i],
                w,
            ),
    ensures
        has_use(uses_list(of, listed), w) == some_reads(of, w),
{
    let each = Seq::new(
        of.len(),
        |i: int|
            if 0 <= i < of.len() {
                uses(of[i], listed)
            } else {
                Seq::empty()
            },
    );
    assert(uses_list(of, listed) == each.flatten()) by {
        broadcast use lemma_flat_same;

    }
    lemma_parts_use(of, each, w);
}

/// A part that reads what is wanted reads some variable.
proof fn lemma_wanted_named(part: Part, w: Want)
    requires
        reads_wanted(part, w),
    ensures
        exists|v: Text| #[trigger] reads_name(part, v),
{
    reveal_strlit("%");
    assert("%"@ =~= seq!['%']);
    let all = preorder(part);
    let k = choose|k: int| 0 <= k < all.len() && part_wanted(#[trigger] all[k], w);
    let v = match all[k].is {
        Kind::Field(path) => path.of@,
        Kind::Column(table, _) => table_var(table@),
        _ => arbitrary(),
    };
    assert(is_of(all[k], v));
    assert(reads_name(part, v));
}

/// A part reads a variable as one that is wanted of it just where it reads it.
proof fn lemma_wanted_of(part: Part, v: Text)
    ensures
        reads_wanted(part, Want::Of(v)) == reads_name(part, v),
{
    reveal_strlit("%");
    assert("%"@ =~= seq!['%']);
    let all = preorder(part);
    assert forall|k: int| 0 <= k < all.len() implies part_wanted(#[trigger] all[k], Want::Of(v))
        == is_of(all[k], v) by {}
}

/// What the meaning says that a part reads is what stands in it.
#[verifier::spinoff_prover]
proof fn lemma_part_uses(part: Part, w: Want, listed: bool)
    requires
        all_plain(part),
        w is Listed ==> !listed && takes_none(part),
    ensures
        has_use(uses(part, listed), w) == reads_wanted(part, w),
    decreases part,
{
    hide(reads_name);
    hide(has_use);
    lemma_name_under(part, w);
    match part.is {
        Kind::Field(path) => {
            reveal(has_use);
            assert(use_wanted(uses(part, listed)[0], w) == part_wanted(part, w));
        },
        Kind::Column(table, _) => {
            reveal(has_use);
            assert(use_wanted(uses(part, listed)[0], w) == part_wanted(part, w));
        },
        Kind::And(of)
        | Kind::Or(of)
        | Kind::Of(_, of)
        | Kind::If(of)
        | Kind::Array(of)
        | Kind::Broken(of)
        | Kind::Deep(of, _) => {
            assert forall|i: int| 0 <= i < of@.len() implies has_use(
                uses(#[trigger] of@[i], listed),
                w,
            ) == reads_wanted(of@[i], w) by {
                lemma_child_plain(part, i);
                lemma_part_uses(of@[i], w, listed);
            }
            lemma_list_use(part, of@, w, listed);
        },
        Kind::Not(of) | Kind::Minus(of) => {
            lemma_child_plain(part, 0);
            lemma_one_child(part, w, *of);
            lemma_part_uses(*of, w, listed);
        },
        Kind::Each(_, of) => {
            lemma_child_plain(part, 0);
            lemma_one_child(part, w, *of);
            lemma_part_uses(*of, w, true);
        },
        Kind::Compare(a, _, b, _) => {
            lemma_child_plain(part, 0);
            lemma_child_plain(part, 1);
            assert(children(part)[0] == *a && children(part)[1] == *b);
            lemma_part_uses(*a, w, listed);
            lemma_part_uses(*b, w, listed);
            lemma_use_both(uses(*a, listed), uses(*b, listed), w);
        },
        Kind::In(a, _, b, _) => {
            lemma_child_plain(part, 0);
            assert(children(part)[0] == *a);
            lemma_part_uses(*a, w, listed);
            assert(children(part).len() == 2 ==> children(part)[1] == *b && !is_column(*b));
            if reads_wanted(*b, w) && !is_column(*b) {
                lemma_wanted_named(*b, w);
            }
        },
        Kind::Math(first, rest) => {
            let of = rest@.map_values(|one: (Operator, Part)| one.1);
            let each = Seq::new(
                rest@.len(),
                |i: int|
                    if 0 <= i < rest@.len() {
                        uses(rest@[i].1, listed)
                    } else {
                        Seq::empty()
                    },
            );
            lemma_child_plain(part, 0);
            assert(children(part)[0] == *first);
            lemma_part_uses(*first, w, listed);
            assert forall|i: int| 0 <= i < of.len() implies has_use(#[trigger] each[i], w)
                == reads_wanted(of[i], w) by {
                assert(children(part)[i + 1] == rest@[i].1);
                lemma_child_plain(part, i + 1);
                lemma_part_uses(rest@[i].1, w, listed);
            }
            lemma_parts_use(of, each, w);
            assert(uses(part, listed) == uses(*first, listed) + each.flatten()) by {
                broadcast use lemma_flat_same;

            }
            lemma_use_both(uses(*first, listed), each.flatten(), w);
            if some_reads(of, w) {
                let i = choose|i: int| 0 <= i < of.len() && reads_wanted(#[trigger] of[i], w);
                assert(children(part)[i + 1] == of[i]);
            }
            if some_reads(children(part), w) {
                let i = choose|i: int|
                    0 <= i < children(part).len() && reads_wanted(#[trigger] children(part)[i], w);
                if i > 0 {
                    assert(of[i - 1] == children(part)[i]);
                }
            }
        },
        Kind::Call(call) => {
            let each = Seq::new(
                call.args@.len(),
                |i: int|
                    if 0 <= i < call.args@.len() {
                        match call.args@[i].value {
                            Some(v) => uses(
                                v,
                                listed || (takes_lists(call.name@) && v.is is Field),
                            ),
                            None => Seq::empty(),
                        }
                    } else {
                        Seq::empty()
                    },
            );
            assert forall|i: int| 0 <= i < call.args@.len() implies has_use(#[trigger] each[i], w)
                == (call.args@[i].value is Some && reads_wanted(call.args@[i].value->0, w)) by {
                if let Some(of) = call.args@[i].value {
                    lemma_argument_plain(part, call.args@, i);
                    lemma_part_uses(of, w, listed || (takes_lists(call.name@) && of.is is Field));
                } else {
                    reveal(has_use);
                }
            }
            lemma_arguments_use(call.args@, each, w);
            assert(uses(part, listed) == each.flatten()) by {
                broadcast use lemma_flat_same;

            }
        },
        Kind::Write(write) => {
            let each = Seq::new(
                write.args@.len(),
                |i: int|
                    if 0 <= i < write.args@.len() {
                        match write.args@[i].value {
                            Some(v) => uses(v, listed),
                            None => Seq::empty(),
                        }
                    } else {
                        Seq::empty()
                    },
            );
            assert forall|i: int| 0 <= i < write.args@.len() implies has_use(#[trigger] each[i], w)
                == (write.args@[i].value is Some && reads_wanted(write.args@[i].value->0, w)) by {
                if let Some(of) = write.args@[i].value {
                    lemma_argument_plain(part, write.args@, i);
                    lemma_part_uses(of, w, listed);
                } else {
                    reveal(has_use);
                }
            }
            lemma_arguments_use(write.args@, each, w);
            assert(uses(part, listed) == each.flatten()) by {
                broadcast use lemma_flat_same;

            }
        },
        _ => {
            reveal(has_use);
        },
    }
}

proof fn lemma_argument_plain(part: Part, args: Seq<Argument>, i: int)
    requires
        all_plain(part),
        children(part) == values_of(args),
        0 <= i < args.len(),
        args[i].value is Some,
    ensures
        all_plain(args[i].value->0),
        takes_none(part) ==> takes_none(args[i].value->0),
        is_smaller_than(args[i].value->0, part),
{
    lemma_values_there(args, i);
    let k = choose|k: int|
        0 <= k < values_of(args).len() && #[trigger] values_of(args)[k] == args[i].value->0;
    lemma_child_plain(part, k);
}

// ---- The lines
/// The parts of some lines read what the lines do.
proof fn lemma_lines_read(lines: Seq<Line>, w: Want)
    requires
        lines_plain(lines),
    ensures
        some_reads(parts_of(lines), w) == lines_wanted(lines, lines.len() as int, w),
        forall|i: int| 0 <= i < parts_of(lines).len() ==> all_plain(#[trigger] parts_of(lines)[i]),
    decreases lines.len(),
{
    if lines.len() > 0 {
        let (rest, last) = (lines.drop_last(), lines.last());
        let (all, less) = (parts_of(lines), parts_of(rest));
        assert(lines[lines.len() - 1] == last);
        assert(lines_plain(rest)) by {
            assert forall|k: int| 0 <= k < rest.len() implies match (#[trigger] rest[k]).says {
                Says::Part(part) => all_plain(part),
                Says::Outer(on) => on is None,
                _ => true,
            } by {
                assert(rest[k] == lines[k]);
            }
        }
        lemma_lines_read(rest, w);
        assert forall|i: int| 0 <= i < all.len() implies all_plain(#[trigger] all[i]) by {
            if i < less.len() {
                assert(all[i] == less[i]);
            }
        }
        if some_reads(all, w) {
            let i = choose|i: int| 0 <= i < all.len() && reads_wanted(#[trigger] all[i], w);
            if i < less.len() {
                assert(all[i] == less[i]);
                let k = choose|k: int|
                    0 <= k < rest.len() && (said_by(#[trigger] rest[k]) matches Some(part)
                        && reads_wanted(part, w));
                assert(rest[k] == lines[k]);
            } else {
                assert(said_by(lines[lines.len() - 1]) == Some(all[i]));
            }
        }
        if lines_wanted(lines, lines.len() as int, w) {
            let k = choose|k: int|
                0 <= k < lines.len() && (said_by(#[trigger] lines[k]) matches Some(part)
                    && reads_wanted(part, w));
            if k < rest.len() {
                assert(rest[k] == lines[k]);
                let i = choose|i: int| 0 <= i < less.len() && reads_wanted(#[trigger] less[i], w);
                assert(all[i] == less[i]);
            } else {
                assert(all[all.len() - 1] == said_by(last)->0);
            }
        }
    }
}

pub(super) proof fn lemma_crossed(lines: Seq<Line>, v: Text)
    ensures
        crossed(lines).contains(v) == lines_cross(lines, lines.len() as int, v),
    decreases lines.len(),
{
    if lines.len() > 0 {
        let (rest, last) = (lines.drop_last(), lines.last());
        let (all, less) = (crossed(lines), crossed(rest));
        assert(lines[lines.len() - 1] == last);
        lemma_crossed(rest, v);
        if all.contains(v) {
            let i = choose|i: int| 0 <= i < all.len() && all[i] == v;
            if i < less.len() {
                assert(less[i] == v);
                let k = choose|k: int|
                    0 <= k < rest.len() && ((#[trigger] rest[k]).says matches Says::Cross(names)
                        && names_one(names@, names@.len() as int, v));
                assert(rest[k] == lines[k]);
            } else if let Says::Cross(vars) = last.says {
                assert(vars@[i - less.len()]@ == v);
                assert(names_one(vars@, vars@.len() as int, v));
            }
        }
        if lines_cross(lines, lines.len() as int, v) {
            let k = choose|k: int|
                0 <= k < lines.len() && ((#[trigger] lines[k]).says matches Says::Cross(names)
                    && names_one(names@, names@.len() as int, v));
            if k < rest.len() {
                assert(rest[k] == lines[k]);
                let i = choose|i: int| 0 <= i < less.len() && less[i] == v;
                assert(all[i] == v);
            } else if let Says::Cross(vars) = last.says {
                let n = choose|n: int| 0 <= n < vars@.len() && (#[trigger] vars@[n])@ == v;
                assert(all[less.len() + n] == v);
            }
        }
    }
}

/// Some things each once are the same things.
proof fn lemma_once_has<T>(of: Seq<T>, x: T)
    ensures
        once(of).contains(x) == of.contains(x),
    decreases of.len(),
{
    if of.len() > 0 {
        let (rest, before) = (of.drop_last(), once(of.drop_last()));
        lemma_once_has(rest, x);
        lemma_once_has(rest, of.last());
        assert(of[of.len() - 1] == of.last());
        if of.contains(x) {
            let i = choose|i: int| 0 <= i < of.len() && of[i] == x;
            if i < rest.len() {
                assert(rest[i] == x);
                let k = choose|k: int| 0 <= k < before.len() && before[k] == x;
                assert(once(of)[k] == x);
            } else if !before.contains(of.last()) {
                assert(once(of)[before.len() as int] == x);
            }
        }
        if once(of).contains(x) {
            let k = choose|k: int| 0 <= k < once(of).len() && once(of)[k] == x;
            if k < before.len() {
                assert(before[k] == x);
                let i = choose|i: int| 0 <= i < rest.len() && rest[i] == x;
                assert(of[i] == x);
            }
        }
    }
}

proof fn lemma_some_both(a: Seq<Part>, b: Seq<Part>, w: Want)
    ensures
        some_reads(a + b, w) == (some_reads(a, w) || some_reads(b, w)),
{
    let all = a + b;
    if some_reads(a, w) {
        let k = choose|k: int| 0 <= k < a.len() && reads_wanted(#[trigger] a[k], w);
        assert(all[k] == a[k]);
    }
    if some_reads(b, w) {
        let k = choose|k: int| 0 <= k < b.len() && reads_wanted(#[trigger] b[k], w);
        assert(all[a.len() + k] == b[k]);
    }
    if some_reads(all, w) {
        let k = choose|k: int| 0 <= k < all.len() && reads_wanted(#[trigger] all[k], w);
        if k < a.len() {
            assert(a[k] == all[k]);
        } else {
            assert(b[k - a.len()] == all[k]);
        }
    }
}

/// What the meaning says that `events`, `match` and `outcome` read the code finds there, and none of
/// it is read as a whole list where nothing in them is.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_reading_wanted(query: Query, w: Want)
    requires
        lists_plain(query),
        w is Listed ==> forall|i: int|
            0 <= i < reading_parts(query).len() ==> takes_none(#[trigger] reading_parts(query)[i]),
    ensures
        has_use(all_uses(reading_parts(query)), w) == some_wanted(reading_parts(query), w),
{
    hide(reads_wanted);
    hide(has_use);
    hide(all_plain);
    hide(takes_none);
    let (events, outcome) = (parts_of(query.events@), parts_of(query.outcome@));
    let by = match_by(query);
    let parts = reading_parts(query);
    lemma_lines_read(query.events@, w);
    lemma_lines_read(query.outcome@, w);
    let each = parts.map_values(|p: Part| uses(p, false));
    assert forall|i: int| 0 <= i < parts.len() implies has_use(#[trigger] each[i], w)
        == reads_wanted(parts[i], w) by {
        assert(all_plain(parts[i]));
        lemma_part_uses(parts[i], w, false);
    }
    lemma_parts_use(parts, each, w);
}

/// What the meaning says that a query reads, but for what it crosses, the code finds.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_uses_wanted(query: Query, w: Want)
    requires
        !(w is Listed),
        lists_plain(query),
        query.matched@.len() <= 1,
    ensures
        has_use(all_uses(reading_parts(query) + parts_of(query.condition@)), w) == query_wanted(
            query,
            w,
        ),
{
    hide(reads_wanted);
    hide(has_use);
    hide(all_plain);
    let (events, outcome, condition) = (
        parts_of(query.events@),
        parts_of(query.outcome@),
        parts_of(query.condition@),
    );
    let by = match_by(query);
    let parts = reading_parts(query) + condition;
    lemma_lines_read(query.events@, w);
    lemma_lines_read(query.outcome@, w);
    lemma_lines_read(query.condition@, w);
    lemma_some_both(events, by, w);
    lemma_some_both(events + by, outcome, w);
    lemma_some_both(reading_parts(query), condition, w);
    assert(match_wanted(query, query.matched@.len() as int, w) == some_reads(by, w)) by {
        if some_reads(by, w) {
            assert(parts_wanted(query.matched@[0].by@, by.len() as int, w));
        }
    }
    let each = parts.map_values(|p: Part| uses(p, false));
    assert forall|i: int| 0 <= i < parts.len() implies has_use(#[trigger] each[i], w)
        == reads_wanted(parts[i], w) by {
        assert(all_plain(parts[i]));
        lemma_part_uses(parts[i], w, false);
    }
    lemma_parts_use(parts, each, w);
}

/// A variable is one of the query's for the meaning where the code has an input for it.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_names_variables(query: Query, v: Text)
    requires
        lists_plain(query),
        query.matched@.len() <= 1,
    ensures
        names_input(query, v) == variables(query).contains(v),
{
    hide(reads_name);
    hide(reads_wanted);
    hide(lists_plain);
    let w = Want::Of(v);
    lemma_uses_wanted(query, w);
    lemma_crossed(query.events@, v);
    assert forall|part: Part| #[trigger] reads_wanted(part, w) == reads_name(part, v) by {
        lemma_wanted_of(part, v);
    }
    assert(lines_wanted(query.events@, query.events@.len() as int, w) == lines_name(
        query.events@,
        query.events@.len() as int,
        v,
    ));
    assert(lines_wanted(query.outcome@, query.outcome@.len() as int, w) == lines_name(
        query.outcome@,
        query.outcome@.len() as int,
        v,
    ));
    assert(lines_wanted(query.condition@, query.condition@.len() as int, w) == lines_name(
        query.condition@,
        query.condition@.len() as int,
        v,
    ));
    assert forall|parts: Seq<Part>, n: int| #[trigger]
        parts_wanted(parts, n, w) == parts_name(parts, n, v) by {}
    assert(match_wanted(query, query.matched@.len() as int, w) == match_names_one(
        query,
        query.matched@.len() as int,
        v,
    ));
    let read = all_uses(reading_parts(query) + parts_of(query.condition@));
    let vars = read.map_values(|u: Use| u.var);
    let all = vars + crossed(query.events@);
    lemma_once_has(all, v);
    assert(vars.contains(v) == has_use(read, w)) by {
        if vars.contains(v) {
            let k = choose|k: int| 0 <= k < vars.len() && vars[k] == v;
            assert(use_wanted(read[k], w));
        }
        if has_use(read, w) {
            let k = choose|k: int| 0 <= k < read.len() && use_wanted(#[trigger] read[k], w);
            assert(vars[k] == v);
        }
    }
    assert(all.contains(v) == (vars.contains(v) || crossed(query.events@).contains(v))) by {
        if vars.contains(v) {
            let k = choose|k: int| 0 <= k < vars.len() && vars[k] == v;
            assert(all[k] == v);
        }
        if crossed(query.events@).contains(v) {
            let more = crossed(query.events@);
            let k = choose|k: int| 0 <= k < more.len() && more[k] == v;
            assert(all[vars.len() + k] == v);
        }
    }
}

/// The joins are of the variables of the query, each once.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_all_vars(query: Query, lines: Lines, join: Joining)
    requires
        lists_plain(query),
        query.matched@.len() <= 1,
        joins_some(query),
        are_named(lines, join, query),
        are_chained(lines, join),
    ensures
        vars_of(join.links).to_set() == variables(query).to_set(),
{
    hide(names_input);
    hide(variables);
    hide(lists_plain);
    let inputs = lines.was.inputs@;
    let vars = vars_of(join.links);
    let some = choose|v: Text| #[trigger] names_input(query, v);
    assert forall|v: Text| #[trigger] vars.contains(v) == variables(query).contains(v) by {
        lemma_names_variables(query, v);
        if vars.contains(v) {
            let a = choose|a: int| 0 <= a < vars.len() && vars[a] == v;
            let i = join.chain[a].0 as int;
            assert(inputs[i].var@ == v);
            assert(names_input(query, some) ==> names_input(query, inputs[i].var@));
        }
        if names_input(query, v) {
            let i = choose|i: int| 0 <= i < inputs.len() && (#[trigger] inputs[i]).var@ == v;
            assert(is_joined(join.chain, i as usize));
            let a = choose|a: int|
                0 <= a < join.chain.len() && (#[trigger] join.chain[a]).0 == i as usize;
            assert(vars[a] == v);
        }
    }
    assert(vars.to_set() =~= variables(query).to_set());
}

} // verus!
