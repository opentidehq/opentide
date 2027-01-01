//! What `mvfilter` and `mvmap` give: what they ask of each value of a list.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::called_said::{calls_it, lemma_argument_taken};
#[cfg(verus_keep_ghost)]
use super::listed::{held_as, is_flat, shaped};
#[cfg(verus_keep_ghost)]
use super::listed_said::{given_as, lemma_settled_as, lemma_values};
#[cfg(verus_keep_ghost)]
use super::reach::{lemma_reach_looked, told_reach};
#[cfg(verus_keep_ghost)]
use super::said::lemma_field_told;
#[cfg(verus_keep_ghost)]
use super::sides::{lemma_side, of_a_list, side, typed};
#[cfg(verus_keep_ghost)]
use super::{
    Made, Meant, Val, as_splunk_holds, asked, made_said, told_condition, told_covered, told_known,
    told_made, told_truth, told_type, told_val, value_said,
};
#[cfg(verus_keep_ghost)]
use crate::called::{
    is_filtered, is_mapped, kept_of, lemma_kept_worth, lemma_mapped_worth, over_each,
};
#[cfg(verus_keep_ghost)]
use crate::form::{Predicate, Term, Value as _};
#[cfg(verus_keep_ghost)]
use crate::made::plainly;
#[cfg(verus_keep_ghost)]
use crate::spl::Lowering;
#[cfg(verus_keep_ghost)]
use crate::spl::held::laid_out;
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::plain as as_splunk_has;
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::values::operators::{chained, holds, some};
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::values::typing::{
    Checked, anything, checked, column, function_column, known, picked,
};
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::values::{
    Ty, call_of, first_type, flattened, gathered, inside, made as meant, mapped, named, one_field,
    reads, settled, values_of,
};
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::{
    Layout, On, can_hold, field, is_arrival, is_of, known_of, may_have, read,
};
#[cfg(verus_keep_ghost)]
use crate::spl::plain::{Expr, Join, Read, Says};
#[cfg(verus_keep_ghost)]
use crate::spl::table::{Column, Kind, Table};
#[cfg(verus_keep_ghost)]
use crate::told::{there, true_when, worth};
#[cfg(verus_keep_ghost)]
use crate::worked::two_worth;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::present;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, listed, one};
use vstd::prelude::*;

/// The names of functions, letter by letter.
#[cfg(verus_keep_ghost)]
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

verus! {

// ---- The field that a condition reads
/// Whether what a part of a box reads is this field, or no field.
pub(in crate::spl) open spec fn is_the_read(part: Read, name: Text) -> bool {
    match part {
        Read::Name(read) => read@ == name,
        Read::Field(read) => read@ == name,
        Read::Text(_) => true,
    }
}

/// Whether an expression has no other field than this one, no name with points and no macro.
pub(in crate::spl) open spec fn reads_only(of: Expr, name: Text) -> bool
    decreases of,
{
    match of.says {
        Says::All(parts) => forall|i: int|
            0 <= i < parts@.len() ==> reads_only(#[trigger] parts@[i], name),
        Says::Any(parts) => forall|i: int|
            0 <= i < parts@.len() ==> reads_only(#[trigger] parts@[i], name),
        Says::Call(_, parts) => forall|i: int|
            0 <= i < parts@.len() ==> reads_only(#[trigger] parts@[i], name),
        Says::Xor(a, b) => reads_only(*a, name) && reads_only(*b, name),
        Says::Compare(_, _, a, b) => reads_only(*a, name) && reads_only(*b, name),
        Says::Like(a, b) => reads_only(*a, name) && reads_only(*b, name),
        Says::Not(a) => reads_only(*a, name),
        Says::Minus(a) => reads_only(*a, name),
        Says::Plus(a) => reads_only(*a, name),
        Says::Among(x, items) => reads_only(*x, name) && forall|i: int|
            0 <= i < items@.len() ==> reads_only(#[trigger] items@[i], name),
        Says::Chain(first, rest) => reads_only(*first, name) && forall|i: int|
            0 <= i < rest@.len() ==> reads_only((#[trigger] rest@[i]).1, name),
        Says::Name(written) => !written@.contains('.') && written@ == name,
        Says::Field(written) => written@ == name,
        Says::Number(_) => true,
        Says::Text(_) => true,
        Says::AmongMacro(..) => false,
        Says::Macro(_) => false,
        Says::Unread(_, parts) => forall|i: int|
            0 <= i < parts@.len() ==> is_the_read(#[trigger] parts@[i], name),
    }
}

/// It reads no other then.
pub(super) proof fn lemma_reads_only(of: Expr, name: Text, other: Text)
    requires
        reads_only(of, name),
        reads(of, other),
    ensures
        other == name,
    decreases of,
{
    match of.says {
        Says::All(parts) => {
            let i = choose|i: int| 0 <= i < parts@.len() && reads(#[trigger] parts@[i], other);
            lemma_reads_only(parts@[i], name, other);
        },
        Says::Any(parts) => {
            let i = choose|i: int| 0 <= i < parts@.len() && reads(#[trigger] parts@[i], other);
            lemma_reads_only(parts@[i], name, other);
        },
        Says::Call(_, parts) => {
            let i = choose|i: int| 0 <= i < parts@.len() && reads(#[trigger] parts@[i], other);
            lemma_reads_only(parts@[i], name, other);
        },
        Says::Xor(a, b) | Says::Compare(_, _, a, b) | Says::Like(a, b) => {
            if reads(*a, other) {
                lemma_reads_only(*a, name, other);
            } else {
                lemma_reads_only(*b, name, other);
            }
        },
        Says::Not(a) | Says::Minus(a) | Says::Plus(a) => {
            lemma_reads_only(*a, name, other);
        },
        Says::Among(x, items) => {
            if reads(*x, other) {
                lemma_reads_only(*x, name, other);
            } else {
                let i = choose|i: int| 0 <= i < items@.len() && reads(#[trigger] items@[i], other);
                lemma_reads_only(items@[i], name, other);
            }
        },
        Says::Chain(first, rest) => {
            if reads(*first, other) {
                lemma_reads_only(*first, name, other);
            } else {
                let i = choose|i: int|
                    0 <= i < rest@.len() && reads((#[trigger] rest@[i]).1, other);
                lemma_reads_only(rest@[i].1, name, other);
            }
        },
        _ => {},
    }
}

/// Whether this is the one field that an expression reads.
pub(in crate::spl) open spec fn is_the_field(of: Expr, name: Text) -> bool {
    reads(of, name) && reads_only(of, name)
}

/// There is but one.
pub(super) proof fn lemma_the_field(of: Expr, name: Text)
    requires
        is_the_field(of, name),
    ensures
        one_field(of) == Some(name),
{
    assert forall|other: Text| #[trigger] reads(of, other) implies other == name by {
        lemma_reads_only(of, name, other);
    }
}

// ---- Which calls
/// Whether a call goes through the list `name`: `mvfilter` with a condition that reads one
/// field, or `mvmap` over a field.
pub(in crate::spl) open spec fn goes_through(name: Text, args: Seq<Expr>, list: Text) -> bool {
    ||| name == "mvfilter"@ && args.len() == 1 && is_the_field(args[0], list)
    ||| name == "mvmap"@ && args.len() == 2 && named(args[0]) == Some(list)
}

/// Whether a call goes through a list.
pub(in crate::spl) open spec fn is_looked(name: Text, args: Seq<Expr>) -> bool {
    exists|list: Text| goes_through(name, args, list)
}

/// The columns that the body of such a call sees.
pub(in crate::spl) open spec fn inner_layout(cols: Layout, list: Text) -> Layout {
    Layout { elements: Map::<Text, Text>::empty().insert(list, "it"@), ..cols }
}

/// What is asked of a row by such a call: that no other such call is around it, and that the
/// body of `mvmap` gives one value.
pub(in crate::spl) open spec fn looks_alone(
    on: On,
    name: Text,
    args: Seq<Expr>,
    list: Text,
) -> bool {
    &&& on.held == Map::<Text, Value>::empty()
    &&& name == "mvmap"@ ==> !told_known(inner_layout(on.cols, list), args[1]).list
}

/// What is asked for a value of the list.
pub(in crate::spl) open spec fn at_value(on: On, list: Text, x: Value) -> On {
    inside(on, list, as_splunk_has(x))
}

// ---- Inside
/// The place of one value is one that the body is asked of.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_inside_asked(
    me: Lowering,
    inner: Lowering,
    table: Table,
    on: On,
    w: World,
    at: Scope,
    list: Text,
    x: Value,
)
    requires
        asked(me, table, on, w, at),
        on.held == Map::<Text, Value>::empty(),
        inner.elements() == Map::<Text, Text>::empty().insert(list, "it"@),
        inner.whole() == me.whole(),
        inner.speaks_spl() == me.speaks_spl(),
        as_splunk_has(x) == x,
        of_a_list(x),
    ensures
        asked(inner, table, at_value(on, list, x), w, at.element(0, "it"@, x)),
{
    let ins = at_value(on, list, x);
    let here = at.element(0, "it"@, x);
    assert(on.held.len() == 0);
    assert(crate::spl::meaning::values::element_name(on) == "it"@);
    assert(ins.held["it"@] == x);
    assert(here.elements["it"@] == x);
    assert(ins.cols == table.layout(inner.elements()));
    assert(one(x) == x);
    assert forall|name: Text| as_splunk_holds(#[trigger] field(ins, name)) by {
        if name != list {
            assert(field(ins, name) == field(on, name));
        }
    }
    lemma_inside_laid(on, ins);
}

/// The columns hold what they did.
#[verifier::spinoff_prover]
proof fn lemma_inside_laid(on: On, ins: On)
    requires
        laid_out(on),
        ins == (On { cols: ins.cols, held: ins.held, ..on }),
        ins.cols == (Layout { elements: ins.cols.elements, ..on.cols }),
    ensures
        laid_out(ins),
{
    assert forall|at: Text| #[trigger] read(ins, at) == read(on, at) by {}
    assert forall|name: Text| #[trigger] may_have(ins.cols, name) == may_have(on.cols, name) by {}
    assert(is_arrival(ins.cols, "_indextime"@) == is_arrival(on.cols, "_indextime"@));
    assert(laid_out(on));
}

/// What is said of the body is said by the columns it sees, which no type depends on.
proof fn lemma_body_covered(cols: Layout, other: Layout, of: Expr)
    requires
        told_covered(cols, of),
    ensures
        told_covered(other, of),
{
    reveal(told_covered);
}

/// Whether two layouts are of the same columns, and have a name for the same fields.
spec fn same_columns(a: Layout, b: Layout) -> bool {
    &&& b == (Layout { elements: b.elements, ..a })
    &&& a.elements.dom() == b.elements.dom()
}

/// What is known of parts, one after the other.
spec fn parts_known(cols: Layout, parts: Seq<Expr>) -> Seq<Column> {
    Seq::new(
        parts.len(),
        |i: int|
            if 0 <= i < parts.len() {
                known(cols, parts[i])
            } else {
                anything()
            },
    )
}

/// The same of the operands of a chain.
spec fn operands_known(cols: Layout, rest: Seq<(Join, Expr)>) -> Seq<(Join, (Column, Checked))> {
    rest.map_values(|side: (Join, Expr)| (side.0, (known(cols, side.1), checked(side.1).0)))
}

/// What a value is called says nothing of what is known of it.
#[verifier::spinoff_prover]
proof fn lemma_known_alike(a: Layout, b: Layout, of: Expr)
    requires
        same_columns(a, b),
    ensures
        known(a, of) == known(b, of),
    decreases of,
{
    hide(crate::spl::meaning::values::typing::function_column);
    hide(crate::spl::meaning::values::typing::picked);
    hide(crate::spl::meaning::values::typing::either_column);
    hide(crate::spl::meaning::values::typing::join_known);
    hide(chained);
    hide(checked);
    hide(one_field);
    hide(named);
    match of.says {
        Says::Plus(x) => lemma_known_alike(a, b, *x),
        Says::Chain(first, rest) => {
            lemma_known_alike(a, b, *first);
            assert forall|i: int| 0 <= i < rest@.len() implies known(a, (#[trigger] rest@[i]).1)
                == known(b, rest@[i].1) by {
                lemma_known_alike(a, b, rest@[i].1);
            }
            let k = operands_known(b, rest@);
            assert forall|
                x: (Column, Checked),
                s: Seq<(Join, (Column, Checked))>,
                g: spec_fn(Join, (Column, Checked), (Column, Checked)) -> (Column, Checked),
            |
                s.len() == k.len() && (forall|i: int|
                    0 <= i < k.len() ==> #[trigger] s[i] == k[i]) implies #[trigger] chained(
                x,
                s,
                g,
            ) == chained(x, k, g) by {
                assert(s =~= k);
            }
        },
        Says::Call(name, parts) => {
            assert forall|i: int| 0 <= i < parts@.len() implies known(a, #[trigger] parts@[i])
                == known(b, parts@[i]) by {
                lemma_known_alike(a, b, parts@[i]);
            }
            if name@ == "mvmap"@ && parts@.len() == 2 && named(parts@[0]) is Some {
                let list = named(parts@[0])->0;
                assert(inner_layout(a, list) == inner_layout(b, list));
            }
            let k = parts_known(b, parts@);
            assert forall|s: Seq<Column>, t: Seq<Checked>|
                s.len() == k.len() && (forall|i: int|
                    0 <= i < k.len() ==> #[trigger] s[i]
                        == k[i]) implies #[trigger] function_column(name@, s, t, parts@)
                == function_column(name@, k, t, parts@) by {
                assert(s =~= k);
            }
            assert forall|s: Seq<Column>, t: Seq<Checked>, i: int, by: int|
                s.len() == k.len() && (forall|i: int|
                    0 <= i < k.len() ==> #[trigger] s[i] == k[i]) implies #[trigger] picked(
                s,
                t,
                i,
                by,
            ) == picked(k, t, i, by) by {
                assert(s =~= k);
            }
        },
        _ => {},
    }
}

/// What is known of the body of `mvmap`, by any name for the value.
proof fn lemma_body_known(cols: Layout, inside_cols: Layout, list: Text, body: Expr)
    requires
        inside_cols == (Layout { elements: inside_cols.elements, ..cols }),
        exists|called: Text|
            inside_cols.elements == Map::<Text, Text>::empty().insert(list, called),
    ensures
        told_known(inside_cols, body) == told_known(inner_layout(cols, list), body),
{
    reveal(told_known);
    let other = inner_layout(cols, list);
    assert(inside_cols.elements.dom() =~= other.elements.dom());
    lemma_known_alike(inside_cols, other, body);
}

/// The type of such a call.
#[verifier::spinoff_prover]
proof fn lemma_looked_type(of: Expr, name: Text, args: Seq<Expr>)
    requires
        calls_it(of, name, args),
        name == "mvfilter"@ || name == "mvmap"@,
    ensures
        told_type(of) == Checked::Str,
        !told_condition(of),
{
    letters!["isnull" "isnotnull" "isnum" "isint" "isstr" "like" "match" "cidrmatch" "searchmatch"
        "true" "false" "if" "case" "coalesce" "ifnull" "min" "max" "nullif" "split" "mvzip" "null"
        "in" "mvcount" "mvindex" "mvjoin" "mvsort" "mvdedup" "mvfind" "validate"];
    letters!["lower" "upper" "len" "substr" "replace" "trim" "ltrim" "rtrim" "urldecode" "md5" "sha1"
        "sha256" "sha512" "tostring" "strftime" "printf" "mvappend" "mvmap" "mvfilter" "isbool"
        "isdouble" "ismv" "isarray" "isjson" "ismap" "isobject" "isvector" "json_valid"];
    reveal(told_type);
    reveal(told_condition);
}

/// What is known of `mvfilter`: what is known of the field.
#[verifier::spinoff_prover]
proof fn lemma_filter_known(cols: Layout, of: Expr, args: Seq<Expr>, list: Text)
    requires
        calls_it(of, "mvfilter"@, args),
        args.len() == 1,
        one_field(args[0]) == Some(list),
    ensures
        told_known(cols, of) == column(known_of(cols, list).kind, known_of(cols, list).list),
{
    hide(crate::spl::meaning::values::typing::function_column);
    hide(crate::spl::meaning::values::typing::picked);
    hide(one_field);
    letters!["mvfilter" "mvmap"];
    reveal(told_known);
}

/// What is known of `mvmap`.
#[verifier::spinoff_prover]
proof fn lemma_map_known(cols: Layout, of: Expr, args: Seq<Expr>, list: Text)
    requires
        calls_it(of, "mvmap"@, args),
        args.len() == 2,
        named(args[0]) == Some(list),
    ensures
        ({
            let each = told_known(inner_layout(cols, list), args[1]);
            told_known(cols, of) == column(
                if each.kind is Time {
                    Kind::Num
                } else {
                    each.kind
                },
                known_of(cols, list).list || each.list,
            )
        }),
{
    hide(crate::spl::meaning::values::typing::function_column);
    hide(crate::spl::meaning::values::typing::picked);
    hide(one_field);
    letters!["mvfilter" "mvmap"];
    reveal(told_known);
}

// ---- `mvfilter`
/// What `mvfilter` gives of the values of a field.
#[verifier::opaque]
pub(super) open spec fn filtered_to(v: Value, hold: spec_fn(Value) -> bool) -> Value {
    if v is Missing {
        Value::Missing
    } else {
        held_as(listed(v).filter(|x: Value| hold(as_splunk_has(x))))
    }
}

/// Whether the condition holds of a value.
pub(super) open spec fn holds_of(on: On, list: Text, test: Expr) -> spec_fn(Value) -> bool {
    |x: Value| told_truth(inside(on, list, x), test)
}

/// What the meaning says.
#[verifier::spinoff_prover]
proof fn lemma_filter_is(on: On, of: Expr, args: Seq<Expr>, list: Text)
    requires
        calls_it(of, "mvfilter"@, args),
        args.len() == 1,
        one_field(args[0]) == Some(list),
        some(field(on, list)) == !(field(on, list) is Missing),
    ensures
        told_made(on, of) == settled(
            on.cols,
            of,
            Meant { v: filtered_to(field(on, list), holds_of(on, list, args[0])), ty: Ty::Field },
        ),
{
    lemma_looked_is(on, of, "mvfilter"@, args);
    lemma_filter_call(on, of, args, list);
}

/// What a call gives is what is settled of it.
#[verifier::spinoff_prover]
proof fn lemma_looked_is(on: On, of: Expr, name: Text, args: Seq<Expr>)
    requires
        calls_it(of, name, args),
    ensures
        told_made(on, of) == settled(on.cols, of, call_of(on, of)),
{
    hide(crate::spl::meaning::values::macro_name);
    hide(crate::spl::meaning::values::macro_args);
    hide(crate::spl::meaning::values::unread_box);
    hide(crate::spl::meaning::values::read_values);
    hide(crate::spl::meaning::values::boxed);
    hide(crate::spl::meaning::values::name_made);
    hide(crate::spl::meaning::values::operators::compared);
    hide(crate::spl::meaning::values::operators::chained);
    hide(crate::spl::meaning::values::operators::negated);
    hide(crate::spl::meaning::values::operators::among);
    hide(crate::spl::meaning::values::call_made);
    hide(one_field);
    hide(inside);
    hide(settled);
    hide(known);
    hide(checked);
    reveal(told_made);
    assert(meant(on, of) == settled(on.cols, of, call_of(on, of)));
}

/// The condition of `mvfilter`, as the meaning asks it.
pub(super) open spec fn kept_by(on: On, list: Text, test: Expr) -> spec_fn(Value) -> bool {
    |x: Value| holds(meant(inside(on, list, as_splunk_has(x)), test))
}

/// What `mvfilter` gives.
#[verifier::spinoff_prover]
proof fn lemma_filter_gives(on: On, of: Expr, args: Seq<Expr>, list: Text)
    requires
        calls_it(of, "mvfilter"@, args),
        args.len() == 1,
        one_field(args[0]) == Some(list),
    ensures
        call_of(on, of) == (Meant {
            v: gathered(values_of(on, list).filter(kept_by(on, list, args[0]))),
            ty: Ty::Field,
        }),
{
    hide(crate::spl::meaning::values::call_made);
    hide(crate::spl::meaning::values::macro_name);
    hide(crate::spl::meaning::values::macro_args);
    hide(crate::spl::meaning::values::unread_box);
    hide(crate::spl::meaning::values::read_values);
    hide(crate::spl::meaning::values::boxed);
    hide(crate::spl::meaning::values::name_made);
    hide(crate::spl::meaning::values::operators::compared);
    hide(crate::spl::meaning::values::operators::chained);
    hide(crate::spl::meaning::values::operators::negated);
    hide(crate::spl::meaning::values::operators::among);
    hide(settled);
    hide(known);
    hide(checked);
    hide(one_field);
    hide(inside);
    hide(field);
    hide(values_of);
    hide(gathered);
    hide(holds);
    if let Says::Call(name, parts) = of.says {
        assert(name@ == "mvfilter"@ && parts@.len() == 1 && parts@[0] == args[0]);
        let f = kept_by(on, list, args[0]);
        let all = values_of(on, list);
        assert forall|g: spec_fn(Value) -> bool|
            (forall|x: Value| #[trigger] g(x) == f(x)) implies #[trigger] all.filter(g)
            == all.filter(f) by {
            assert(g =~= f);
        }
    }
}

/// The same by what is told of the condition.
#[verifier::spinoff_prover]
proof fn lemma_filter_call(on: On, of: Expr, args: Seq<Expr>, list: Text)
    requires
        calls_it(of, "mvfilter"@, args),
        args.len() == 1,
        one_field(args[0]) == Some(list),
        some(field(on, list)) == !(field(on, list) is Missing),
    ensures
        call_of(on, of) == (Meant {
            v: filtered_to(field(on, list), holds_of(on, list, args[0])),
            ty: Ty::Field,
        }),
{
    hide(call_of);
    hide(meant);
    hide(one_field);
    hide(inside);
    hide(field);
    reveal(filtered_to);
    lemma_filter_gives(on, of, args, list);
    let hold = holds_of(on, list, args[0]);
    let g = |x: Value| hold(as_splunk_has(x));
    let f = kept_by(on, list, args[0]);
    assert forall|x: Value| #[trigger] f(x) == g(x) by {
        reveal(told_truth);
    }
    assert(f =~= g);
    assert(Seq::<Value>::empty().filter(g) =~= Seq::<Value>::empty()) by {
        reveal(Seq::filter);
    }
}

/// The values that are left are some of them.
proof fn lemma_some_left(all: Seq<Value>, f: spec_fn(Value) -> bool)
    ensures
        all.filter(f).len() <= all.len(),
        forall|i: int| 0 <= i < all.filter(f).len() ==> all.contains(#[trigger] all.filter(f)[i]),
    decreases all.len(),
{
    reveal(Seq::filter);
    if all.len() > 0 {
        let before = all.drop_last();
        lemma_some_left(before, f);
        assert forall|i: int| 0 <= i < all.filter(f).len() implies all.contains(
            #[trigger] all.filter(f)[i],
        ) by {
            if i < before.filter(f).len() {
                assert(before.contains(before.filter(f)[i]));
                let k = choose|k: int| 0 <= k < before.len() && before[k] == before.filter(f)[i];
                assert(all[k] == before[k]);
            } else {
                assert(all[all.len() - 1] == all.filter(f)[i]);
            }
        }
    }
}

/// What the terms are worth, by what they are made of: a list as Splunk has it, or the one
/// value where something is left.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_filter_worth(
    x: Val,
    w: World,
    at: Scope,
    a: Meant,
    hold: spec_fn(Value) -> bool,
)
    requires
        told_val(x, w, at, a),
    ensures
        is_flat(kept_of(side(a), hold)),
        x.list && !(x.kind is Time) ==> shaped(kept_of(side(a), hold)) == filtered_to(a.v, hold),
        !x.list || x.kind is Time ==> filtered_to(a.v, hold) == if there(kept_of(side(a), hold)) {
            a.v
        } else {
            Value::Missing
        },
        a.ty is Field ==> told_like(x, Meant { v: filtered_to(a.v, hold), ty: Ty::Field }),
{
    reveal(filtered_to);
    lemma_side(x, w, at, a);
    lemma_values(x, w, at, a);
    let g = |x: Value| hold(as_splunk_has(x));
    let all = listed(side(a));
    lemma_some_left(all, hold);
    lemma_some_left(listed(a.v), g);
    if let Value::List(items) = a.v {
        assert forall|i: int| 0 <= i < items.len() implies #[trigger] as_splunk_has(items[i])
            == items[i] by {
            assert(of_a_list(items[i]));
        }
        lemma_same_filter(items, hold, g);
        let left = items.filter(g);
        assert forall|i: int| 0 <= i < left.len() implies of_a_list(#[trigger] left[i]) && is_of(
            x.kind,
            left[i],
        ) by {
            let k = choose|k: int| 0 <= k < items.len() && items[k] == left[i];
            assert(is_of(x.kind, listed(a.v)[k]));
        }
        if left.len() == 1 {
            assert(of_a_list(left[0]));
        }
    } else if !(a.v is Missing) {
        reveal_with_fuel(Seq::filter, 2);
        assert(seq![a.v].drop_last() =~= Seq::<Value>::empty());
        assert(seq![side(a)].drop_last() =~= Seq::<Value>::empty());
        assert(all == seq![side(a)]);
        if hold(side(a)) {
            assert(all.filter(hold) =~= seq![side(a)]);
            assert(listed(a.v).filter(g) =~= seq![a.v]);
        } else {
            assert(all.filter(hold) =~= Seq::<Value>::empty());
            assert(listed(a.v).filter(g) =~= Seq::<Value>::empty());
        }
    }
}

/// Two that agree on the values keep the same.
proof fn lemma_same_filter(all: Seq<Value>, f: spec_fn(Value) -> bool, g: spec_fn(Value) -> bool)
    requires
        forall|i: int| 0 <= i < all.len() ==> f(#[trigger] all[i]) == g(all[i]),
    ensures
        all.filter(f) == all.filter(g),
    decreases all.len(),
{
    reveal(Seq::filter);
    if all.len() > 0 {
        let before = all.drop_last();
        assert forall|i: int| 0 <= i < before.len() implies f(#[trigger] before[i]) == g(
            before[i],
        ) by {
            assert(before[i] == all[i]);
        }
        lemma_same_filter(before, f, g);
        assert(f(all[all.len() - 1]) == g(all[all.len() - 1]));
    }
}

/// [`told_val`] but for what the term is worth.
pub(super) open spec fn told_like(x: Val, a: Meant) -> bool {
    &&& super::has(x.types, a.ty) || (a.v is Missing && !(a.ty is Bool))
    &&& super::held_by(x.kind, x.list, a.v)
    &&& typed(a)
    &&& a.ty is Str && !(a.v is Missing) ==> x.kind is Str || x.kind is Text
}

/// The values of a field are those that its term is looked into for.
proof fn lemma_value_places(value: Val, on: On, w: World, at: Scope, list: Text)
    requires
        told_val(value, w, at, Meant { v: field(on, list), ty: Ty::Field }),
    ensures
        !(field(on, list) is Missing) ==> {
            let a = Meant { v: field(on, list), ty: Ty::Field };
            &&& values_of(on, list).len() == listed(side(a)).len()
            &&& forall|i: int|
                0 <= i < listed(side(a)).len() ==> as_splunk_has(#[trigger] values_of(on, list)[i])
                    == listed(side(a))[i]
        },
{
    let a = Meant { v: field(on, list), ty: Ty::Field };
    if !(a.v is Missing) {
        lemma_somewhere(value, w, at, a);
        assert forall|i: int| 0 <= i < listed(side(a)).len() implies as_splunk_has(
            #[trigger] values_of(on, list)[i],
        ) == listed(side(a))[i] by {
            lemma_one_value(value, w, at, a, i);
        }
    }
}

/// The condition holds of each value as the meaning says.
#[verifier::spinoff_prover]
proof fn lemma_looked_at(
    me: Lowering,
    inner: Lowering,
    table: Table,
    on: On,
    w: World,
    at: Scope,
    list: Text,
    value: Val,
    body: Expr,
    test: Predicate,
)
    requires
        asked(me, table, on, w, at),
        on.held == Map::<Text, Value>::empty(),
        inner.elements() == Map::<Text, Text>::empty().insert(list, "it"@),
        inner.whole() == me.whole(),
        inner.speaks_spl() == me.speaks_spl(),
        told_val(value, w, at, Meant { v: field(on, list), ty: Ty::Field }),
        told_covered(table.layout(inner.elements()), body),
        forall|i: int|
            0 <= i < values_of(on, list).len() ==> told_reach(
                at_value(on, list, #[trigger] values_of(on, list)[i]),
                body,
            ),
        super::test_said(inner, table, body, test),
    ensures
        looked_at(
            w,
            value,
            test,
            at,
            Meant { v: field(on, list), ty: Ty::Field },
            holds_of(on, list, body),
        ),
{
    hide(crate::spl::meaning::seconds_of);
    hide(told_val);
    hide(field);
    hide(values_of);
    let a = Meant { v: field(on, list), ty: Ty::Field };
    lemma_value_places(value, on, w, at, list);
    assert forall|i: int| 0 <= i < listed(side(a)).len() && !(a.v is Missing) implies true_when(
        w,
        test,
        at.element(0, "it"@, #[trigger] listed(side(a))[i]),
        told_truth(inside(on, list, listed(side(a))[i]), body),
    ) by {
        let x = listed(side(a))[i];
        lemma_one_value(value, w, at, a, i);
        lemma_inside_asked(me, inner, table, on, w, at, list, x);
        assert(at_value(on, list, values_of(on, list)[i]) == inside(on, list, x));
        assert(at_value(on, list, x) == inside(on, list, x));
        assert(told_reach(inside(on, list, x), body));
    }
    reveal(looked_at);
}

/// What the term of `mvfilter` is worth is what the meaning says.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_filter_said(
    me: Lowering,
    inner: Lowering,
    table: Table,
    of: Expr,
    args: Seq<Expr>,
    list: Text,
    value: Val,
    test: Predicate,
    r: Val,
)
    requires
        calls_it(of, "mvfilter"@, args),
        args.len() == 1,
        is_the_field(args[0], list),
        inner.whole() == me.whole(),
        inner.speaks_spl() == me.speaks_spl(),
        me.elements() == Map::<Text, Text>::empty() ==> inner.elements() == Map::<
            Text,
            Text,
        >::empty().insert(list, "it"@),
        value.types.field,
        value.whole_of is None,
        plainly(value.term.formal()),
        value.kind == known_of(table.layout(me.elements()), list).kind,
        value.list == known_of(table.layout(me.elements()), list).list,
        forall|on: On, w: World, at: Scope| #[trigger]
            me.fits(table, on, w, at) ==> worth(w, value.term, at, field(on, list)),
        super::test_said(inner, table, args[0], test),
        r.kind == value.kind && r.list == value.list && r.types == value.types,
        r.whole_of is None,
        r.check.says() == Checked::Str,
        plainly(r.term.formal()),
        me.elements() == Map::<Text, Text>::empty() ==> forall|
            w: World,
            at: Scope,
            a: Meant,
            hold: spec_fn(Value) -> bool,
        | #[trigger]
            looked_at(w, value, test, at, a, hold) ==> worth(w, r.term, at, filtered_to(a.v, hold)),
    ensures
        made_said(me, table, of, Made::Value(r)),
{
    hide(crate::spl::meaning::seconds_of);
    hide(super::called_said::is_proved_call);
    hide(goes_through);
    hide(told_val);
    hide(settled);
    hide(is_the_field);
    hide(one_field);
    hide(field);
    let cols = table.layout(me.elements());
    lemma_the_field(args[0], list);
    lemma_looked_type(of, "mvfilter"@, args);
    lemma_filter_known(cols, of, args, list);
    if told_covered(cols, of) {
        lemma_argument_taken(cols, of, "mvfilter"@, args, 0);
        lemma_body_covered(cols, table.layout(inner.elements()), args[0]);
        assert forall|on: On, w: World, at: Scope| #[trigger]
            asked(me, table, on, w, at) && told_reach(on, of) implies told_val(
            r,
            w,
            at,
            told_made(on, of),
        ) && !(told_made(on, of).ty is Bool) by {
            assert(goes_through("mvfilter"@, args, list)) by {
                reveal(goes_through);
            }
            lemma_reach_looked(on, of, list);
            lemma_no_elements(me, table, on, w, at);
            let a = Meant { v: field(on, list), ty: Ty::Field };
            lemma_field_told(me, table, on, w, at, list, value);
            assert(told_val(value, w, at, a));
            let hold = holds_of(on, list, args[0]);
            assert(some(field(on, list)) == !(field(on, list) is Missing)) by {
                if !(a.v is Missing) {
                    lemma_somewhere(value, w, at, a);
                }
            }
            lemma_looked_at(me, inner, table, on, w, at, list, value, args[0], test);
            let made = Meant { v: filtered_to(a.v, hold), ty: Ty::Field };
            lemma_filter_worth(value, w, at, a, hold);
            lemma_filter_is(on, of, args, list);
            assert(told_val(r, w, at, made)) by {
                reveal(told_val);
            }
            assert(known(on.cols, of).kind == r.kind) by {
                reveal(told_known);
            }
            lemma_as_given(r, w, at, made);
            lemma_settled_as(on.cols, of, made, r.kind, r.list);
        }
    }
}

/// Where no value is looked at, no name stands for one.
proof fn lemma_no_elements(me: Lowering, table: Table, on: On, w: World, at: Scope)
    requires
        asked(me, table, on, w, at),
        on.held == Map::<Text, Value>::empty(),
    ensures
        me.elements() == Map::<Text, Text>::empty(),
{
    assert forall|name: Text| !me.elements().contains_key(name) by {
        if me.elements().contains_key(name) {
            assert(on.cols.elements.contains_key(name));
            assert(on.held.contains_key(on.cols.elements[name]));
        }
    }
    assert(me.elements() =~= Map::<Text, Text>::empty());
}

/// Whether a term is worth what a field holds, and a condition holds as `hold` says of each of
/// its values.
#[verifier::opaque]
pub(super) open spec fn looked_at(
    w: World,
    x: Val,
    test: Predicate,
    at: Scope,
    a: Meant,
    hold: spec_fn(Value) -> bool,
) -> bool {
    &&& told_val(x, w, at, a)
    &&& a.ty is Field
    &&& forall|i: int|
        0 <= i < listed(side(a)).len() && !(a.v is Missing) ==> true_when(
            w,
            test,
            at.element(0, "it"@, #[trigger] listed(side(a))[i]),
            hold(listed(side(a))[i]),
        )
}

/// One of the values of a field, as Splunk has it.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_one_value(x: Val, w: World, at: Scope, a: Meant, i: int)
    requires
        told_val(x, w, at, a),
        !(a.v is Missing),
        0 <= i < listed(side(a)).len(),
    ensures
        of_a_list(listed(side(a))[i]),
        as_splunk_has(listed(side(a))[i]) == listed(side(a))[i],
        listed(a.v).len() == listed(side(a)).len(),
        as_splunk_has(listed(a.v)[i]) == listed(side(a))[i],
        some(a.v),
{
    lemma_side(x, w, at, a);
    lemma_values(x, w, at, a);
    if let Value::List(items) = a.v {
        assert(of_a_list(items[i]));
    } else {
        assert(listed(side(a)) == seq![side(a)]);
    }
}

/// What a column holds is what is known of it.
pub(super) proof fn lemma_as_given(r: Val, w: World, at: Scope, a: Meant)
    requires
        told_val(r, w, at, a),
    ensures
        given_as(r.kind, a) == a,
        can_hold(column(r.kind, r.list), given_as(r.kind, a).v),
{
    if !(r.kind is Time) {
        if let Value::List(all) = a.v {
            assert forall|i: int| 0 <= i < all.len() implies as_splunk_has(#[trigger] all[i])
                == all[i] by {
                assert(of_a_list(all[i]));
            }
            assert(all.map_values(|v: Value| as_splunk_has(v)) =~= all);
        } else if !(a.v is Missing) {
            assert(is_of(r.kind, listed(a.v)[0]));
        }
    }
}

// ---- `mvmap`
/// What the body gives of a value.
pub(super) open spec fn made_at(on: On, list: Text, body: Expr) -> spec_fn(Value) -> Meant {
    |x: Value| told_made(inside(on, list, x), body)
}

/// What the body gives of each value of a field, as Splunk has it.
pub(super) open spec fn each_made(v: Value, f: spec_fn(Value) -> Meant) -> Seq<Value> {
    listed(v).map_values(|x: Value| side(f(as_splunk_has(x))))
}

/// What `mvmap` gives of the values of a field.
#[verifier::opaque]
pub(super) open spec fn mapped_to(v: Value, f: spec_fn(Value) -> Meant) -> Value {
    if v is Missing {
        Value::Missing
    } else {
        held_as(present(each_made(v, f)))
    }
}

/// Whether a term is worth what a field holds, and the body what `f` says of each of its
/// values.
#[verifier::opaque]
pub(super) open spec fn looked_on(
    w: World,
    x: Val,
    each: Val,
    at: Scope,
    a: Meant,
    f: spec_fn(Value) -> Meant,
) -> bool {
    &&& told_val(x, w, at, a)
    &&& a.ty is Field
    &&& forall|i: int|
        0 <= i < listed(side(a)).len() && !(a.v is Missing) ==> told_val(
            each,
            w,
            at.element(0, "it"@, #[trigger] listed(side(a))[i]),
            f(listed(side(a))[i]),
        )
}

/// What `mvmap` gives.
#[verifier::spinoff_prover]
proof fn lemma_map_gives(on: On, of: Expr, args: Seq<Expr>, list: Text)
    requires
        calls_it(of, "mvmap"@, args),
        args.len() == 2,
        named(args[0]) == Some(list),
    ensures
        ({
            let answers = mapped(on, of, list);
            &&& call_of(on, of) == (Meant {
                v: gathered(flattened(answers)),
                ty: first_type(answers),
            })
            &&& answers.len() == values_of(on, list).len()
            &&& forall|i: int|
                0 <= i < answers.len() ==> #[trigger] answers[i] == meant(
                    inside(on, list, as_splunk_has(values_of(on, list)[i])),
                    args[1],
                )
        }),
{
    hide(crate::spl::meaning::values::call_made);
    hide(crate::spl::meaning::values::macro_name);
    hide(crate::spl::meaning::values::macro_args);
    hide(crate::spl::meaning::values::unread_box);
    hide(crate::spl::meaning::values::read_values);
    hide(crate::spl::meaning::values::boxed);
    hide(crate::spl::meaning::values::name_made);
    hide(crate::spl::meaning::values::operators::compared);
    hide(crate::spl::meaning::values::operators::chained);
    hide(crate::spl::meaning::values::operators::negated);
    hide(crate::spl::meaning::values::operators::among);
    hide(settled);
    hide(known);
    hide(checked);
    hide(one_field);
    hide(named);
    hide(inside);
    hide(field);
    hide(values_of);
    hide(gathered);
    hide(flattened);
    hide(first_type);
    hide(holds);
    letters!["mvfilter" "mvmap"];
}

/// Answers of one value each, put together, are those that are there.
proof fn lemma_flat(answers: Seq<Meant>, own: Seq<Value>)
    requires
        answers.len() == own.len(),
        forall|i: int|
            0 <= i < own.len() ==> !((#[trigger] answers[i]).v is List) && own[i] == as_splunk_has(
                answers[i].v,
            ) && (own[i] is Missing <==> answers[i].v is Missing),
    ensures
        flattened(answers) == present(own),
    decreases own.len(),
{
    reveal(Seq::filter);
    if own.len() == 0 {
        assert(present(own) =~= Seq::<Value>::empty());
    } else {
        let (before, had) = (answers.drop_last(), own.drop_last());
        assert forall|i: int| 0 <= i < had.len() implies !((#[trigger] before[i]).v is List)
            && had[i] == as_splunk_has(before[i].v) && (had[i] is Missing
            <==> before[i].v is Missing) by {
            assert(before[i] == answers[i]);
            assert(had[i] == own[i]);
        }
        lemma_flat(before, had);
        let last = answers[own.len() - 1].v;
        assert(answers.last().v == last);
        if some(last) {
            assert(listed(last) == seq![last]);
            assert(listed(last).map_values(|v: Value| as_splunk_has(v)) =~= seq![own.last()]);
            assert(present(own) =~= present(had) + seq![own.last()]);
        } else {
            assert(present(own) =~= present(had) + Seq::<Value>::empty());
        }
    }
}

/// The type is that of the first that is there, which is the first of those left.
proof fn lemma_first_type(answers: Seq<Meant>, own: Seq<Value>) -> (k: int)
    requires
        answers.len() == own.len(),
        forall|i: int|
            0 <= i < own.len() ==> !((#[trigger] answers[i]).v is List) && (own[i] is Missing
                <==> answers[i].v is Missing),
    ensures
        present(own).len() == 0 ==> first_type(answers) is Str,
        present(own).len() > 0 ==> 0 <= k < own.len() && !(own[k] is Missing) && present(own)[0]
            == own[k] && first_type(answers) == answers[k].ty,
    decreases own.len(),
{
    let is_value = |v: Value| !(v is Missing);
    if own.len() == 0 {
        assert(present(own).len() == 0) by {
            reveal(Seq::filter);
        }
        0
    } else {
        let rest = own.skip(1);
        assert(own =~= seq![own[0]] + rest);
        Seq::filter_distributes_over_add(seq![own[0]], rest, is_value);
        assert(seq![own[0]].filter(is_value) =~= if is_value(own[0]) {
            seq![own[0]]
        } else {
            Seq::empty()
        }) by {
            reveal_with_fuel(Seq::filter, 2);
            assert(seq![own[0]].drop_last() =~= Seq::<Value>::empty());
        }
        assert(answers[0] == answers[0]);
        if is_value(own[0]) {
            assert(some(answers[0].v));
            assert(present(own)[0] == own[0]);
            0
        } else {
            let after = answers.skip(1);
            assert forall|i: int| 0 <= i < rest.len() implies !((#[trigger] after[i]).v is List)
                && (rest[i] is Missing <==> after[i].v is Missing) by {
                assert(after[i] == answers[i + 1]);
            }
            let k = lemma_first_type(after, rest);
            assert(present(own) =~= present(rest));
            k + 1
        }
    }
}

/// What the meaning says, by what is told of the body.
#[verifier::spinoff_prover]
proof fn lemma_map_call(
    on: On,
    of: Expr,
    args: Seq<Expr>,
    list: Text,
    x: Val,
    each: Val,
    w: World,
    at: Scope,
)
    requires
        calls_it(of, "mvmap"@, args),
        args.len() == 2,
        named(args[0]) == Some(list),
        looked_on(
            w,
            x,
            each,
            at,
            Meant { v: field(on, list), ty: Ty::Field },
            made_at(on, list, args[1]),
        ),
        !each.list,
    ensures
        ({
            let f = made_at(on, list, args[1]);
            let made = call_of(on, of);
            let own = each_made(field(on, list), f);
            &&& made.v == mapped_to(field(on, list), f)
            &&& field(on, list) is Missing ==> made.ty is Str
            &&& !(field(on, list) is Missing) && present(own).len() == 0 ==> made.ty is Str
            &&& !(field(on, list) is Missing) && present(own).len() > 0 ==> exists|k: int|
                0 <= k < own.len() && !(own[k] is Missing) && present(own)[0] == own[k] && made.ty
                    == (#[trigger] f(
                    listed(side(Meant { v: field(on, list), ty: Ty::Field }))[k],
                )).ty
        }),
{
    hide(call_of);
    hide(meant);
    hide(mapped);
    hide(named);
    hide(inside);
    hide(field);
    hide(told_val);
    reveal(mapped_to);
    reveal(looked_on);
    let a = Meant { v: field(on, list), ty: Ty::Field };
    let f = made_at(on, list, args[1]);
    let answers = mapped(on, of, list);
    lemma_map_gives(on, of, args, list);
    lemma_values(x, w, at, a);
    lemma_side(x, w, at, a);
    if a.v is Missing {
        assert(answers =~= Seq::<Meant>::empty());
    } else {
        let own = each_made(a.v, f);
        lemma_side(x, w, at, a);
        lemma_somewhere(x, w, at, a);
        assert forall|i: int| 0 <= i < own.len() implies !((#[trigger] answers[i]).v is List)
            && own[i] == as_splunk_has(answers[i].v) && (own[i] is Missing
            <==> answers[i].v is Missing) && answers[i] == f(listed(side(a))[i]) by {
            lemma_one_value(x, w, at, a, i);
            let y = listed(side(a))[i];
            let here = at.element(0, "it"@, y);
            assert(told_val(each, w, here, f(y)));
            lemma_side(each, w, here, f(y));
            lemma_values(each, w, here, f(y));
            assert(f(y) == meant(inside(on, list, y), args[1])) by {
                reveal(told_made);
            }
        }
        lemma_flat(answers, own);
        let k = lemma_first_type(answers, own);
        if present(own).len() > 0 {
            assert(answers[k] == f(listed(side(a))[k]));
        }
    }
}

/// A field that holds something has values.
proof fn lemma_somewhere(x: Val, w: World, at: Scope, a: Meant)
    requires
        told_val(x, w, at, a),
        !(a.v is Missing),
    ensures
        some(a.v),
        listed(a.v).len() == listed(side(a)).len(),
{
    lemma_side(x, w, at, a);
    lemma_values(x, w, at, a);
    if !(a.v is List) {
        assert(listed(side(a)) == seq![side(a)]);
    }
}

/// The list that the module makes is, as Splunk has it, what `mvmap` gives.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_mapped_to(
    x: Val,
    each: Val,
    w: World,
    at: Scope,
    a: Meant,
    f: spec_fn(Value) -> Meant,
)
    requires
        looked_on(w, x, each, at, a, f),
        !each.list,
    ensures
        ({
            let made = over_each(side(a), |y: Value| side(f(y)));
            is_flat(made) && shaped(made) == mapped_to(a.v, f)
        }),
{
    reveal(mapped_to);
    reveal(looked_on);
    lemma_side(x, w, at, a);
    if !(a.v is Missing) {
        let own = each_made(a.v, f);
        let g = |y: Value| side(f(y));
        lemma_somewhere(x, w, at, a);
        lemma_some_left(own, |v: Value| !(v is Missing));
        assert forall|i: int| 0 <= i < own.len() implies own[i] == #[trigger] g(listed(side(a))[i])
            && !(own[i] is List) by {
            lemma_one_value(x, w, at, a, i);
            let y = listed(side(a))[i];
            let here = at.element(0, "it"@, y);
            assert(told_val(each, w, here, f(y)));
            lemma_side(each, w, here, f(y));
            lemma_values(each, w, here, f(y));
        }
        assert(own =~= listed(side(a)).map_values(g)) by {
            assert forall|i: int| 0 <= i < own.len() implies #[trigger] own[i] == listed(
                side(a),
            ).map_values(g)[i] by {
                assert(own[i] == g(listed(side(a))[i]));
            }
        }
        let left = present(own);
        assert forall|i: int| 0 <= i < left.len() implies !(#[trigger] left[i] is List) && !(
        left[i] is Missing) by {
            let k = choose|k: int| 0 <= k < own.len() && own[k] == left[i];
            assert(own[k] == g(listed(side(a))[k]));
            own.lemma_filter_pred(|v: Value| !(v is Missing), i);
        }
    }
}

/// What is told of the term of `mvmap`.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_map_told(
    x: Val,
    each: Val,
    r: Val,
    w: World,
    at: Scope,
    a: Meant,
    f: spec_fn(Value) -> Meant,
    made: Meant,
)
    requires
        looked_on(w, x, each, at, a, f),
        !each.list,
        r.kind == if each.kind is Time {
            Kind::Num
        } else {
            each.kind
        },
        r.list == x.list,
        r.types == each.types,
        made.v == mapped_to(a.v, f),
        ({
            let own = each_made(a.v, f);
            &&& a.v is Missing || present(own).len() == 0 ==> made.ty is Str
            &&& !(a.v is Missing) && present(own).len() > 0 ==> exists|k: int|
                0 <= k < own.len() && !(own[k] is Missing) && present(own)[0] == own[k] && made.ty
                    == (#[trigger] f(listed(side(a))[k])).ty
        }),
    ensures
        told_like(r, made),
{
    reveal(mapped_to);
    reveal(looked_on);
    lemma_values(x, w, at, a);
    if !(a.v is Missing) {
        let own = each_made(a.v, f);
        let left = present(own);
        lemma_somewhere(x, w, at, a);
        lemma_some_left(own, |v: Value| !(v is Missing));
        assert forall|i: int| 0 <= i < own.len() && !(own[i] is Missing) implies of_a_list(
            #[trigger] own[i],
        ) && is_of(r.kind, own[i]) && own[i] == side(f(listed(side(a))[i])) by {
            lemma_one_value(x, w, at, a, i);
            let y = listed(side(a))[i];
            lemma_one_answer(each, w, at.element(0, "it"@, y), f(y));
        }
        assert forall|i: int| 0 <= i < left.len() implies of_a_list(#[trigger] left[i]) && is_of(
            r.kind,
            left[i],
        ) by {
            let k = choose|k: int| 0 <= k < own.len() && own[k] == left[i];
            assert(!(left[i] is Missing)) by {
                own.lemma_filter_pred(|v: Value| !(v is Missing), i);
            }
            assert(of_a_list(own[k]));
        }
        if left.len() > 0 {
            let k = choose|k: int|
                0 <= k < own.len() && !(own[k] is Missing) && left[0] == own[k] && made.ty == (
                #[trigger] f(listed(side(a))[k])).ty;
            let y = listed(side(a))[k];
            assert(of_a_list(own[k]));
            lemma_one_answer(each, w, at.element(0, "it"@, y), f(y));
            if left.len() == 1 {
                assert(one(left[0]) == left[0]);
                assert(listed(left[0]) == seq![left[0]]);
            }
        }
    }
}

/// One answer of the body, as Splunk has it.
#[verifier::spinoff_prover]
proof fn lemma_one_answer(each: Val, w: World, at: Scope, a: Meant)
    requires
        told_val(each, w, at, a),
        !each.list,
        !(a.v is Missing),
    ensures
        of_a_list(side(a)),
        is_of(
            if each.kind is Time {
                Kind::Num
            } else {
                each.kind
            },
            side(a),
        ),
        super::has(each.types, a.ty),
        typed(Meant { v: side(a), ty: a.ty }),
        a.ty is Str ==> each.kind is Str || each.kind is Text,
{
    lemma_side(each, w, at, a);
    lemma_values(each, w, at, a);
    assert(is_of(each.kind, listed(a.v)[0]));
}

/// The body gives of each value what the meaning says.
#[verifier::spinoff_prover]
proof fn lemma_looked_on(
    me: Lowering,
    inner: Lowering,
    table: Table,
    on: On,
    w: World,
    at: Scope,
    list: Text,
    value: Val,
    body: Expr,
    each: Val,
)
    requires
        asked(me, table, on, w, at),
        on.held == Map::<Text, Value>::empty(),
        inner.elements() == Map::<Text, Text>::empty().insert(list, "it"@),
        inner.whole() == me.whole(),
        inner.speaks_spl() == me.speaks_spl(),
        told_val(value, w, at, Meant { v: field(on, list), ty: Ty::Field }),
        told_covered(table.layout(inner.elements()), body),
        forall|i: int|
            0 <= i < values_of(on, list).len() ==> told_reach(
                at_value(on, list, #[trigger] values_of(on, list)[i]),
                body,
            ),
        value_said(inner, table, body, each),
    ensures
        looked_on(
            w,
            value,
            each,
            at,
            Meant { v: field(on, list), ty: Ty::Field },
            made_at(on, list, body),
        ),
{
    hide(crate::spl::meaning::seconds_of);
    hide(told_val);
    hide(field);
    hide(values_of);
    let a = Meant { v: field(on, list), ty: Ty::Field };
    lemma_value_places(value, on, w, at, list);
    assert forall|i: int| 0 <= i < listed(side(a)).len() && !(a.v is Missing) implies told_val(
        each,
        w,
        at.element(0, "it"@, #[trigger] listed(side(a))[i]),
        told_made(inside(on, list, listed(side(a))[i]), body),
    ) by {
        let x = listed(side(a))[i];
        lemma_one_value(value, w, at, a, i);
        lemma_inside_asked(me, inner, table, on, w, at, list, x);
        assert(at_value(on, list, values_of(on, list)[i]) == inside(on, list, x));
        assert(at_value(on, list, x) == inside(on, list, x));
        assert(told_reach(inside(on, list, x), body));
    }
    reveal(looked_on);
}

/// What the term of `mvmap` is worth is what the meaning says.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_map_said(
    me: Lowering,
    inner: Lowering,
    table: Table,
    of: Expr,
    args: Seq<Expr>,
    list: Text,
    called: Text,
    value: Val,
    each: Val,
    r: Val,
)
    requires
        calls_it(of, "mvmap"@, args),
        args.len() == 2,
        named(args[0]) == Some(list),
        inner.whole() == me.whole(),
        inner.speaks_spl() == me.speaks_spl(),
        inner.elements() == Map::<Text, Text>::empty().insert(list, called),
        me.elements() == Map::<Text, Text>::empty() ==> called == "it"@,
        value.types.field,
        value.whole_of is None,
        plainly(value.term.formal()),
        value.kind == known_of(table.layout(me.elements()), list).kind,
        value.list == known_of(table.layout(me.elements()), list).list,
        forall|on: On, w: World, at: Scope| #[trigger]
            me.fits(table, on, w, at) ==> worth(w, value.term, at, field(on, list)),
        value_said(inner, table, args[1], each),
        r.kind == if each.kind is Time {
            Kind::Num
        } else {
            each.kind
        },
        r.list == (value.list || each.list) && r.types == each.types,
        r.whole_of is None,
        r.check.says() == Checked::Str,
        !each.list ==> plainly(r.term.formal()),
        me.elements() == Map::<Text, Text>::empty() && !each.list ==> forall|
            w: World,
            at: Scope,
            a: Meant,
            f: spec_fn(Value) -> Meant,
        | #[trigger]
            looked_on(w, value, each, at, a, f) ==> worth(w, r.term, at, mapped_to(a.v, f)),
    ensures
        made_said(me, table, of, Made::Value(r)),
{
    hide(crate::spl::meaning::seconds_of);
    hide(super::called_said::is_proved_call);
    hide(goes_through);
    hide(told_val);
    hide(settled);
    hide(each_made);
    hide(field);
    hide(call_of);
    let cols = table.layout(me.elements());
    let inside_cols = table.layout(inner.elements());
    if told_covered(cols, of) {
        lemma_looked_type(of, "mvmap"@, args);
        lemma_map_known(cols, of, args, list);
        lemma_argument_taken(cols, of, "mvmap"@, args, 1);
        lemma_body_covered(cols, inside_cols, args[1]);
        lemma_body_known(cols, inside_cols, list, args[1]);
        assert forall|on: On, w: World, at: Scope| #[trigger]
            asked(me, table, on, w, at) && told_reach(on, of) implies told_val(
            r,
            w,
            at,
            told_made(on, of),
        ) && !(told_made(on, of).ty is Bool) by {
            assert(goes_through("mvmap"@, args, list)) by {
                reveal(goes_through);
            }
            lemma_reach_looked(on, of, list);
            lemma_no_elements(me, table, on, w, at);
            assert(told_known(inner_layout(on.cols, list), args[1]).list == each.list);
            assert(!each.list);
            let a = Meant { v: field(on, list), ty: Ty::Field };
            lemma_field_told(me, table, on, w, at, list, value);
            assert(told_val(value, w, at, a));
            let f = made_at(on, list, args[1]);
            lemma_looked_on(me, inner, table, on, w, at, list, value, args[1], each);
            lemma_map_call(on, of, args, list, value, each, w, at);
            let made = call_of(on, of);
            lemma_map_told(value, each, r, w, at, a, f, made);
            lemma_looked_is(on, of, "mvmap"@, args);
            assert(told_val(r, w, at, made)) by {
                reveal(told_val);
            }
            assert(known(on.cols, of).kind == r.kind) by {
                reveal(told_known);
            }
            lemma_as_given(r, w, at, made);
            lemma_settled_as(on.cols, of, made, r.kind, r.list);
        }
    }
}

// ---- The terms
/// What a body gives of each value, as a module has it.
#[verifier::opaque]
pub(super) open spec fn answers_of(a: Meant, f: spec_fn(Value) -> Meant) -> Value {
    over_each(side(a), |y: Value| side(f(y)))
}

/// What the term of `mvfilter` is worth.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_filter_term(
    x: Val,
    given: Term,
    kept: Term,
    test: Predicate,
    r: Term,
    w: World,
    at: Scope,
    a: Meant,
    hold: spec_fn(Value) -> bool,
)
    requires
        looked_at(w, x, test, at, a, hold),
        is_filtered(kept, given, "it"@, test),
        forall|v: Value| #[trigger]
            worth(w, x.term, at, v) ==> worth(w, given, at, super::as_tested(x.kind, v)),
        x.list && !(x.kind is Time) ==> forall|v: Value| #[trigger]
            worth(w, kept, at, v) && is_flat(v) ==> worth(w, r, at, shaped(v)),
        !(x.list && !(x.kind is Time)) ==> forall|u: Value, v: Value| #[trigger]
            two_worth(w, kept, x.term, at, u, v) ==> worth(
                w,
                r,
                at,
                if there(u) {
                    v
                } else {
                    Value::Missing
                },
            ),
    ensures
        worth(w, r, at, filtered_to(a.v, hold)),
{
    hide(crate::spl::meaning::seconds_of);
    reveal(looked_at);
    lemma_side(x, w, at, a);
    assert(worth(w, x.term, at, a.v));
    assert(worth(w, given, at, side(a)));
    lemma_kept_worth(w, kept, given, "it"@, test, at, side(a), hold);
    lemma_filter_worth(x, w, at, a, hold);
    assert(two_worth(w, kept, x.term, at, kept_of(side(a), hold), a.v));
}

/// What the list that `mvmap` makes is worth.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_map_term(
    x: Val,
    given: Term,
    each: Val,
    body: Term,
    made: Term,
    w: World,
    at: Scope,
    a: Meant,
    f: spec_fn(Value) -> Meant,
)
    requires
        looked_on(w, x, each, at, a, f),
        !each.list,
        is_mapped(made, given, "it"@, body),
        forall|v: Value| #[trigger]
            worth(w, x.term, at, v) ==> worth(w, given, at, super::as_tested(x.kind, v)),
        forall|here: Scope, v: Value| #[trigger]
            worth(w, each.term, here, v) ==> worth(w, body, here, super::as_tested(each.kind, v)),
    ensures
        worth(w, made, at, answers_of(a, f)),
        is_flat(answers_of(a, f)),
        shaped(answers_of(a, f)) == mapped_to(a.v, f),
{
    hide(crate::spl::meaning::seconds_of);
    reveal(looked_on);
    reveal(answers_of);
    lemma_side(x, w, at, a);
    assert(worth(w, x.term, at, a.v));
    assert(worth(w, given, at, side(a)));
    let g = |y: Value| side(f(y));
    assert forall|i: int| !(side(a) is Missing) && 0 <= i < listed(side(a)).len() implies worth(
        w,
        body,
        at.element(0, "it"@, #[trigger] listed(side(a))[i]),
        g(listed(side(a))[i]),
    ) by {
        let y = listed(side(a))[i];
        let here = at.element(0, "it"@, y);
        assert(told_val(each, w, here, f(y)));
        lemma_side(each, w, here, f(y));
        assert(worth(w, each.term, here, f(y).v));
    }
    lemma_mapped_worth(w, made, given, "it"@, body, at, side(a), g);
    lemma_mapped_to(x, each, w, at, a, f);
}

} // verus!
