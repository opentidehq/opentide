//! What the parts in a part tell a box by themselves is what the meaning says
//! the box of the part is told.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value};
#[cfg(verus_keep_ghost)]
use opentide_yaral::reading::{self, Kind, Operator, Part};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::boxes::{
    apart_one, asked, first_read, is_read_of, own_told, plain, plain_one, said_of, simple,
    simple_one,
};
#[cfg(verus_keep_ghost)]
use super::meaning::asked::Asked;
#[cfg(verus_keep_ghost)]
use super::meaning::fields::{column_value, field_value};
#[cfg(verus_keep_ghost)]
use super::meaning::{told, told_argument, told_arguments, told_besides, told_deep, told_list};
#[cfg(verus_keep_ghost)]
use super::parts::{
    children, lemma_child_below, lemma_preorder, preorder, preorders, preorders_under, values_of,
};

verus! {

/// What several parts tell, one after the other.
pub(super) open spec fn told_each(q: Asked, parts: Seq<Part>) -> Seq<Value>
    decreases parts.len(),
{
    if parts.len() == 0 {
        Seq::empty()
    } else {
        told_each(q, parts.drop_last()) + told(q, parts.last())
    }
}

proof fn lemma_told_add(q: Asked, a: Seq<Part>, b: Seq<Part>)
    ensures
        told_each(q, a + b) == told_each(q, a) + told_each(q, b),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
        assert(told_each(q, a) + told_each(q, b) =~= told_each(q, a));
    } else {
        lemma_told_add(q, a, b.drop_last());
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert(told_each(q, a + b) =~= told_each(q, a) + told_each(q, b));
    }
}

proof fn lemma_told_one(q: Asked, part: Part)
    ensures
        told_each(q, seq![part]) == told(q, part),
{
    assert(seq![part].drop_last() =~= Seq::<Part>::empty());
    assert(told_each(q, Seq::<Part>::empty()) =~= Seq::<Value>::empty());
    assert(Seq::<Value>::empty() + told(q, part) =~= told(q, part));
}

pub(super) proof fn lemma_said_add(q: Asked, a: Seq<Part>, b: Seq<Part>)
    ensures
        said_of(q, a + b) == said_of(q, a) + said_of(q, b),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
        assert(said_of(q, a) + said_of(q, b) =~= said_of(q, a));
    } else {
        lemma_said_add(q, a, b.drop_last());
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert(said_of(q, a + b) =~= said_of(q, a) + said_of(q, b));
    }
}

/// A list of what each part tells, made one.
pub(super) broadcast proof fn lemma_flat(q: Asked, parts: Seq<Part>, each: Seq<Seq<Value>>)
    requires
        each.len() == parts.len(),
        forall|i: int| 0 <= i < parts.len() ==> #[trigger] each[i] == told(q, parts[i]),
    ensures
        #![trigger each.flatten(), told_each(q, parts)]
        each.flatten() == told_each(q, parts),
    decreases parts.len(),
{
    broadcast use vstd::seq_lib::group_seq_properties;

    if parts.len() == 0 {
        assert(each.flatten() =~= told_each(q, parts));
    } else {
        let rest = each.drop_last();
        lemma_flat(q, parts.drop_last(), rest);
        assert(each =~= rest + seq![each.last()]);
        vstd::seq_lib::lemma_flatten_concat(rest, seq![each.last()]);
        seq![each.last()].lemma_flatten_one_element();
        assert(each[parts.len() - 1] == told(q, parts.last()));
    }
}

/// The same of arguments, of which one without a value tells nothing.
broadcast proof fn lemma_flat_values(q: Asked, args: Seq<reading::Argument>, each: Seq<Seq<Value>>)
    requires
        each.len() == args.len(),
        forall|i: int|
            0 <= i < args.len() ==> #[trigger] each[i] == match args[i].value {
                Some(of) => told(q, of),
                None => Seq::empty(),
            },
    ensures
        #![trigger each.flatten(), told_each(q, values_of(args))]
        each.flatten() == told_each(q, values_of(args)),
    decreases args.len(),
{
    broadcast use vstd::seq_lib::group_seq_properties;

    if args.len() == 0 {
        assert(each.flatten() =~= told_each(q, values_of(args)));
    } else {
        let rest = each.drop_last();
        lemma_flat_values(q, args.drop_last(), rest);
        assert(each =~= rest + seq![each.last()]);
        vstd::seq_lib::lemma_flatten_concat(rest, seq![each.last()]);
        seq![each.last()].lemma_flatten_one_element();
        assert(each[args.len() - 1] == each.last());
        match args.last().value {
            Some(value) => {
                assert(values_of(args).drop_last() =~= values_of(args.drop_last()));
                assert(values_of(args).last() == value);
            },
            None => {
                assert(each.flatten() =~= told_each(q, values_of(args)));
            },
        }
    }
}

/// [`lemma_told_here`] of the parts that hold a list.
#[verifier::spinoff_prover]
proof fn lemma_told_of_list(q: Asked, part: Part)
    requires
        part.is is And || part.is is Or || part.is is Of || part.is is If || part.is is Array
            || part.is is Broken || part.is is Deep,
        plain_one(q, part),
    ensures
        told(q, part) == own_told(q, part) + told_each(q, children(part)),
{
    hide(field_value);
    hide(column_value);
    match part.is {
        Kind::And(parts)
        | Kind::Or(parts)
        | Kind::Of(_, parts)
        | Kind::If(parts)
        | Kind::Array(parts)
        | Kind::Broken(parts) => {
            broadcast use lemma_flat;

            let all = told_each(q, parts@);
            assert(told(q, part) =~= told_list(q, parts@));
            assert(told_list(q, parts@) =~= all);
            assert(children(part) =~= parts@);
        },
        Kind::Deep(parts, _) => {
            broadcast use lemma_flat;

            let all = told_each(q, parts@);
            assert forall|i: int| 0 <= i < parts@.len() implies #[trigger] (told(q, parts@[i])
                + told_besides(q, parts@[i])) == told(q, parts@[i]) by {
                assert(told_besides(q, parts@[i]) =~= Seq::<Value>::empty());
                assert(told(q, parts@[i]) + Seq::<Value>::empty() =~= told(q, parts@[i]));
            }
            assert(told(q, part) =~= told_deep(q, parts@));
            assert(told_deep(q, parts@) =~= all);
            assert(children(part) =~= parts@);
        },
        _ => {},
    }
    assert(told(q, part) =~= own_told(q, part) + told_each(q, children(part)));
}

/// [`lemma_told_here`] of the parts with one or two parts under them.
#[verifier::spinoff_prover]
proof fn lemma_told_of_pair(q: Asked, part: Part)
    requires
        part.is is Not || part.is is Minus || part.is is Compare || part.is is In,
        simple_one(part),
        plain(q, part),
    ensures
        told(q, part) == own_told(q, part) + told_each(q, children(part)),
{
    hide(field_value);
    hide(column_value);
    assert(plain_one(q, part));
    match part.is {
        Kind::Not(of) => {
            lemma_told_one(q, *of);
            assert(children(part) =~= seq![*of]);
            assert(told(q, part) == told(q, *of));
            assert(told(q, part) =~= own_told(q, part) + told_each(q, children(part)));
        },
        Kind::Minus(of) => {
            lemma_told_one(q, *of);
            assert(children(part) =~= seq![*of]);
            assert(told(q, part) == told(q, *of));
            assert(told(q, part) =~= own_told(q, part) + told_each(q, children(part)));
        },
        Kind::Compare(a, _, b, _) => {
            lemma_told_add(q, seq![*a], seq![*b]);
            lemma_told_one(q, *a);
            lemma_told_one(q, *b);
            assert(children(part) =~= seq![*a] + seq![*b]);
            assert(told(q, part) == told(q, *a) + told(q, *b));
            assert(told(q, part) =~= own_told(q, part) + told_each(q, children(part)));
        },
        Kind::In(a, _, b, _) => {
            lemma_told_one(q, *a);
            if b.is is List {
                lemma_child_below(part, 1);
                assert(children(part)[1] == *b);
                assert(plain(q, *b));
                lemma_told_add(q, seq![*a], seq![*b]);
                lemma_told_one(q, *b);
                assert(children(part) =~= seq![*a] + seq![*b]);
                assert(told(q, *b) =~= Seq::<Value>::empty());
                assert(told(q, *a) + told(q, *b) =~= told(q, *a));
            } else {
                assert(children(part) =~= seq![*a]);
            }
            assert(told(q, part) == told(q, *a));
            assert(told(q, part) =~= own_told(q, part) + told_each(q, children(part)));
        },
        _ => {},
    }
    assert(told(q, part) =~= own_told(q, part) + told_each(q, children(part)));
}

/// [`lemma_told_here`] of arithmetic.
#[verifier::spinoff_prover]
proof fn lemma_told_of_math(q: Asked, part: Part)
    requires
        part.is is Math,
        plain_one(q, part),
    ensures
        told(q, part) == own_told(q, part) + told_each(q, children(part)),
{
    hide(field_value);
    hide(column_value);
    match part.is {
        Kind::Math(first, rest) => {
            broadcast use lemma_flat;

            let parts = rest@.map_values(|one: (Operator, Part)| one.1);
            let all = told_each(q, parts);
            lemma_told_add(q, seq![*first], parts);
            lemma_told_one(q, *first);
            assert(children(part) =~= seq![*first] + parts);
        },
        _ => {},
    }
    assert(told(q, part) =~= own_told(q, part) + told_each(q, children(part)));
}

/// [`lemma_told_here`] of a call.
#[verifier::spinoff_prover]
proof fn lemma_told_of_call(q: Asked, part: Part)
    requires
        part.is is Call || part.is is Write,
        simple_one(part),
        plain_one(q, part),
    ensures
        told(q, part) == own_told(q, part) + told_each(q, children(part)),
{
    hide(field_value);
    hide(column_value);
    match part.is {
        Kind::Call(call) => {
            let each = told_arguments(q, call);
            assert(call.name@ != "group"@);
            assert forall|i: int| 0 <= i < call.args@.len() implies #[trigger] each[i]
                == match call.args@[i].value {
                Some(of) => told(q, of),
                None => Seq::<Value>::empty(),
            } by {
                match call.args@[i].value {
                    Some(of) => {
                        assert(told_argument(q, call, of) == told(q, of));
                    },
                    None => {},
                }
            }
            lemma_flat_values(q, call.args@, each);
            assert(told(q, part) =~= each.flatten());
        },
        Kind::Write(write) => {
            broadcast use lemma_flat_values;

            let all = told_each(q, values_of(write.args@));
            assert(told(q, part) =~= all);
        },
        _ => {},
    }
    assert(told(q, part) =~= own_told(q, part) + told_each(q, children(part)));
}

/// What a part tells is what it tells itself and then what the parts right
/// under it do.
proof fn lemma_told_here(q: Asked, part: Part)
    requires
        simple_one(part),
        plain(q, part),
    ensures
        told(q, part) == own_told(q, part) + told_each(q, children(part)),
{
    hide(told);
    hide(own_told);
    hide(children);
    assert(plain_one(q, part));
    match part.is {
        Kind::And(_)
        | Kind::Or(_)
        | Kind::Of(..)
        | Kind::If(_)
        | Kind::Array(_)
        | Kind::Broken(_)
        | Kind::Deep(..) => lemma_told_of_list(q, part),
        Kind::Not(_) | Kind::Minus(_) | Kind::Compare(..) | Kind::In(..) => lemma_told_of_pair(
            q,
            part,
        ),
        Kind::Math(..) => lemma_told_of_math(q, part),
        Kind::Call(_) | Kind::Write(_) => lemma_told_of_call(q, part),
        _ => {
            reveal(told);
            reveal(own_told);
            reveal(children);
            assert(children(part) =~= Seq::<Part>::empty());
            assert(told_each(q, children(part)) =~= Seq::<Value>::empty());
            assert(told(q, part) =~= own_told(q, part) + told_each(q, children(part)));
        },
    }
}

/// What the parts of a simple part tell by themselves is what the meaning
/// tells of it.
pub(super) proof fn lemma_said_preorder(q: Asked, part: Part)
    requires
        simple(part),
        plain(q, part),
    ensures
        said_of(q, preorder(part)) == told(q, part),
    decreases part, 1nat, 0nat,
{
    let under = children(part);
    lemma_said_under(q, part, under.len());
    lemma_preorder(part);
    lemma_preorders_all(part);
    lemma_said_add(q, seq![part], preorders_under(part, under.len()));
    assert(seq![part].drop_last() =~= Seq::<Part>::empty());
    assert(said_of(q, Seq::<Part>::empty()) =~= Seq::<Value>::empty());
    assert(said_of(q, seq![part]) =~= own_told(q, part));
    assert(under.take(under.len() as int) =~= under);
    lemma_told_here(q, part);
}

proof fn lemma_preorders_all(part: Part)
    ensures
        preorders_under(part, children(part).len()) == preorders(children(part)),
{
    lemma_preorder(part);
    let all = preorders_under(part, children(part).len());
    assert(preorder(part) =~= seq![part] + all);
    assert(all =~= preorder(part).skip(1));
    assert(preorders(children(part)) =~= preorder(part).skip(1));
}

proof fn lemma_said_under(q: Asked, part: Part, n: nat)
    requires
        simple(part),
        plain(q, part),
        n <= children(part).len(),
    ensures
        said_of(q, preorders_under(part, n)) == told_each(q, children(part).take(n as int)),
    decreases part, 0nat, n,
{
    let under = children(part);
    if n == 0 {
        assert(under.take(0) =~= Seq::<Part>::empty());
        assert(said_of(q, preorders_under(part, n)) =~= told_each(q, under.take(0)));
    } else {
        let one = under[n - 1];
        lemma_child_below(part, n - 1);
        lemma_said_under(q, part, (n - 1) as nat);
        lemma_said_preorder(q, one);
        lemma_said_add(q, preorders_under(part, (n - 1) as nat), preorder(one));
        assert(under.take(n as int).drop_last() =~= under.take(n - 1));
        assert(under.take(n as int).last() == one);
    }
}

/// Every part of a part, but the part itself, is smaller than it, and each part
/// of a simple part is simple.
pub(super) proof fn lemma_within(part: Part)
    ensures
        preorder(part).len() > 0,
        preorder(part)[0] == part,
        forall|k: int|
            0 < k < preorder(part).len() ==> is_smaller_than(#[trigger] preorder(part)[k], part),
        simple(part) ==> forall|k: int|
            0 <= k < preorder(part).len() ==> simple_one(#[trigger] preorder(part)[k]),
    decreases part, 1nat, 0nat,
{
    let n = children(part).len();
    lemma_within_under(part, n);
    let under = preorders_under(part, n);
    assert(preorder(part) =~= seq![part] + under);
    assert forall|k: int| 0 < k < preorder(part).len() implies is_smaller_than(
        #[trigger] preorder(part)[k],
        part,
    ) by {
        assert(preorder(part)[k] == under[k - 1]);
    }
    if simple(part) {
        assert forall|k: int| 0 <= k < preorder(part).len() implies simple_one(
            #[trigger] preorder(part)[k],
        ) by {
            if k > 0 {
                assert(preorder(part)[k] == under[k - 1]);
            }
        }
    }
}

proof fn lemma_within_under(part: Part, n: nat)
    requires
        n <= children(part).len(),
    ensures
        forall|k: int|
            0 <= k < preorders_under(part, n).len() ==> is_smaller_than(
                #[trigger] preorders_under(part, n)[k],
                part,
            ),
        simple(part) ==> forall|k: int|
            0 <= k < preorders_under(part, n).len() ==> simple_one(
                #[trigger] preorders_under(part, n)[k],
            ),
    decreases part, 0nat, n,
{
    if n > 0 {
        let one = children(part)[n - 1];
        lemma_child_below(part, n - 1);
        lemma_within_under(part, (n - 1) as nat);
        lemma_within(one);
        let before = preorders_under(part, (n - 1) as nat);
        let all = preorders_under(part, n);
        assert(all =~= before + preorder(one));
        assert forall|k: int| 0 <= k < all.len() implies is_smaller_than(
            #[trigger] all[k],
            part,
        ) by {
            if k >= before.len() {
                let j = k - before.len();
                assert(all[k] == preorder(one)[j]);
                if j > 0 {
                    assert(is_smaller_than(preorder(one)[j], one));
                }
            } else {
                assert(all[k] == before[k]);
            }
        }
        if simple(part) {
            assert(simple(one));
            assert forall|k: int| 0 <= k < all.len() implies simple_one(#[trigger] all[k]) by {
                if k >= before.len() {
                    assert(all[k] == preorder(one)[k - before.len()]);
                } else {
                    assert(all[k] == before[k]);
                }
            }
        }
    }
}

/// No function that reads a field as a whole list is in a plain part.
pub(super) proof fn lemma_apart(q: Asked, part: Part)
    requires
        plain(q, part),
    ensures
        forall|k: int| 0 <= k < preorder(part).len() ==> apart_one(#[trigger] preorder(part)[k]),
    decreases part, 1nat, 0nat,
{
    let n = children(part).len();
    lemma_apart_under(q, part, n);
    let under = preorders_under(part, n);
    lemma_preorder(part);
    assert(preorder(part) =~= seq![part] + under);
    assert(plain_one(q, part));
    assert forall|k: int| 0 <= k < preorder(part).len() implies apart_one(
        #[trigger] preorder(part)[k],
    ) by {
        if k > 0 {
            assert(preorder(part)[k] == under[k - 1]);
        }
    }
}

proof fn lemma_apart_under(q: Asked, part: Part, n: nat)
    requires
        plain(q, part),
        n <= children(part).len(),
    ensures
        forall|k: int|
            0 <= k < preorders_under(part, n).len() ==> apart_one(
                #[trigger] preorders_under(part, n)[k],
            ),
    decreases part, 0nat, n,
{
    if n > 0 {
        let one = children(part)[n - 1];
        lemma_child_below(part, n - 1);
        lemma_apart_under(q, part, (n - 1) as nat);
        lemma_apart(q, one);
        let before = preorders_under(part, (n - 1) as nat);
        let all = preorders_under(part, n);
        assert(all =~= before + preorder(one));
        assert forall|k: int| 0 <= k < all.len() implies apart_one(#[trigger] all[k]) by {
            if k >= before.len() {
                assert(all[k] == preorder(one)[k - before.len()]);
            } else {
                assert(all[k] == before[k]);
            }
        }
    }
}

/// The parts before the one with this number that a box is asked of, where
/// they are reads.
pub(super) open spec fn so_far(expr: Part, own: bool, n: int) -> Seq<Part> {
    if first_read(own) <= n {
        preorder(expr).subrange(first_read(own), n)
    } else {
        Seq::empty()
    }
}

/// One part more.
pub(super) proof fn lemma_so_far(q: Asked, expr: Part, own: bool, n: int)
    requires
        0 <= n < preorder(expr).len(),
    ensures
        said_of(q, so_far(expr, own, n + 1)) == if first_read(own) <= n {
            said_of(q, so_far(expr, own, n)) + own_told(q, preorder(expr)[n])
        } else {
            said_of(q, so_far(expr, own, n))
        },
        preorder(expr)[n] == expr && !own && n == 0 ==> said_of(q, so_far(expr, own, n + 1))
            == said_of(q, so_far(expr, own, n)),
        own_told(q, preorder(expr)[n]).len() == if is_read_of(preorder(expr)[n]) {
            1int
        } else {
            0int
        },
{
    if first_read(own) <= n {
        assert(so_far(expr, own, n + 1).drop_last() =~= so_far(expr, own, n));
        assert(so_far(expr, own, n + 1).last() == preorder(expr)[n]);
    } else {
        assert(so_far(expr, own, n + 1) =~= Seq::<Part>::empty());
        assert(so_far(expr, own, n) =~= Seq::<Part>::empty());
    }
}

/// What the parts that are asked of tell is what the box is asked.
pub(super) proof fn lemma_all_said(q: Asked, expr: Part, own: bool)
    requires
        simple(expr),
        plain(q, expr),
    ensures
        said_of(q, so_far(expr, own, preorder(expr).len() as int)) == asked(q, expr, own),
{
    let all = preorder(expr);
    lemma_within(expr);
    lemma_said_preorder(q, expr);
    let rest = so_far(expr, own, all.len() as int);
    if own {
        assert(rest =~= all);
    } else {
        assert(all =~= seq![expr] + rest);
        lemma_said_add(q, seq![expr], rest);
        assert(seq![expr].drop_last() =~= Seq::<Part>::empty());
        assert(said_of(q, Seq::<Part>::empty()) =~= Seq::<Value>::empty());
        assert(said_of(q, seq![expr]) =~= own_told(q, expr));
        if is_read_of(expr) {
            lemma_preorder(expr);
            assert(children(expr) =~= Seq::<Part>::empty());
            assert(rest =~= Seq::<Part>::empty());
        } else {
            assert(said_of(q, rest) =~= own_told(q, expr) + said_of(q, rest));
        }
    }
}

/// The values of the first arguments come first.
pub(super) proof fn lemma_values_before(args: Seq<reading::Argument>, i: int)
    requires
        0 <= i <= args.len(),
    ensures
        values_of(args.take(i)).len() <= values_of(args).len(),
        forall|k: int|
            0 <= k < values_of(args.take(i)).len() ==> #[trigger] values_of(args.take(i))[k]
                == values_of(args)[k],
    decreases args.len() - i,
{
    if i == args.len() {
        assert(args.take(i) =~= args);
    } else {
        lemma_values_before(args, i + 1);
        assert(args.take(i + 1).drop_last() =~= args.take(i));
        let fewer = values_of(args.take(i));
        let more = values_of(args.take(i + 1));
        assert(fewer.len() <= more.len());
        assert forall|k: int| 0 <= k < fewer.len() implies #[trigger] fewer[k] == values_of(
            args,
        )[k] by {
            assert(more[k] == fewer[k]);
        }
    }
}

} // verus!
