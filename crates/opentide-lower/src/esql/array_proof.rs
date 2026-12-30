//! The proof of a list that the query writes out, `[1, -2]`: a constant of the
//! module whose items are those of the list.
//!
//! Only ghost code: a normal build has none of it.

use opentide_esql::reading::{Expr, Says};
use opentide_mir::Json;
use opentide_mir::json;
use opentide_semantics::canonical::get;
use opentide_semantics::env::Scope;
use opentide_semantics::json::{self as formal, whole_value};
use opentide_semantics::meaning::World;
use opentide_semantics::module as means;
use opentide_semantics::text::read_number;
use opentide_semantics::value::{Text, Value, one};
use vstd::float::FloatBitsProperties;
use vstd::prelude::*;

use super::expr::{Lower, Stands};
use super::fits::{
    bare, cols_of, const_agrees, covered, everywhere, fits, gives_expr, number_says, refused,
    shaped, steady, typed, worth_of, written_only,
};
use super::meaning::{self, Asked, lemma_values_to};
use super::value::{Ty, Val};
use crate::form::{Constant, Term, Value as _};
use crate::made::{constant_says, listed, plainly, says_term};
use crate::told::filled::{elsewhere, stays_worth};
use crate::told::{gives, lemma_plain_gives, value_in, worth};

verus! {

/// The text of a number that is written with a sign or not.
pub(super) open spec fn signed(written: Text, minus: bool) -> Text {
    if minus {
        seq!['-'] + written
    } else {
        written
    }
}

/// The type that the module gives a number that a list writes: the number with
/// its sign, as the lowering reads it. `meaning` types it by its digits alone.
pub(super) open spec fn number_type(written: Text, minus: bool) -> Ty {
    match read_number(signed(written, minus)) {
        Some(Value::Int(n)) => if -0x8000_0000 <= n <= 0x7fff_ffff {
            Ty::Int
        } else {
            Ty::Long
        },
        Some(Value::Real(_)) => Ty::Double,
        _ => Ty::Unknown,
    }
}

/// The type that the module gives an item of a list.
pub(super) open spec fn item_type(of: (bool, Expr)) -> Ty {
    match of.1.says {
        Says::Number(s) => number_type(s@, of.0),
        Says::Bool(_) => Ty::Bool,
        Says::Text(Some(_)) => Ty::Text,
        _ => Ty::Unknown,
    }
}

/// Whether an item is one that Elasticsearch's grammar takes in a list: a
/// number that is read, with a sign or not, a truth value or a text. A sign
/// before a truth value or a text is a syntax error (`[-true]`, `[-"a"]`).
pub(super) open spec fn array_item(of: (bool, Expr)) -> bool {
    match of.1.says {
        Says::Number(s) => !refused(signed(s@, of.0)),
        Says::Bool(_) | Says::Text(Some(_)) => !of.0,
        _ => false,
    }
}

/// What the query's text says an item is, where it is one that a list takes.
pub(super) open spec fn item_value(of: (bool, Expr)) -> Value {
    match of.1.says {
        Says::Number(s) => meaning::written_number(s@, of.0),
        Says::Bool(b) => Value::Bool(b),
        Says::Text(Some(t)) => Value::Str(t@),
        _ => Value::Missing,
    }
}

/// Where the lowering and `meaning` agree on a list the query writes out.
///
/// - Elasticsearch takes numbers, truth values or texts: `[null, 1]`, `[]`,
///   `[1 day]`, `[1 + 1]`, `[[1]]`, `[-true]` and `[-"a"]` do not parse.
/// - Of one kind only: `["a", 1]` does not parse. Of numbers of one type: the
///   lowering and Elasticsearch give `[1, 2.5]` the type of the widest, as the
///   `double` of `1.0` and `2.5`, and `[1, 3000000000]` a `long`; `meaning`
///   gives the type of the first. The same list types `[-2147483648]` as an
///   `integer` where `meaning` has a `long`, for the digits alone.
/// - Not a list of one truth value. Alone it is that value to all three (`WHERE
///   [true]`, a case), but Elasticsearch 9.5.6 fails where it folds one with
///   another constant (`WHERE NOT [false]`: "A boolean is required; received
///   [false]"; `[true] AND true`), and gives null for `[true] OR b` where `b` has
///   two values.
#[verifier::opaque]
pub(super) open spec fn agrees_array(cols: meaning::Columns, of: Expr) -> bool {
    of.says matches Says::List(items) ==> {
        &&& forall|i: int| 0 <= i < items@.len() ==> array_item(#[trigger] items@[i])
        &&& forall|i: int|
            0 <= i < items@.len() ==> item_type(#[trigger] items@[i]) == item_type(items@[0])
        &&& items@.len() > 0 ==> item_type(items@[0]) == meaning::type_of(cols, items@[0].1)
        &&& items@.len() == 1 ==> !(items@[0].1.says is Bool)
    }
}

/// Whether the items of a list are all numbers, truth values or texts that the
/// query writes out: the lists that [`Lower::value`] proves. The grammar takes no
/// other, and one that holds another part is left to the engine and not proved.
#[verifier::opaque]
pub(super) open spec fn plain_list(items: Seq<(bool, Expr)>) -> bool {
    forall|i: int|
        0 <= i < items.len() ==> {
            let e = (#[trigger] items[i]).1;
            e.says is Number || e.says is Bool || e.says matches Says::Text(Some(_))
        }
}

/// The items of a list.
pub(super) open spec fn list_items(of: Expr) -> Seq<(bool, Expr)> {
    match of.says {
        Says::List(it) => it@,
        _ => Seq::empty(),
    }
}

/// The type a list is given, from the types of its items.
pub(super) open spec fn array_type(items: Seq<(bool, Expr)>) -> Ty {
    if items.len() > 0 {
        item_type(items[0])
    } else {
        Ty::Unknown
    }
}

/// The value of a list of items that the query writes out.
pub(super) open spec fn array_value(items: Seq<(bool, Expr)>) -> Value {
    Value::List(Seq::new(items.len(), |k: int| item_value(items[k])))
}

/// `meaning` gives a list the values of its items.
pub(super) proof fn lemma_array_value(q: Asked, of: Expr, items: Seq<(bool, Expr)>)
    requires
        of.says matches Says::List(it) && it@ == items,
        forall|i: int| 0 <= i < items.len() ==> array_item(#[trigger] items[i]),
    ensures
        meaning::value(q, of) == array_value(items),
{
    lemma_values_to(q, of, items.len());
    let each = meaning::values_to(q, of, items.len());
    let all = meaning::list_value(items, each);
    let s = all->List_0;
    assert forall|k: int| 0 <= k < items.len() implies #[trigger] s[k] == item_value(items[k]) by {
        assert(each[k] == meaning::value_at(q, of, k));
        assert(meaning::value_at(q, of, k) == meaning::value(q, items[k].1));
    }
    assert(s =~= array_value(items)->List_0);
}

/// The value of the constant that holds a list's items.
pub(super) proof fn lemma_json_value(items: Seq<(bool, Expr)>, js: Seq<Json>)
    requires
        js.len() == items.len(),
        forall|k: int|
            0 <= k < items.len() ==> formal::value_of(json(#[trigger] js[k])) == item_value(
                items[k],
            ),
    ensures
        formal::value_of(listed(js)) == array_value(items),
{
    let j = listed(js);
    let inner = j->List_0;
    assert(inner.len() == js.len());
    let a = formal::value_of(j)->List_0;
    let b = array_value(items)->List_0;
    assert forall|k: int| 0 <= k < items.len() implies #[trigger] a[k] == b[k] by {
        assert(inner[k] == json(js[k]));
        assert(a[k] == formal::value_of(inner[k]));
    }
    assert(a =~= b);
}

/// An item that is no truth value is no truth value, nor a list.
pub(super) proof fn lemma_item_not_bool(of: (bool, Expr))
    requires
        array_item(of),
        !(of.1.says is Bool),
    ensures
        !(item_value(of) is Bool),
        !(item_value(of) is List),
{
    match of.1.says {
        Says::Number(s) => {
            let text = signed(s@, of.0);
            assert(meaning::written_number(s@, of.0) == match read_number(text) {
                Some(v) => v,
                None => Value::Missing,
            });
            if let Some(v) = read_number(text) {
                assert(v is Int || v is Real);
            }
        },
        _ => {},
    }
}

/// A constant of a list's items is worth that list, wherever it is read.
pub(super) proof fn lemma_array_worth(w: World, t: Term, c: Constant, js: Seq<Json>, at: Scope)
    requires
        c.says() == (listed(js), None::<Seq<char>>),
        forall|x: means::Term| #[trigger]
            says_term(t.formal(), x) ==> (x matches means::Term::Const(v) && constant_says(
                c.says(),
                v,
            )),
    ensures
        stays_worth(w, t, at, formal::value_of(listed(js))),
{
    let v = formal::value_of(listed(js));
    assert forall|here: Scope| #[trigger] elsewhere(here, at) implies worth(w, t, here, v) by {
        assert forall|x: means::Term| #[trigger] says_term(t.formal(), x) implies gives(
            w,
            x,
            here,
            v,
        ) by {
            lemma_plain_gives(w, x, here, v);
        }
    }
}

/// What the lowering read of an item: nothing for one that is no item of a
/// list, and else the constant it is and its type.
pub(super) open spec fn item_read(of: (bool, Expr), read: Option<(Constant, Ty)>) -> bool {
    match read {
        Some((c, ty)) => match of.1.says {
            Says::Number(s) => number_says(signed(s@, of.0), c, ty) && !refused(signed(s@, of.0)),
            Says::Bool(b) => !of.0 && c.says() == (formal::Json::Bool(b), None::<Seq<char>>) && ty
                == Ty::Bool,
            Says::Text(Some(t)) => !of.0 && c.says() == (formal::Json::Str(t@), None::<Seq<char>>)
                && ty == Ty::Text,
            _ => false,
        },
        None => !array_item(of),
    }
}

/// An item that is read is one that a list takes, of the type and the value that
/// `meaning` and the module give it, where the JSON is that of its constant.
pub(super) proof fn lemma_array_item(
    of: (bool, Expr),
    read: Option<(Constant, Ty)>,
    js: formal::Json,
)
    requires
        item_read(of, read),
        read is Some,
        js == read->Some_0.0.says().0,
    ensures
        array_item(of),
        read->Some_0.1 == item_type(of),
        formal::value_of(js) == item_value(of),
{
    let (c, ty) = read->Some_0;
    match of.1.says {
        Says::Number(s) => {
            assert(refused(signed(s@, of.0)) == false);
            match c {
                Constant::Int(n) => {
                    assert(value_in(c) == Some(Value::Int(n as int)));
                    assert(read_number(signed(s@, of.0)) == Some(Value::Int(n as int)));
                    assert(whole_value(n as int) == Value::Int(n as int));
                },
                Constant::Real(x) => {
                    assert(value_in(c) == Some(Value::Real(x.to_bits_spec())));
                },
                _ => {},
            }
        },
        _ => {},
    }
}

/// A list with an item that is none that Elasticsearch takes is no expression
/// the lowering must give what `meaning` does.
pub(super) proof fn lemma_array_refused(
    cols: meaning::Columns,
    of: Expr,
    items: Seq<(bool, Expr)>,
    i: int,
)
    requires
        of.says matches Says::List(it) && it@ == items,
        0 <= i < items.len(),
        !array_item(items[i]),
    ensures
        !typed(cols, of),
{
    reveal_with_fuel(everywhere, 1);
    reveal(agrees_array);
}

/// A list of one truth value is left out ([`agrees_array`]), so a constant of
/// that value is no wrong answer.
pub(super) proof fn lemma_array_alone(l: Lower<'_>, r: Val, expr: Expr, stands: Stands)
    requires
        expr.says matches Says::List(items) && items@.len() == 1 && items@[0].1.says is Bool,
        plainly(r.term.formal()),
        get(r.term.formal(), "bool"@) is None,
    ensures
        gives_expr(l, r, expr, stands),
        bare(l, r, expr, stands),
{
    reveal_with_fuel(everywhere, 1);
    reveal(agrees_array);
    reveal(bare);
}

/// The module's constant of a list's items gives what `meaning` does.
pub(super) proof fn lemma_array(
    l: Lower<'_>,
    r: Val,
    expr: Expr,
    items: Seq<(bool, Expr)>,
    js: Seq<Json>,
    c: Constant,
    stands: Stands,
)
    requires
        expr.says matches Says::List(it) && it@ == items,
        js.len() == items.len(),
        forall|k: int|
            0 <= k < items.len() ==> array_item(#[trigger] items[k]) && formal::value_of(
                json(js[k]),
            ) == item_value(items[k]),
        c.says() == (listed(js), None::<Seq<char>>),
        plainly(r.term.formal()),
        get(r.term.formal(), "const"@) == Some(listed(js)),
        get(r.term.formal(), "field"@) is None,
        get(r.term.formal(), "bool"@) is None,
        forall|x: means::Term| #[trigger]
            says_term(r.term.formal(), x) ==> (x matches means::Term::Const(v) && constant_says(
                c.says(),
                v,
            )),
        !r.one,
        agrees_array(cols_of(l.env), expr) ==> r.ty == array_type(items),
    ensures
        gives_expr(l, r, expr, stands),
        bare(l, r, expr, stands),
{
    let cols = cols_of(l.env);
    lemma_json_value(items, js);
    if l.aggs is None && !written_only(expr) && typed(cols, expr) {
        reveal_with_fuel(everywhere, 1);
        reveal(agrees_array);
        assert(agrees_array(cols, expr));
        assert(shaped(cols, r, expr));
    }
    assert(!written_only(expr));
    assert forall|q: Asked, w: World, at: Scope|
        #![trigger stays_worth(w, r.term, at, meaning::value(q, expr))]
        fits(l, q, w, at) && covered(q, stands.choosing, expr) && steady(
            q,
            stands,
            expr,
        ) implies stays_worth(w, r.term, at, meaning::value(q, expr)) by {
        lemma_array_value(q, expr, items);
        lemma_array_worth(w, r.term, c, js, at);
    }
    assert(worth_of(l, r, expr, stands));
    reveal(bare);
    assert forall|q: Asked|
        #![trigger const_agrees(r.term.formal(), meaning::value(q, expr))]
        covered(q, stands.choosing, expr) implies const_agrees(
        r.term.formal(),
        meaning::value(q, expr),
    ) by {
        reveal_with_fuel(everywhere, 1);
        reveal(agrees_array);
        lemma_array_value(q, expr, items);
        assert(agrees_array(q.cols, expr));
        let v = array_value(items);
        assert(meaning::value(q, expr) == v);
        if items.len() == 1 {
            lemma_item_not_bool(items[0]);
            let x = item_value(items[0]);
            assert(v->List_0.len() == 1 && v->List_0[0] == x);
            reveal_with_fuel(one, 2);
            assert(one(x) == x);
            assert(one(v) == x);
        } else {
            assert(one(v) == v);
        }
        assert(meaning::as_truth(v) is Unknown);
    }
}

} // verus!
