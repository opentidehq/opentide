//! What `mvzip` gives when its arguments are what the meaning says.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::called_said::{calls_it, lemma_argument_taken};
#[cfg(verus_keep_ghost)]
use super::chosen_said::as_known;
#[cfg(verus_keep_ghost)]
use super::listed::{is_flat, shaped};
#[cfg(verus_keep_ghost)]
use super::listed_said::{
    given_as, lemma_all_present, lemma_call_said, lemma_values, made_of, values_of,
};
#[cfg(verus_keep_ghost)]
use super::reach::{lemma_reach_list, lemma_reach_part, told_reach};
#[cfg(verus_keep_ghost)]
use super::sides::{lemma_side, lemma_types, of_a_list, side, told_both, typed};
#[cfg(verus_keep_ghost)]
use super::sums::Check;
#[cfg(verus_keep_ghost)]
use super::{
    Made, Meant, Types, Val, as_tested, asked, held_by, made_said, told_condition, told_covered,
    told_known, told_made, told_type, told_val, value_said,
};
#[cfg(verus_keep_ghost)]
use crate::called::{comes_out, is_mapped, lemma_mapped_worth, over_each, together};
#[cfg(verus_keep_ghost)]
use crate::form::{Term, Value as _};
#[cfg(verus_keep_ghost)]
use crate::made::{plainly, says_term};
#[cfg(verus_keep_ghost)]
use crate::spl::Lowering;
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::calls;
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::calls::lists::zipped;
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::calls::{items, many, text_in};
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::values::typing::{Checked, column};
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::values::{Ty, call_made, written_text};
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::{Layout, On, plain};
#[cfg(verus_keep_ghost)]
use crate::spl::plain::{Expr, Says};
#[cfg(verus_keep_ghost)]
use crate::spl::table::{Kind, Table};
#[cfg(verus_keep_ghost)]
use crate::told::{gives, lemma_plain_gives, worth};
#[cfg(verus_keep_ghost)]
use crate::worked::two_worth;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Fate, Scope, Stop};
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{all_texts, call, function, present, shortest, some_missing};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::joined;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, listed, one};
use vstd::prelude::*;

/// The names of functions, letter by letter.
#[cfg(verus_keep_ghost)]
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

verus! {

/// Whether a call puts the values of two in pairs, with a text that the search writes between
/// them where it has a third argument.
pub(in crate::spl) open spec fn is_zipped(name: Text, args: Seq<Expr>) -> bool {
    name == "mvzip"@ && (args.len() == 2 || (args.len() == 3 && args[2].says is Text))
}

/// What stands between the two of a pair.
pub(super) open spec fn separator(args: Seq<Expr>) -> Text {
    if args.len() == 3 {
        match written_text(args[2]) {
            Some(by) => by,
            None => Seq::empty(),
        }
    } else {
        ","@
    }
}

/// How many pairs two make.
pub(in crate::spl) open spec fn pairs_of(a: Meant, b: Meant) -> nat {
    if items(a).len() < items(b).len() {
        items(a).len()
    } else {
        items(b).len()
    }
}

/// What `mvzip` gives, also of one pair, which is its text.
pub(super) open spec fn zip_of(a: Meant, b: Meant, by: Text) -> Value {
    many(
        Seq::new(
            pairs_of(a, b),
            |i: int| Value::Str(text_in(items(a)[i]) + by + text_in(items(b)[i])),
        ),
        Ty::Str,
    ).v
}

/// The pairs of a module's `list_zip`.
pub(super) open spec fn pairs(v: Value, u: Value) -> Seq<Value> {
    Seq::new(
        if listed(v).len() < listed(u).len() {
            listed(v).len()
        } else {
            listed(u).len()
        },
        |i: int| Value::List(seq![listed(v)[i], listed(u)[i]]),
    )
}

/// What `list_zip` gives of two: nothing where either is missing.
pub(super) open spec fn zip_made(v: Value, u: Value) -> Value {
    if v is Missing || u is Missing {
        Value::Missing
    } else {
        Value::List(pairs(v, u))
    }
}

/// The text of a pair.
pub(super) open spec fn pair_text(by: Text) -> spec_fn(Value) -> Value {
    |x: Value| together(listed(x), by)
}

/// What `list_zip` makes of two.
proof fn lemma_pairs(v: Value, u: Value)
    ensures
        Seq::new(
            shortest(seq![v, u]),
            |i: int| Value::List(seq![v, u].map_values(|x: Value| listed(x)[i])),
        ) == pairs(v, u),
{
    let args = seq![v, u];
    reveal_with_fuel(shortest, 3);
    assert(args.drop_last() =~= seq![v]);
    assert(shortest(args) == pairs(v, u).len());
    let f = |i: int| Value::List(args.map_values(|x: Value| listed(x)[i]));
    assert forall|i: int| 0 <= i < pairs(v, u).len() implies f(i) == #[trigger] pairs(v, u)[i] by {
        assert(args.map_values(|x: Value| listed(x)[i]) =~= seq![listed(v)[i], listed(u)[i]]);
    }
    assert(Seq::new(shortest(args), f) =~= pairs(v, u));
}

/// `list_zip` of two.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_zip(e: Env, v: Value, u: Value)
    ensures
        comes_out(e, means::Function::ListZip, seq![v, u], zip_made(v, u)),
{
    hide(shortest);
    hide(pairs);
    let args = seq![v, u];
    let of = zip_made(v, u);
    lemma_pairs(v, u);
    assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
        call(e, means::Function::ListZip, args, false, inner) == Ok::<Value, Stop>(of) by {
        reveal(call);
        reveal(function);
        assert(args[0] == v && args[1] == u);
        if v is Missing || u is Missing {
            assert(some_missing(args));
        } else {
            assert(!some_missing(args));
        }
    }
}

/// Whether a term is the text of a pair that stands under `it`.
pub(super) open spec fn joins_pair(w: World, r: Term, at: Scope, by: Text) -> bool {
    forall|x: Value|
        one(x) == x ==> worth(w, r, #[trigger] at.element(0, "it"@, x), pair_text(by)(x))
}

/// An element that a term reads by its name.
pub(super) proof fn lemma_the_element(w: World, r: Term, at: Scope, name: Text, x: Value)
    requires
        forall|t: means::Term| #[trigger]
            says_term(r.formal(), t) ==> t == means::Term::Element(name),
    ensures
        worth(w, r, at.element(0, name, x), x),
{
    let here = at.element(0, name, x);
    assert forall|t: means::Term| #[trigger] says_term(r.formal(), t) implies gives(
        w,
        t,
        here,
        x,
    ) by {
        lemma_plain_gives(w, t, here, x);
    }
}

/// A text that a term writes.
pub(super) proof fn lemma_the_text(w: World, r: Term, at: Scope, by: Text)
    requires
        forall|t: means::Term| #[trigger]
            says_term(r.formal(), t) ==> t == means::Term::Const(Value::Str(by)),
    ensures
        worth(w, r, at, Value::Str(by)),
{
    assert forall|t: means::Term| #[trigger] says_term(r.formal(), t) implies gives(
        w,
        t,
        at,
        Value::Str(by),
    ) by {
        lemma_plain_gives(w, t, at, Value::Str(by));
    }
}

/// The values of one side as a module has them are those of the meaning.
#[verifier::spinoff_prover]
proof fn lemma_own_values(x: Val, w: World, at: Scope, a: Meant)
    requires
        told_val(x, w, at, a),
    ensures
        a.v is Missing ==> items(a).len() == 0 && listed(side(a)) == seq![Value::Missing],
        !(a.v is Missing) ==> {
            &&& items(a).len() > 0
            &&& listed(side(a)).len() == items(a).len()
            &&& forall|i: int|
                0 <= i < items(a).len() ==> {
                    &&& of_a_list(plain(#[trigger] items(a)[i]))
                    &&& listed(side(a))[i] == plain(items(a)[i])
                }
        },
{
    lemma_values(x, w, at, a);
    lemma_side(x, w, at, a);
    if a.v is Missing {
        assert(listed(side(a)) =~= seq![Value::Missing]);
    } else {
        assert forall|i: int| 0 <= i < items(a).len() implies of_a_list(
            plain(#[trigger] items(a)[i]),
        ) && listed(side(a))[i] == plain(items(a)[i]) by {
            if a.v is List {
                assert(of_a_list(listed(a.v)[i]));
            } else {
                assert(items(a)[i] == a.v);
                lemma_types(x, w, at, a);
            }
        }
    }
}

/// The text of a pair of values.
proof fn lemma_pair_text(p: Value, q: Value, by: Text)
    ensures
        of_a_list(p) && of_a_list(q) ==> pair_text(by)(Value::List(seq![p, q])) == Value::Str(
            opentide_semantics::json::as_text(p)->0 + by + opentide_semantics::json::as_text(q)->0,
        ) && opentide_semantics::json::as_text(p) is Some && opentide_semantics::json::as_text(
            q,
        ) is Some,
{
    let all = seq![p, q];
    assert(all.drop_last() =~= seq![p]);
    assert(seq![p].drop_last() =~= Seq::<Value>::empty());
    reveal_with_fuel(all_texts, 3);
    if of_a_list(p) && of_a_list(q) {
        assert(one(p) == p && one(q) == q);
        let (s, t) = (
            opentide_semantics::json::as_text(p)->0,
            opentide_semantics::json::as_text(q)->0,
        );
        let parts = all_texts(all)->0;
        assert(parts =~= seq![s, t]);
        assert(parts.drop_last() =~= seq![s]);
        reveal_with_fuel(joined, 3);
    }
}

/// What the term of `mvzip` is worth is what the meaning says.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_zip_term(
    a: Val,
    b: Val,
    given: (Term, Term),
    both: Term,
    body: Term,
    made: Term,
    w: World,
    at: Scope,
    x: Meant,
    y: Meant,
    by: Text,
)
    requires
        told_both(a, b, w, at, x, y),
        forall|v: Value| #[trigger]
            worth(w, a.term, at, v) ==> worth(w, given.0, at, as_tested(a.kind, v)),
        forall|v: Value| #[trigger]
            worth(w, b.term, at, v) ==> worth(w, given.1, at, as_tested(b.kind, v)),
        forall|v: Value, u: Value| #[trigger]
            two_worth(w, given.0, given.1, at, v, u) ==> worth(w, both, at, zip_made(v, u)),
        joins_pair(w, body, at, by),
        is_mapped(made, both, "it"@, body),
    ensures
        exists|v: Value|
            #![trigger worth(w, made, at, v)]
            worth(w, made, at, v) && is_flat(v) && shaped(v) == zip_of(x, y, by),
{
    hide(crate::spl::meaning::seconds_of);
    lemma_side(a, w, at, x);
    lemma_side(b, w, at, y);
    assert(worth(w, a.term, at, x.v));
    assert(worth(w, b.term, at, y.v));
    assert(two_worth(w, given.0, given.1, at, side(x), side(y)));
    let all = zip_made(side(x), side(y));
    let f = pair_text(by);
    assert forall|i: int| !(all is Missing) && 0 <= i < listed(all).len() implies worth(
        w,
        body,
        at.element(0, "it"@, #[trigger] listed(all)[i]),
        f(listed(all)[i]),
    ) by {
        assert(one(listed(all)[i]) == listed(all)[i]);
    }
    lemma_mapped_worth(w, made, both, "it"@, body, at, all, f);
    lemma_texts_of_pairs(a, b, w, at, x, y, by);
}

/// The texts of the pairs, those that are there, are what the meaning says.
#[verifier::spinoff_prover]
proof fn lemma_texts_of_pairs(a: Val, b: Val, w: World, at: Scope, x: Meant, y: Meant, by: Text)
    requires
        told_both(a, b, w, at, x, y),
    ensures
        ({
            let v = over_each(zip_made(side(x), side(y)), pair_text(by));
            is_flat(v) && shaped(v) == zip_of(x, y, by)
        }),
{
    hide(told_val);
    hide(side);
    hide(items);
    hide(text_in);
    lemma_own_values(a, w, at, x);
    lemma_own_values(b, w, at, y);
    lemma_side(a, w, at, x);
    lemma_side(b, w, at, y);
    let all = pairs(side(x), side(y));
    let f = pair_text(by);
    let texts = all.map_values(f);
    let said = Seq::new(
        pairs_of(x, y),
        |i: int| Value::Str(text_in(items(x)[i]) + by + text_in(items(y)[i])),
    );
    if x.v is Missing || y.v is Missing {
        assert(said =~= Seq::<Value>::empty());
    } else {
        assert forall|i: int| 0 <= i < all.len() implies #[trigger] texts[i] == said[i] by {
            assert(of_a_list(plain(items(x)[i])));
            assert(of_a_list(plain(items(y)[i])));
            lemma_pair_text(listed(side(x))[i], listed(side(y))[i], by);
            reveal(text_in);
        }
        assert(texts =~= said);
        lemma_all_present(texts);
    }
}

// ---- What the meaning gives of it
/// What the search alone says of it.
#[verifier::spinoff_prover]
proof fn lemma_zip_known(cols: Layout, of: Expr, args: Seq<Expr>)
    requires
        calls_it(of, "mvzip"@, args),
        is_zipped("mvzip"@, args),
    ensures
        told_known(cols, of) == column(Kind::Str, true),
{
    hide(crate::spl::meaning::values::typing::picked);
    hide(crate::spl::meaning::values::typing::either_column);
    letters!["isnull" "isnotnull" "isnum" "isint" "isstr" "like" "match" "cidrmatch" "searchmatch"
        "true" "false" "abs" "ceil" "ceiling" "floor" "ln" "sqrt" "sin" "cos" "tan" "asin" "acos"
        "atan" "len" "length" "mvcount" "tonumber" "atan2" "bit_and" "bit_or" "bit_xor" "pi" "round"
        "log" "mvfind" "now" "relative_time" "md5" "sha1" "sha256" "sha512" "tostring" "urldecode"
        "substr" "strftime" "replace" "mvjoin" "lower" "upper" "trim" "ltrim" "rtrim" "in" "split"
        "mvzip" "mvdedup" "mvsort" "mvindex" "min" "max" "mvappend" "mvfilter" "mvmap" "if" "case"
        "validate" "coalesce" "ifnull" "nullif"];
    reveal(told_known);
}

/// And its type.
#[verifier::spinoff_prover]
proof fn lemma_zip_checked(of: Expr, args: Seq<Expr>)
    requires
        calls_it(of, "mvzip"@, args),
    ensures
        told_type(of) == Checked::Several,
        !told_condition(of),
{
    hide(crate::spl::meaning::values::typing::argument_refused);
    hide(crate::spl::meaning::values::typing::written_refused);
    hide(crate::spl::meaning::values::typing::takes);
    letters!["isnull" "isnotnull" "isnum" "isint" "isstr" "like" "match" "cidrmatch" "searchmatch"
        "true" "false" "if" "case" "coalesce" "ifnull" "min" "max" "nullif" "split" "mvzip" "null"
        "in" "mvappend"];
    reveal(told_type);
    reveal(told_condition);
}

/// What the meaning gives of it, where there is not one pair alone.
#[verifier::spinoff_prover]
proof fn lemma_zip_given(on: On, args: Seq<Meant>, written: Seq<Expr>)
    requires
        args.len() == written.len(),
        is_zipped("mvzip"@, written),
        pairs_of(args[0], args[1]) != 1,
    ensures
        call_made(on, "mvzip"@, args, written) == (Meant {
            v: zip_of(args[0], args[1], separator(written)),
            ty: Ty::Str,
        }),
{
    hide(calls::lists::splits);
    hide(calls::items);
    hide(calls::text_in);
    reveal(calls::given);
    letters!["mvcount" "mvindex" "mvjoin" "mvsort" "mvdedup" "mvfind" "mvfilter" "mvmap" "split"
        "mvappend" "mvzip" "if" "case" "validate" "coalesce" "ifnull" "nullif" "isnull" "isnotnull"
        "null" "true" "false" "len" "length" "lower" "ltrim" "md5" "replace" "rtrim" "sha1" "sha256"
        "sha512" "substr" "tostring" "trim" "upper" "urldecode"];
    let by = separator(written);
    assert(zipped(args[0], args[1], by) == Some(
        many(
            Seq::new(
                pairs_of(args[0], args[1]),
                |i: int| Value::Str(text_in(items(args[0])[i]) + by + text_in(items(args[1])[i])),
            ),
            Ty::Str,
        ),
    ));
}

/// Its column holds that.
#[verifier::spinoff_prover]
proof fn lemma_zip_held(x: Meant, y: Meant, by: Text)
    requires
        pairs_of(x, y) <= i64::MAX,
    ensures
        ({
            let v = zip_of(x, y, by);
            &&& typed(Meant { v, ty: Ty::Str })
            &&& held_by(Kind::Str, true, v)
            &&& as_known(Kind::Str, v) == v
        }),
{
    hide(items);
    hide(text_in);
    let v = zip_of(x, y, by);
    if !(v is Missing) && !(v is List) {
        assert(listed(v) =~= seq![v]);
    }
}

/// `mvzip`, by a term that is worth what it gives.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_zip_said(
    me: Lowering,
    table: Table,
    of: Expr,
    args: Seq<Expr>,
    a: Val,
    b: Val,
    r: Val,
)
    requires
        calls_it(of, "mvzip"@, args),
        is_zipped("mvzip"@, args),
        value_said(me, table, args[0], a),
        value_said(me, table, args[1], b),
        r == (Val {
            types: Types { field: false, num: false, text: true },
            list: true,
            whole: r.whole,
            check: Check::Several,
            whole_of: None,
            kind: Kind::Str,
            term: r.term,
        }),
        plainly(r.term.formal()),
        forall|w: World, at: Scope, x: Meant, y: Meant| #[trigger]
            told_both(a, b, w, at, x, y) ==> worth(w, r.term, at, zip_of(x, y, separator(args))),
    ensures
        made_said(me, table, of, Made::Value(r)),
{
    hide(zip_of);
    hide(held_by);
    hide(typed);
    let cols = table.layout(me.elements());
    letters!["mvzip" "mvfilter" "mvmap"];
    if told_covered(cols, of) {
        lemma_zip_known(cols, of, args);
        lemma_zip_checked(of, args);
        assert forall|on: On, w: World, at: Scope| #[trigger]
            asked(me, table, on, w, at) && told_reach(on, of) implies told_val(
            r,
            w,
            at,
            given_as(r.kind, made_of(on, "mvzip"@, args)),
        ) && !(made_of(on, "mvzip"@, args).ty is Bool) by {
            let all = values_of(on, args);
            lemma_argument_taken(cols, of, "mvzip"@, args, 0);
            lemma_argument_taken(cols, of, "mvzip"@, args, 1);
            lemma_reach_part(on, of, 0);
            lemma_reach_part(on, of, 1);
            assert(told_val(a, w, at, all[0]));
            assert(told_val(b, w, at, all[1]));
            assert(told_both(a, b, w, at, all[0], all[1]));
            lemma_reach_list(on, of);
            lemma_zip_given(on, all, args);
            lemma_values(a, w, at, all[0]);
            lemma_zip_held(all[0], all[1], separator(args));
        }
    }
    lemma_call_said(me, table, of, "mvzip"@, args, r);
}

} // verus!
