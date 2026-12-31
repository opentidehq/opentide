//! `split`: the parts of a text between the places of another.
//!
//! A module gives a list of one part where the other is not in the text, and Splunk the text
//! itself. So the test asks first whether it is.
use super::called::unless;
#[cfg(verus_keep_ghost)]
use super::called_said::{
    calls_it, lemma_argument_smaller, lemma_argument_taken, lemma_call_is, lemma_held_settled,
};
#[cfg(verus_keep_ghost)]
use super::reach::{in_64, lemma_reach_part, told_reach};
use super::replaced::{alone, is_empty_text, one_or};
#[cfg(verus_keep_ghost)]
use super::replaced::{is_flat, lemma_alone, text_alone};
#[cfg(verus_keep_ghost)]
use super::sides::typed;
use super::sums::Check;
#[cfg(verus_keep_ghost)]
use super::{
    Made, Meant, asked, cut_free, made_said, told_condition, told_covered, told_known, told_made,
    told_type, told_val, types_of, value_said,
};
use super::{Types, Val, is};
use crate::called::plain_call;
#[cfg(verus_keep_ghost)]
use crate::called::{bare, comes_out, lemma_call_worth, lemma_has_text, per_text};
use crate::cast::as_a;
#[cfg(verus_keep_ghost)]
use crate::cast::as_kind;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Choice, Op, Predicate, Term};
#[cfg(verus_keep_ghost)]
use crate::made::{Reads as _, plainly};
use crate::spl::Lowering;
#[cfg(verus_keep_ghost)]
use crate::spl::compared::{lemma_asked, lemma_both, lemma_exists_one, lemma_one_text};
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::calls::lists::splits;
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::calls::{self, many, nothing, text_given};
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::values::typing::{Checked, call_type, column, function_column, known};
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::values::{Ty, call_made, chosen};
#[cfg(verus_keep_ghost)]
use crate::spl::meaning::{Layout, On, can_hold};
use crate::spl::plain::{Expr, Says};
#[cfg(verus_keep_ghost)]
use crate::spl::table::Column;
use crate::spl::table::{Kind, Table};
use crate::spl::time::characters;
#[cfg(verus_keep_ghost)]
use crate::tested::asking;
#[cfg(verus_keep_ghost)]
use crate::told::{lemma_text_worth, true_when, worth};
#[cfg(verus_keep_ghost)]
use crate::words::As;
use crate::words::Case;
#[cfg(verus_keep_ghost)]
use crate::worked::one_case;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Fate, Scope, Stop};
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{call, function, group_text};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::as_text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::{compare, on_texts};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{contains, find, fits, split, starts};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, listed, one};
use vstd::prelude::*;

/// The names of functions, letter by letter.
#[cfg(verus_keep_ghost)]
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

verus! {

/// The calls of `split` that are proved: by a text that is written and not empty. By an empty
/// one Splunk gives the characters, which is left to it.
pub(in crate::spl) open spec fn is_split(name: Text, args: Seq<Expr>) -> bool {
    &&& name == "split"@
    &&& args.len() == 2
    &&& args[1].says matches Says::Text(by) && by@.len() > 0
}

// ---- Where a text is in another
/// A text that is found is within.
proof fn lemma_find(s: Text, by: Text, from: nat)
    ensures
        find(s, by, from) is Some <==> exists|at: int|
            from <= at <= s.len() && starts(#[trigger] s.skip(at), by),
        find(s, by, from) matches Some(at) ==> at + by.len() <= s.len(),
    decreases s.len() + 1 - from,
{
    if from <= s.len() {
        if starts(s.skip(from as int), by) {
            assert(from <= from as int <= s.len());
        } else {
            lemma_find(s, by, from + 1);
        }
    }
}

/// There is one part alone where the other is not in the text.
pub(super) proof fn lemma_parts(s: Text, by: Text)
    requires
        by.len() > 0,
    ensures
        contains(s, by) <==> split(s, by).len() > 1,
        split(s, by).len() > 0,
        !contains(s, by) ==> split(s, by) == seq![s],
{
    lemma_find(s, by, 0);
    if let Some(at) = find(s, by, 0) {
        lemma_some_parts(s.skip((at + by.len()) as int), by);
    }
    if contains(s, by) {
        let at = choose|at: int| 0 <= at <= s.len() && starts(#[trigger] s.skip(at), by);
        assert(starts(s.skip(at), by));
    }
}

/// There is a part always.
proof fn lemma_some_parts(s: Text, by: Text)
    ensures
        split(s, by).len() > 0,
    decreases s.len(),
{
}

/// Whether the text of a value has another in it.
spec fn has_text(u: Value, part: Text) -> bool {
    as_text(u) matches Some(s) && contains(s, part)
}

/// How the module's test asks for it.
spec fn within_test() -> means::Test {
    asking(means::Op::Contains, Case::Exact, Some(As::Str))
}

/// One comparison says so.
#[verifier::spinoff_prover]
proof fn lemma_compare_within(e: Env, own: Map<Text, Text>, x: Value, part: Text)
    ensures
        (compare(e, own, within_test(), x, Value::Str(part)) is True) == has_text(x, part),
{
    reveal(on_texts);
    lemma_one_text(x);
}

/// The options of such a test.
proof fn lemma_within_op(op: Op)
    requires
        op matches Op::Contains(c) && c.formal() == Case::Exact.formal(),
    ensures
        forall|o: means::Op| #[trigger] crate::made::op_says(op, o) ==> o == means::Op::Contains,
        forall|c: means::Choice<Case>| #[trigger]
            crate::made::case_says(op, c) ==> c == means::Choice::Set(Case::Exact),
{
    Case::Exact.lemma_reads();
}

/// Of one value the test asks that value.
proof fn lemma_of_one(u: Value, part: Text, taken: spec_fn(Value) -> bool)
    requires
        is_flat(u),
        forall|x: Value| #[trigger] taken(x) == has_text(x, part),
    ensures
        (exists|i: int| 0 <= i < listed(one(u)).len() && taken(#[trigger] listed(one(u))[i]))
            == has_text(u, part),
{
    let all = listed(one(u));
    if !(u is Missing) {
        assert(all =~= seq![u]);
        assert(all[0] == u);
        if has_text(u, part) {
            assert(taken(all[0]));
        }
    } else if exists|i: int| 0 <= i < all.len() && taken(#[trigger] all[i]) {
        let i = choose|i: int| 0 <= i < all.len() && taken(#[trigger] all[i]);
        assert(all[i] is Missing);
    }
}

} // verus!

/// Whether a text has another in it.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, u: Value| #[trigger] worth(w, of, at, u) && is_flat(u)
            ==> true_when(w, r, at, has_text(u, part@)),
)]
fn has_within(of: Term, part: &str) -> Predicate {
    let given = Term::text(part);
    let op = Op::Contains(Choice::of(Case::Exact));
    let r = is(of, op, given);
    proof! {
        lemma_within_op(op);
        lemma_asked(r.formal(), of.formal(), op, given.formal());
        assert forall|w: World, at: Scope, u: Value| #[trigger] worth(w, of, at, u) && is_flat(u)
            implies true_when(w, r, at, has_text(u, part@)) by {
            let (e, names) = (w.env, w.module.tokenizers);
            let b = Value::Str(part@);
            lemma_text_worth(w, given, at, part@);
            lemma_both(w, at, r.formal(), of, given, op, means::Op::Contains, Case::Exact, Some(As::Str), u, b);
            let taken = |x: Value| has_text(x, part@);
            assert forall|x: Value| ((#[trigger] compare(e, names, within_test(), x, b)) is True) == taken(x) by {
                lemma_compare_within(e, names, x, part@);
            }
            lemma_exists_one(e, names, within_test(), b, u, taken);
            lemma_of_one(u, part@, taken);
        }
    }
    r
}

verus! {

/// The parts of a text as the module has them.
spec fn parts_in(s: Text, by: Text) -> Value {
    Value::List(split(s, by).map_values(|p: Text| Value::Str(p)))
}

/// `split` by a text.
#[verifier::spinoff_prover]
proof fn lemma_split(e: Env, v: Value, by: Text, inner: spec_fn(int, Value) -> Fate<Value>)
    requires
        is_flat(v),
    ensures
        call(e, means::Function::Split, seq![v, Value::Str(by)], false, inner) == Ok::<Value, Stop>(
            per_text(v, |s: Text| parts_in(s, by)),
        ),
{
    reveal(call);
    reveal(function);
    lemma_has_text(v);
    let args = seq![v, Value::Str(by)];
    let own = args.map_values(|v: Value| one(v));
    assert(own =~= seq![v, Value::Str(by)]);
    assert(own[0] == v && own[1] == Value::Str(by));
    assert(group_text(as_text(own[1])) == by);
}

} // verus!

/// The parts of a text.
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, u: Value| #[trigger] worth(w, of, at, u) && is_flat(u)
            ==> worth(w, r, at, per_text(u, |s: Text| parts_in(s, by@))),
)]
fn split_by(of: Term, by: &str) -> Term {
    let other = Term::text(by);
    proof_decl! { let ghost given = seq![of, other]; }
    proof! { letters!["split"]; lemma_split_named(); }
    let args = vec![of, other];
    proof! { assert(args@ =~= given); }
    let r = plain_call("split", args);
    proof! {
        assert forall|w: World, at: Scope, u: Value| #[trigger] worth(w, of, at, u) && is_flat(u)
            implies worth(w, r, at, per_text(u, |s: Text| parts_in(s, by@))) by {
            lemma_text_worth(w, other, at, by@);
            let values = seq![u, Value::Str(by@)];
            let out = per_text(u, |s: Text| parts_in(s, by@));
            assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
                call(w.env, means::Function::Split, values, false, inner) == Ok::<Value, Stop>(out) by {
                lemma_split(w.env, u, by@, inner);
            }
            assert(comes_out(w.env, means::Function::Split, values, out));
            assert forall|i: int| 0 <= i < given.len() implies worth(w, #[trigger] given[i], at, values[i]) by {
                assert(i == 0 || i == 1);
            }
            lemma_call_worth(w, r, means::Function::Split, given, at, values, out);
        }
    }
    r
}

verus! {

/// The function that a module calls so.
#[verifier::spinoff_prover]
proof fn lemma_split_named()
    ensures
        bare("split"@) == Some(means::Function::Split),
{
    letters!["split" "join" "size" "list" "get" "concat" "coalesce" "reverse" "list_distinct"
        "list_concat" "entries" "abs"];
}

/// What `split` gives of the text of a value.
spec fn cut_of(u: Value, by: Text) -> Value {
    match as_text(u) {
        Some(s) => if s.len() == 0 {
            Value::Missing
        } else {
            many(split(s, by).map_values(|p: Text| Value::Str(p)), Ty::Str).v
        },
        None => Value::Missing,
    }
}

/// It is what the branches of the term give.
#[verifier::spinoff_prover]
proof fn lemma_cut(u: Value, by: Text)
    requires
        is_flat(u),
        by.len() > 0,
    ensures
        cut_of(u, by) == if has_text(u, by) {
            per_text(u, |s: Text| parts_in(s, by))
        } else if as_text(u) == Some(Seq::<char>::empty()) {
            Value::Missing
        } else {
            as_kind(u, crate::words::Kind::Str, None)
        },
{
    lemma_has_text(u);
    if let Some(s) = as_text(u) {
        lemma_parts(s, by);
        let all = split(s, by).map_values(|p: Text| Value::Str(p));
        if s.len() == 0 {
            assert(s =~= Seq::empty());
            if contains(s, by) {
                let at = choose|at: int| 0 <= at <= s.len() && starts(#[trigger] s.skip(at), by);
                assert(s.skip(at).len() == 0);
            }
        } else if !contains(s, by) {
            assert(all =~= seq![Value::Str(s)]);
        }
    }
}

} // verus!

/// The parts of a text: none of an empty one, and the text where there is one alone.
#[verus_spec(r =>
    requires
        by@.len() > 0,
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, u: Value| #[trigger] worth(w, *text, at, u) && is_flat(u) && plainly(text.formal())
            ==> worth(w, r, at, cut_of(u, by@)),
)]
fn cut(text: &Term, by: &str) -> Term {
    let (first, second, third) = (text.again(), text.again(), text.again());
    proof_decl! { let ghost own = (first, second, third); }
    let within = has_within(first, by);
    let several = split_by(second, by);
    let empty = is_empty_text(text);
    let read = as_a(third, crate::words::Kind::Str, None);
    proof_decl! { let ghost bare = read; }
    let single = unless(empty, read);
    proof_decl! { let ghost other = single; }
    let r = one_or(within, several, single);
    proof! {
        assert forall|w: World, at: Scope, u: Value| #[trigger] worth(w, *text, at, u) && is_flat(u) && plainly(text.formal())
            implies worth(w, r, at, cut_of(u, by@)) by {
            assert(worth(w, own.0, at, u) && worth(w, own.1, at, u) && worth(w, own.2, at, u));
            let t = as_kind(u, crate::words::Kind::Str, None);
            let none = as_text(u) == Some(Seq::<char>::empty());
            assert(one_case(w, empty, bare, at, none, t));
            assert(one_case(w, within, several, at, has_text(u, by@), per_text(u, |s: Text| parts_in(s, by@))));
            assert(worth(w, other, at, if none { Value::Missing } else { t }));
            lemma_cut(u, by@);
        }
    }
    r
}

/// Whether a text has another in it.
#[verus_spec(r =>
    requires
        part@.len() > 0,
    ensures
        r == contains(of@, part@),
)]
fn is_within(of: &str, part: &str) -> bool {
    let (s, p) = (characters(of), characters(part));
    let mut at = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            at <= s@.len(),
            s@ == of@,
            p@ == part@,
            p@.len() > 0,
            forall|i: int| 0 <= i < at ==> !starts(#[trigger] s@.skip(i), p@),
        decreases s@.len() - at,
    ))]
    while at < s.len() {
        let mut j = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                at + j <= s@.len(),
                j <= p@.len(),
                forall|k: int| 0 <= k < j ==> s@[at + k] == #[trigger] p@[k],
            decreases p@.len() - j,
        ))]
        while j < p.len() && j < s.len() - at && s[at + j] == p[j] {
            j += 1;
        }
        if j == p.len() {
            proof! {
                assert(s@.skip(at as int).take(p@.len() as int) =~= p@);
                assert(starts(s@.skip(at as int), p@));
            }
            return true;
        }
        proof! {
            let rest = s@.skip(at as int);
            if starts(rest, p@) {
                assert(rest.take(p@.len() as int)[j as int] == p@[j as int]);
                assert(rest[j as int] == s@[at + j]);
            }
        }
        at += 1;
    }
    proof! {
        if contains(s@, p@) {
            let i = choose|i: int| 0 <= i <= s@.len() && starts(#[trigger] s@.skip(i), p@);
            assert(s@.skip(i).len() == 0);
        }
    }
    false
}

/// The type that Splunk's check gives of it: a text where both are written and there is one
/// part, for it works that out first.
#[verus_spec(r =>
    requires
        by@.len() > 0,
    ensures
        r.says() == checked_as(*of, by@),
)]
fn type_of(of: &Expr, by: &str) -> Check {
    match &of.says {
        Says::Text(text) => {
            proof! { lemma_parts(text@, by@); }
            if is_within(text, by) {
                Check::Several
            } else {
                Check::Str
            }
        }
        _ => Check::Several,
    }
}

verus! {

/// The type that Splunk's check gives of it.
spec fn checked_as(of: Expr, by: Text) -> Checked {
    match of.says {
        Says::Text(text) => if split(text@, by).len() == 1 {
            Checked::Str
        } else {
            Checked::Several
        },
        _ => Checked::Several,
    }
}

// ---- What the meaning says of a call
/// It chooses nothing, and is a function of lists alone.
#[verifier::spinoff_prover]
proof fn lemma_no_other(args: Seq<Meant>)
    ensures
        chosen("split"@, args) is None,
        calls::lists::is_one("split"@),
        !calls::texts::is_one("split"@),
        "split"@ != "mvfilter"@,
        "split"@ != "mvmap"@,
        "split"@ != "if"@,
        "split"@ != "case"@,
        "split"@ != "validate"@,
        "split"@ != "coalesce"@,
        "split"@ != "ifnull"@,
        "split"@ != "nullif"@,
        "split"@ != "null"@,
{
    letters!["isnull" "isnotnull" "if" "case" "validate" "coalesce" "ifnull" "nullif" "null" "true"
        "false" "len" "length" "lower" "upper" "trim" "ltrim" "rtrim" "substr" "replace"
        "urldecode" "md5" "sha1" "sha256" "sha512" "tostring" "mvfilter" "mvmap" "split"];
}

/// What the meaning gives of a call of it.
#[verifier::spinoff_prover]
proof fn lemma_given(on: On, args: Seq<Meant>, written: Seq<Expr>, by: Text)
    requires
        args.len() == 2,
        written.len() == 2,
        written[1].says matches Says::Text(t) && t@ == by,
        by.len() > 0,
    ensures
        call_made(on, "split"@, args, written) == splits(args[0], by),
{
    hide(splits);
    hide(chosen);
    hide(calls::texts::given);
    lemma_no_other(args);
    reveal(calls::given);
    letters!["mvcount" "mvindex" "mvjoin" "mvappend" "mvsort" "mvdedup" "mvzip" "mvfind" "split"];
}

/// What is known of it before there is a row.
#[verifier::spinoff_prover]
proof fn lemma_column(args: Seq<Expr>)
    requires
        is_split("split"@, args),
    ensures
        forall|columns: Seq<Column>, types: Seq<Checked>| #[trigger]
            function_column("split"@, columns, types, args) == column(Kind::Str, true),
{
    hide(crate::spl::meaning::values::typing::picked);
    letters!["isnull" "isnotnull" "isnum" "isint" "isstr" "like" "match" "cidrmatch" "searchmatch"
        "true" "false" "abs" "ceil" "ceiling" "floor" "ln" "sqrt" "sin" "cos" "tan" "asin" "acos"
        "atan" "len" "length" "mvcount" "tonumber" "atan2" "bit_and" "bit_or" "bit_xor" "pi" "round"
        "log" "mvfind" "now" "relative_time" "md5" "sha1" "sha256" "sha512" "tostring" "urldecode"
        "substr" "strftime" "replace" "mvjoin" "lower" "upper" "trim" "ltrim" "rtrim" "split" "in"];
}

/// What is known of a call of it, from the search alone.
#[verifier::spinoff_prover]
proof fn lemma_split_known(cols: Layout, of: Expr, args: Seq<Expr>)
    requires
        calls_it(of, "split"@, args),
        is_split("split"@, args),
    ensures
        told_known(cols, of) == column(Kind::Str, true),
{
    hide(function_column);
    hide(crate::spl::meaning::values::typing::picked);
    hide(crate::spl::meaning::values::typing::either_column);
    lemma_no_other(Seq::empty());
    lemma_column(args);
    reveal(told_known);
}

/// And its type.
#[verifier::spinoff_prover]
proof fn lemma_split_checked(of: Expr, args: Seq<Expr>, by: Text)
    requires
        calls_it(of, "split"@, args),
        args.len() == 2,
        args[1].says matches Says::Text(t) && t@ == by,
    ensures
        told_type(of) == checked_as(args[0], by),
        !told_condition(of),
{
    hide(crate::spl::meaning::values::typing::argument_refused);
    hide(crate::spl::meaning::values::typing::written_refused);
    hide(crate::spl::meaning::values::typing::takes);
    hide(split);
    lemma_no_other(Seq::empty());
    letters!["if" "case" "coalesce" "ifnull" "min" "max" "nullif" "split"];
    reveal(told_type);
    reveal(told_condition);
}

/// A value of the column.
#[verifier::spinoff_prover]
proof fn lemma_parts_held(a: Meant, by: Text)
    requires
        text_given(a) matches Some(s) ==> fits(s.len() as int + 1),
    ensures
        can_hold(column(Kind::Str, true), splits(a, by).v),
        one(splits(a, by).v) == splits(a, by).v,
        typed(splits(a, by)),
        splits(a, by).ty is Str,
{
    if let Some(s) = text_given(a) {
        if s.len() > 0 {
            lemma_few_parts(s, by);
            let all = split(s, by).map_values(|p: Text| Value::Str(p));
            lemma_some_parts(s, by);
            let v = splits(a, by).v;
            if all.len() == 1 {
                assert(listed(v) =~= seq![all[0]]);
            }
        }
    }
}

/// A text has no more parts than characters and one.
proof fn lemma_few_parts(s: Text, by: Text)
    ensures
        split(s, by).len() <= s.len() + 1,
    decreases s.len(),
{
    if let Some(at) = find(s, by, 0) {
        if by.len() > 0 && at + by.len() <= s.len() {
            lemma_few_parts(s.skip((at + by.len()) as int), by);
        }
    }
}

} // verus!

verus! {

/// Its value at a row.
#[verifier::spinoff_prover]
proof fn lemma_split_row(
    me: Lowering,
    table: Table,
    of: Expr,
    args: Seq<Expr>,
    by: Text,
    x: Val,
    r: Val,
    on: On,
    w: World,
    at: Scope,
)
    requires
        calls_it(of, "split"@, args),
        is_split("split"@, args),
        args[1].says matches Says::Text(t) && t@ == by,
        value_said(me, table, args[0], x),
        told_covered(table.layout(me.elements()), args[0]),
        asked(me, table, on, w, at),
        told_reach(on, of),
        plainly(r.term.formal()),
        forall|w: World, at: Scope, a: Meant| #[trigger]
            told_val(x, w, at, a) ==> worth(w, r.term, at, cut_of(text_alone(x, a), by)),
        r.kind is Str,
        r.list,
        r.types == types_of(Kind::Str),
        r.whole_of is None,
    ensures
        told_val(r, w, at, told_made(on, of)),
        !(told_made(on, of).ty is Bool),
{
    hide(crate::spl::meaning::values::settled);
    hide(split);
    hide(in_64);
    lemma_reach_part(on, of, 0);
    let a = told_made(on, args[0]);
    assert(told_val(x, w, at, a));
    let values = args.map_values(|e: Expr| told_made(on, e));
    assert(values[0] == a);
    lemma_given(on, values, args, by);
    lemma_no_other(values);
    lemma_call_is(on, of, "split"@, args);
    lemma_alone(x, w, at, a);
    lemma_held_text(a);
    let made = splits(a, by);
    assert(cut_of(text_alone(x, a), by) == made.v);
    lemma_parts_held(a, by);
    lemma_split_known(on.cols, of, args);
    assert(known(on.cols, of).kind == r.kind) by {
        reveal(told_known);
    }
    lemma_held_settled(on.cols, of, made, true);
}

/// The text of a value that is held is no longer than a module counts.
proof fn lemma_held_text(a: Meant)
    requires
        in_64(a),
    ensures
        text_given(a) matches Some(s) ==> fits(s.len() as int + 1),
{
}

/// A call of it, by a term that is worth what it gives.
#[verifier::spinoff_prover]
proof fn lemma_split_said(
    me: Lowering,
    table: Table,
    of: Expr,
    args: Seq<Expr>,
    by: Text,
    x: Val,
    r: Val,
)
    requires
        calls_it(of, "split"@, args),
        is_split("split"@, args),
        args[1].says matches Says::Text(t) && t@ == by,
        value_said(me, table, args[0], x),
        plainly(r.term.formal()),
        forall|w: World, at: Scope, a: Meant| #[trigger]
            told_val(x, w, at, a) ==> worth(w, r.term, at, cut_of(text_alone(x, a), by)),
        r.kind is Str,
        r.list,
        r.types == types_of(Kind::Str),
        r.whole_of is None,
        r.check.says() == checked_as(args[0], by),
    ensures
        made_said(me, table, of, Made::Value(r)),
{
    hide(split);
    let cols = table.layout(me.elements());
    if told_covered(cols, of) {
        lemma_argument_taken(cols, of, "split"@, args, 0);
        lemma_split_known(cols, of, args);
        lemma_split_checked(of, args, by);
        assert forall|on: On, w: World, at: Scope| #[trigger]
            asked(me, table, on, w, at) && told_reach(on, of) implies told_val(
            r,
            w,
            at,
            told_made(on, of),
        ) && !(told_made(on, of).ty is Bool) by {
            lemma_split_row(me, table, of, args, by, x, r, on, w, at);
        }
    }
}

} // verus!

#[verus_verify]
impl Lowering<'_> {
    /// `split(x, by)`, by a text that is written and not empty.
    #[verus_spec(r =>
        requires
            calls_it(*of, "split"@, args@),
            is_split("split"@, args@),
        ensures
            final(self).stays_but_aside(*old(self)),
            cut_free(*final(self), *old(self)) ==> made_said(*old(self), *table, *of, Made::Value(r)),
        decreases *of, 1int,
    )]
    pub(super) fn split_call(&mut self, of: &Expr, args: &[Expr], table: &Table) -> Val {
        proof_decl! { let ghost start = *self; }
        proof! { lemma_argument_smaller(*of, 0); }
        let by = match &args[1].says {
            Says::Text(by) => by.as_str(),
            _ => ",",
        };
        let value = self.value(&args[0], table);
        proof_decl! { let ghost after = *self; }
        let text = alone(&value);
        let term = cut(&text, by);
        let r = Val {
            term,
            kind: Kind::Str,
            list: true,
            types: Types::of(Kind::Str),
            check: type_of(&args[0], by),
            whole: false,
            whole_of: None,
        };
        proof! {
            assert forall|w: World, at: Scope, a: Meant| #[trigger] told_val(value, w, at, a)
                implies worth(w, r.term, at, cut_of(text_alone(value, a), by@)) by {
                lemma_alone(value, w, at, a);
                assert(worth(w, text, at, text_alone(value, a)));
            }
            if cut_free(after, start) {
                lemma_split_said(start, *table, *of, args@, by@, value, r);
            }
        }
        self.if_not_too_large(of, r, table)
    }
}
