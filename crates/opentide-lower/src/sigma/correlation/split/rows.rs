//! The proof of `split`: what the term of a key or of a counted value reads, and that the rows
//! after several splits are those before, each once for each element of each column and for each of
//! their combinations.
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::canonical::get;
use opentide_semantics::env::{Env, Fate, Scope, Stop, Table, Tuple, each, taken};
use opentide_semantics::equation::expand_is;
use opentide_semantics::form::{self, readers};
use opentide_semantics::function::{call, different, function, present};
use opentide_semantics::json as formal;
use opentide_semantics::kept_columns::lemma_over;
use opentide_semantics::meaning::{World, table, term};
use opentide_semantics::module as means;
use opentide_semantics::nodes::{expanded, longest};
use opentide_semantics::number::cast;
use opentide_semantics::spelled::{inner_of, lemma_call, nth_term};
use opentide_semantics::value::{
    Record, Text, Value as Means, column, holds, in_order, listed, one, over, value_at, with,
};
use opentide_semantics::words::{DropKeep, Fraction, Maps, OnFail};
use vstd::prelude::*;

use super::super::super::column::{
    each_json, lemma_call_each, lemma_read_twice, of_one, reads_one,
};
use super::super::super::correlated::{alike, choice, element, elements, is_place};
use super::super::super::meaning::each_read;
use super::super::given::rows::{
    alike_read, lemma_no_list, lemma_open_reads, lemma_rows_read, lemma_same_reading,
    lemma_set_row, lowered, picked,
};
use super::super::says::{is_own, same_fields, seen};
use super::super::sequence::rows::{lemma_at, lemma_find, lemma_off_below, off};
use super::super::windows::totals::lemma_element_text;
use crate::form::{Term, Unknown, Value as _};
use crate::made::nodes::{each_two, is_node, lemma_expand_says, two};
use crate::made::{
    Reads as _, call_json, each as each_term, lemma_absent, lemma_read_term, lemma_there,
    lemma_under, says_function, says_plan, says_term, term_opens, terms_say,
};
use crate::told::windowed::{lemma_reads_row, reads_row, row_with, values_of};
use crate::told::lemma_each;
use crate::words::{Case, Kind};

/// The names of keys, letter by letter.
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

verus! {

// ---- what the term reads ----
/// A value as its elements: the different ones of a list, or the only one.
pub(in super::super) open spec fn several(e: Env, v: Means) -> Means {
    if choice(e, "key_lists"@, 2) == 0 {
        match one(v) {
            Means::List(items) => Means::List(
                different(present(items.map_values(|x: Means| alike(e, x)))),
            ),
            _ => match alike(e, v) {
                Means::Missing => Means::Missing,
                x => Means::List(seq![x]),
            },
        }
    } else {
        alike(e, v)
    }
}

/// The same as a reading of a row.
pub(in super::super) open spec fn several_read(e: Env, says: spec_fn(Record) -> Means) -> spec_fn(
    Record,
) -> Means {
    |row: Record| several(e, says(row))
}

/// What a split takes as the elements of a value.
pub(in super::super) open spec fn spread(v: Means) -> Seq<Means> {
    match v {
        Means::Missing => Seq::empty(),
        _ => listed(v),
    }
}

/// They are the elements that the key has.
pub(in super::super) proof fn lemma_spread(e: Env, v: Means)
    ensures
        spread(several(e, v)) == elements(e, v),
        forall|k: int| 0 <= k < elements(e, v).len() ==> one(#[trigger] elements(e, v)[k])
            == elements(e, v)[k],
{
    let x = alike(e, v);
    reveal_with_fuel(Seq::filter, 3);
    assert(seq![x].drop_last() =~= Seq::empty());
    assert(present(seq![x]) =~= if x is Missing {
        Seq::empty()
    } else {
        seq![x]
    });
    assert forall|k: int| 0 <= k < elements(e, v).len() implies one(#[trigger] elements(e, v)[k])
        == elements(e, v)[k] by {
        lemma_element_text(e, v, k);
    }
    assert(!(x is List)) by {
        lemma_no_list(v, Kind::Str, Fraction::Cut);
    }
}

/// A call that reads each element of its one argument.
pub(in super::super) open spec fn called_each(
    name: Text,
    of: formal::Json,
    more: Seq<(Text, formal::Json)>,
) -> formal::Json {
    each_json(name, formal::Json::List(seq![of]), more)
}

/// One value as a text.
spec fn as_str() -> spec_fn(Means) -> Means {
    |a: Means| cast(a, Kind::Str, None, Fraction::Cut)
}

/// One text in small letters.
spec fn as_small() -> spec_fn(Means) -> Means {
    |a: Means| lowered(a)
}

/// Both, one after the other.
spec fn as_small_str() -> spec_fn(Means) -> Means {
    |a: Means| lowered(cast(a, Kind::Str, None, Fraction::Cut))
}

/// Each element of what a reading gives, read so.
spec fn each_of(says: spec_fn(Record) -> Means, read: spec_fn(Means) -> Means) -> spec_fn(
    Record,
) -> Means {
    |row: Record| each_read(says(row), read)
}

/// Which functions the two calls are.
proof fn lemma_each_function(
    name: Text,
    of: formal::Json,
    more: Seq<(Text, formal::Json)>,
    x: means::Term,
)
    requires
        says_term(called_each(name, of, more), x),
        name == "cast"@ && more == seq![("to"@, Kind::Str.formal())] || name == "lower"@ && more
            == seq![("case"@, Case::Ascii.formal())],
    ensures
        x matches means::Term::Call(f, xs, true) && xs.len() == 1 && says_term(of, xs[0]) && f
            == if name == "cast"@ {
            means::Function::Cast {
                to: Kind::Str,
                on_fail: means::Choice::Set(OnFail::Missing),
                unit: None,
                fraction: means::Choice::Set(Fraction::Cut),
            }
        } else {
            means::Function::Lower { case: means::Choice::Set(Case::Ascii) }
        },
{
    letters!["field" "const" "call" "choose" "bool" "scalar" "run" "param" "element" "row" "box" "open"
        "args" "lists" "each" "to" "part" "zone" "dialect" "flags" "case" "first" "on_fail" "unit" "fraction"
        "lower" "upper" "length" "substring" "concat" "trim" "replace" "capture" "split" "join" "truncate"
        "cast"];
    let args = formal::Json::List(seq![of]);
    let j = each_json(name, args, more);
    let members = j->Object_0;
    let deep = lemma_read_term(j, x);
    lemma_absent(members);
    lemma_there(members, 0);
    lemma_there(members, 1);
    lemma_there(members, 2);
    lemma_there(members, 3);
    reveal(form::term_form);
    reveal(says_term);
    reveal(form::function_form);
    let r = readers(deep);
    if name == "cast"@ {
        reveal(form::cast_form);
        assert(form::function_form(r, j) == form::cast_form(r, j));
        Kind::Str.lemma_reads();
    } else {
        reveal(form::lower_form);
        assert(form::function_form(r, j) == form::lower_form(r, j));
        Case::Ascii.lemma_reads();
    }
    let xs = x->Call_1;
    assert(terms_say(args, xs));
    assert(seq![of][0] == of);
}

/// A call of one argument that reads a row so.
proof fn lemma_called_term(
    w: World,
    f: means::Function,
    a: means::Term,
    says: spec_fn(Record) -> Means,
    out: spec_fn(Record) -> Means,
)
    requires
        reads_row(w, a, says),
        forall|row: Record, inner: spec_fn(int, Means) -> Fate<Means>| #[trigger]
            call(w.env, f, seq![says(row)], true, inner) == Ok::<Means, Stop>(out(row)),
    ensures
        reads_row(w, means::Term::Call(f, seq![a], true), out),
{
    let x = means::Term::Call(f, seq![a], true);
    assert forall|at: Scope| #[trigger] term(w, x, at) == Ok::<Means, Stop>(out(at.row)) by {
        let args = seq![a];
        let v = says(at.row);
        lemma_call(w, f, args, true, at);
        let g = nth_term(w, args, at);
        lemma_each(1, g);
        lemma_reads_row(w, a, says, at.part(0));
        assert(g(0) == Ok::<Means, Stop>(v));
        if let Ok(of) = each(1, g) {
            assert(g(0) == Ok::<Means, Stop>(of[0]));
            assert(of =~= seq![v]);
        }
        let inner = inner_of(w, f, at.part(1));
        assert(call(w.env, f, seq![says(at.row)], true, inner) == Ok::<Means, Stop>(out(at.row)));
    }
    lemma_rows_read(w, x, out);
}

/// A call of one argument that reads each of its elements.
proof fn lemma_each_term(
    w: World,
    f: means::Function,
    a: means::Term,
    says: spec_fn(Record) -> Means,
    read: spec_fn(Means) -> Means,
)
    requires
        reads_one(f),
        reads_row(w, a, says),
        forall|v: Means, inner: spec_fn(int, Means) -> Fate<Means>| #[trigger]
            of_one(w.env, f, seq![v], inner, read),
    ensures
        reads_row(w, means::Term::Call(f, seq![a], true), each_of(says, read)),
{
    let out = each_of(says, read);
    assert forall|row: Record, inner: spec_fn(int, Means) -> Fate<Means>| #[trigger]
        call(w.env, f, seq![says(row)], true, inner) == Ok::<Means, Stop>(out(row)) by {
        let v = says(row);
        assert(of_one(w.env, f, seq![v], inner, read));
        lemma_call_each(w.env, f, seq![v], inner, read);
    }
    lemma_called_term(w, f, a, says, out);
}

/// `cast` reads one value so.
proof fn lemma_casts(e: Env, v: Means, inner: spec_fn(int, Means) -> Fate<Means>)
    ensures
        of_one(
            e,
            means::Function::Cast {
                to: Kind::Str,
                on_fail: means::Choice::Set(OnFail::Missing),
                unit: None,
                fraction: means::Choice::Set(Fraction::Cut),
            },
            seq![v],
            inner,
            as_str(),
        ),
{
    let f = means::Function::Cast {
        to: Kind::Str,
        on_fail: means::Choice::Set(OnFail::Missing),
        unit: None,
        fraction: means::Choice::Set(Fraction::Cut),
    };
    assert forall|a: Means| !(a is Missing) && !(a is List) implies {
        &&& function(e, f, #[trigger] seq![v].update(0, a), inner) == Ok::<Means, Stop>(as_str()(a))
        &&& !(as_str()(a) is List)
    } by {
        reveal(function);
        lemma_no_list(a, Kind::Str, Fraction::Cut);
        assert(one(a) == a);
    }
}

/// Two readings that agree on texts read a value of texts alike.
proof fn lemma_read_same(v: Means, a: spec_fn(Means) -> Means, b: spec_fn(Means) -> Means)
    requires
        one(v) matches Means::List(items) ==> forall|i: int|
            0 <= i < items.len() ==> #[trigger] items[i] is Str,
        !(one(v) is List) ==> one(v) is Str || one(v) is Missing,
        forall|x: Means| x is Str ==> #[trigger] a(x) == b(x),
    ensures
        each_read(v, a) == each_read(v, b),
{
    if let Means::List(items) = one(v) {
        let first = items.map_values(
            |item: Means|
                if one(item) is Missing || one(item) is List {
                    Means::Missing
                } else {
                    a(one(item))
                },
        );
        let second = items.map_values(
            |item: Means|
                if one(item) is Missing || one(item) is List {
                    Means::Missing
                } else {
                    b(one(item))
                },
        );
        assert forall|i: int| 0 <= i < items.len() implies first[i] == #[trigger] second[i] by {
            let x = items[i];
            assert(x is Str);
            assert(one(x) == x);
        }
        assert(first =~= second);
        assert(each_read(v, a) == Means::List(present(first)));
        assert(each_read(v, b) == Means::List(present(second)));
    }
}

/// `lower` of each element of a value of texts.
proof fn lemma_lowers(e: Env, v: Means, inner: spec_fn(int, Means) -> Fate<Means>)
    requires
        one(v) matches Means::List(items) ==> forall|i: int|
            0 <= i < items.len() ==> #[trigger] items[i] is Str,
        !(one(v) is List) ==> one(v) is Str || one(v) is Missing,
    ensures
        call(
            e,
            means::Function::Lower { case: means::Choice::Set(Case::Ascii) },
            seq![v],
            true,
            inner,
        ) == Ok::<Means, Stop>(each_read(v, as_small())),
{
    let f = means::Function::Lower { case: means::Choice::Set(Case::Ascii) };
    let read = |a: Means| function(e, f, seq![a], inner)->Ok_0;
    assert(of_one(e, f, seq![v], inner, read)) by {
        assert forall|a: Means| !(a is Missing) && !(a is List) implies {
            &&& function(e, f, #[trigger] seq![v].update(0, a), inner) == Ok::<Means, Stop>(read(a))
            &&& !(read(a) is List)
        } by {
            assert(seq![v].update(0, a) =~= seq![a]);
            lemma_lower_gives(e, a, inner);
        }
    }
    lemma_call_each(e, f, seq![v], inner, read);
    assert forall|x: Means| x is Str implies #[trigger] read(x) == as_small()(x) by {
        lemma_lower_gives(e, x, inner);
    }
    lemma_read_same(v, read, as_small());
}

/// `lower` of one value gives a text, and that of a text is in small letters.
proof fn lemma_lower_gives(e: Env, a: Means, inner: spec_fn(int, Means) -> Fate<Means>)
    ensures
        ({
            let out = function(
                e,
                means::Function::Lower { case: means::Choice::Set(Case::Ascii) },
                seq![a],
                inner,
            );
            &&& out matches Ok(Means::Str(_))
            &&& a is Str ==> out == Ok::<Means, Stop>(lowered(a))
        }),
{
    reveal(function);
}

/// Each element of a value read as a text is a text.
proof fn lemma_read_texts(v: Means)
    ensures
        ({
            let out = one(each_read(v, as_str()));
            &&& out matches Means::List(items) ==> forall|i: int|
                0 <= i < items.len() ==> #[trigger] items[i] is Str
            &&& !(out is List) ==> out is Str || out is Missing
        }),
{
    reveal_with_fuel(one, 3);
    opentide_semantics::value::lemma_one_is_settled(v);
    let read = each_read(v, as_str());
    match one(v) {
        Means::List(items) => {
            let texts = items.map_values(
                |item: Means|
                    if one(item) is Missing || one(item) is List {
                        Means::Missing
                    } else {
                        as_str()(one(item))
                    },
            );
            assert forall|i: int| 0 <= i < texts.len() implies #[trigger] texts[i] is Str
                || texts[i] is Missing by {
                let x = one(items[i]);
                opentide_semantics::value::lemma_one_is_settled(items[i]);
                lemma_no_list(x, Kind::Str, Fraction::Cut);
            }
            lemma_texts_there(texts);
            let there = present(texts);
            assert(read == Means::List(there));
            if there.len() == 1 {
                assert(there[0] is Str);
                assert(one(read) == there[0]);
            } else {
                assert(one(read) == read);
            }
        },
        Means::Missing => {},
        a => {
            lemma_no_list(a, Kind::Str, Fraction::Cut);
            assert(read == as_str()(a));
        },
    }
}

/// Two values that are one have the same elements, where a list has no lists.
proof fn lemma_same_listed(a: Means, b: Means)
    requires
        one(a) == one(b),
        !(a is Missing),
        !(b is Missing),
        a matches Means::List(xs) ==> forall|i: int| 0 <= i < xs.len() ==> #[trigger] xs[i] is Str,
        b matches Means::List(ys) ==> forall|i: int| 0 <= i < ys.len() ==> #[trigger] ys[i] is Str,
    ensures
        listed(a) == listed(b),
{
    reveal_with_fuel(one, 3);
    if let Means::List(xs) = a {
        if xs.len() == 1 {
            assert(xs[0] is Str);
            assert(xs =~= seq![xs[0]]);
        }
    }
    if let Means::List(ys) = b {
        if ys.len() == 1 {
            assert(ys[0] is Str);
            assert(ys =~= seq![ys[0]]);
        }
    }
}

/// What is there of the texts of some values is texts.
proof fn lemma_texts_there(of: Seq<Means>)
    requires
        forall|i: int| 0 <= i < of.len() ==> #[trigger] of[i] is Str || of[i] is Missing,
    ensures
        forall|i: int| 0 <= i < present(of).len() ==> #[trigger] present(of)[i] is Str,
{
    let there = |v: Means| !(v is Missing);
    assert forall|i: int| 0 <= i < present(of).len() implies #[trigger] present(of)[i] is Str by {
        let v = present(of)[i];
        assert(present(of).contains(v));
        of.lemma_filter_contains_rev(there, v);
        let k = choose|k: int| 0 <= k < of.len() && of[k] == v;
        assert(of[k] is Str || of[k] is Missing);
        of.lemma_filter_pred(there, i);
    }
}

/// The elements of a value, read as they are compared.
proof fn lemma_each_alike(e: Env, v: Means)
    ensures
        ({
            let plain = each_read(v, as_str());
            let read = if choice(e, "key_case"@, 2) == 0 {
                plain
            } else {
                each_read(plain, as_small())
            };
            &&& one(v) matches Means::List(items) ==> !(read is Missing) && listed(read) == present(
                items.map_values(|x: Means| alike(e, x)),
            )
            &&& !(one(v) is List) ==> read == alike(e, v)
        }),
{
    let plain = each_read(v, as_str());
    let small = choice(e, "key_case"@, 2) == 1;
    let how = if small {
        as_small_str()
    } else {
        as_str()
    };
    let both = each_read(v, how);
    assert forall|a: Means| !(a is Missing) && !(a is List) implies (#[trigger] as_str()(a) is Str
        || as_str()(a) is Missing) by {
        lemma_no_list(a, Kind::Str, Fraction::Cut);
        assert(one(a) == a);
    }
    opentide_semantics::value::lemma_one_is_settled(v);
    match one(v) {
        Means::List(items) => {
            let texts = items.map_values(|x: Means| alike(e, x));
            let each = items.map_values(
                |item: Means|
                    if one(item) is Missing || one(item) is List {
                        Means::Missing
                    } else {
                        how(one(item))
                    },
            );
            assert forall|i: int| 0 <= i < items.len() implies texts[i] == each[i] && (
            texts[i] is Str || texts[i] is Missing) by {
                let x = items[i];
                opentide_semantics::value::lemma_one_is_settled(x);
                lemma_no_list(x, Kind::Str, Fraction::Cut);
            }
            assert(texts =~= each);
            lemma_texts_there(texts);
            assert(both == Means::List(present(texts)));
            if small {
                lemma_read_twice(v, as_str(), as_small(), as_small_str());
                let twice = each_read(plain, as_small());
                assert(one(twice) == one(both));
                let first = items.map_values(
                    |item: Means|
                        if one(item) is Missing || one(item) is List {
                            Means::Missing
                        } else {
                            as_str()(one(item))
                        },
                );
                assert forall|i: int| 0 <= i < first.len() implies #[trigger] first[i] is Str
                    || first[i] is Missing by {}
                lemma_texts_there(first);
                assert(plain == Means::List(present(first)));
                lemma_small_texts(present(first));
                lemma_same_listed(twice, both);
            }
        },
        Means::Missing => {
            lemma_no_list(v, Kind::Str, Fraction::Cut);
        },
        a => {
            lemma_no_list(v, Kind::Str, Fraction::Cut);
            assert(plain == as_str()(a));
        },
    }
}

/// Some texts in small letters are texts.
proof fn lemma_small_texts(of: Seq<Means>)
    requires
        forall|i: int| 0 <= i < of.len() ==> #[trigger] of[i] is Str,
    ensures
        !(each_read(Means::List(of), as_small()) is Missing),
        each_read(Means::List(of), as_small()) matches Means::List(ys) ==> forall|i: int|
            0 <= i < ys.len() ==> #[trigger] ys[i] is Str,
{
    reveal_with_fuel(one, 3);
    if of.len() == 1 {
        assert(of[0] is Str);
        assert(one(Means::List(of)) == of[0]);
    } else {
        let made = of.map_values(
            |item: Means|
                if one(item) is Missing || one(item) is List {
                    Means::Missing
                } else {
                    as_small()(one(item))
                },
        );
        assert forall|i: int| 0 <= i < made.len() implies #[trigger] made[i] is Str
            || made[i] is Missing by {
            assert(of[i] is Str);
        }
        lemma_texts_there(made);
        assert(one(Means::List(of)) == Means::List(of));
    }
}

/// A call of `list_distinct` is one.
proof fn lemma_distinct_function(args: formal::Json, f: means::Function)
    requires
        says_function(call_json("list_distinct"@, args), f),
    ensures
        f == means::Function::ListDistinct,
{
    letters!["lower" "upper" "length" "substring" "concat" "trim" "replace" "capture" "split" "join"
        "truncate" "cast" "add" "subtract" "multiply" "divide" "modulo" "abs" "floor" "ceil" "sqrt"
        "log" "pow" "round" "least" "greatest" "coalesce" "bin" "date_diff" "date_part"
        "format_time" "parse_time" "format_number" "parse_json" "to_json" "get" "list" "size"
        "list_distinct" "call" "args"];
    reveal(says_function);
    reveal(form::function_form);
    reveal_with_fuel(opentide_semantics::canonical::member, 3);
    let j = call_json("list_distinct"@, args);
    let of = j->Object_0;
    assert(of.drop_last().drop_last() =~= Seq::empty());
    assert(get(j, "call"@) == Some(formal::Json::Str("list_distinct"@)));
}

/// The different elements of what a term reads.
proof fn lemma_distinct(
    w: World,
    a: means::Term,
    f: means::Function,
    args: formal::Json,
    says: spec_fn(Record) -> Means,
    out: spec_fn(Record) -> Means,
)
    requires
        says_function(call_json("list_distinct"@, args), f),
        reads_row(w, a, says),
        forall|row: Record| #[trigger]
            out(row) == match says(row) {
                Means::Missing => Means::Missing,
                v => Means::List(different(listed(v))),
            },
    ensures
        reads_row(w, means::Term::Call(f, seq![a], false), out),
{
    let x = means::Term::Call(f, seq![a], false);
    lemma_distinct_function(args, f);
    assert forall|at: Scope| #[trigger] term(w, x, at) == Ok::<Means, Stop>(out(at.row)) by {
        let v = says(at.row);
        lemma_reads_row(w, a, says, at.part(0));
        super::super::given::rows::lemma_call_one(w, f, a, at, v);
        reveal(call);
        reveal(function);
        let args = seq![v];
        if v is Missing {
            assert(args[0] is Missing);
        }
        assert(out(at.row) == out(at.row));
    }
    lemma_rows_read(w, x, out);
}

/// The term of a key reads its elements.
pub(in super::super) proof fn lemma_several(
    w: World,
    whys: (Unknown, Unknown),
    of: formal::Json,
    texts: (formal::Json, formal::Json, formal::Json),
    made: (Seq<Term>, Term, Term),
    says: spec_fn(Record) -> Means,
    x: means::Term,
)
    requires
        whys.0.name() == "sigma:"@ + "key_case"@,
        whys.1.name() == "sigma:"@ + "key_lists"@,
        texts.0 == called_each("cast"@, of, seq![("to"@, Kind::Str.formal())]),
        texts.1 == called_each("cast"@, of, seq![("to"@, Kind::Str.formal())]),
        texts.2 == formal::Json::Object(
            seq![
                ("call"@, formal::Json::Str("lower"@)),
                ("args"@, formal::Json::List(seq![texts.1])),
            ] + seq![
                ("lists"@, formal::Json::Str("each"@)),
                ("case"@, Case::Ascii.formal()),
            ],
        ),
        made.0.len() == 1,
        forall|y: means::Term| #[trigger]
            says_term(made.0[0].formal(), y) ==> (y matches means::Term::Open(o) && term_opens(
                o,
                whys.0,
                texts.0,
                texts.2,
            )),
        forall|y: means::Term| #[trigger]
            says_term(made.1.formal(), y) ==> (y matches means::Term::Call(f, xs, false)
                && terms_say(each_term(made.0), xs) && says_function(
                call_json("list_distinct"@, each_term(made.0)),
                f,
            )),
        x matches means::Term::Open(o) && term_opens(
            o,
            whys.1,
            made.1.formal(),
            made.2.formal(),
        ),
        forall|y: means::Term| #[trigger] says_term(of, y) ==> reads_row(w, y, says),
        forall|y: means::Term| #[trigger]
            says_term(made.2.formal(), y) ==> reads_row(w, y, alike_read(w.env, says)),
    ensures
        reads_row(w, x, several_read(w.env, says)),
{
    let e = w.env;
    let plain = each_of(says, as_str());
    let small = each_of(plain, as_small());
    let to = seq![("to"@, Kind::Str.formal())];
    let case = seq![("case"@, Case::Ascii.formal())];
    assert forall|y: means::Term| #[trigger] says_term(texts.0, y) implies reads_row(
        w,
        y,
        plain,
    ) by {
        lemma_each_function("cast"@, of, to, y);
        let a = (y->Call_1)[0];
        assert(y->Call_1 =~= seq![a]);
        assert forall|v: Means, inner: spec_fn(int, Means) -> Fate<Means>| #[trigger]
            of_one(e, y->Call_0, seq![v], inner, as_str()) by {
            lemma_casts(e, v, inner);
        }
        lemma_each_term(w, y->Call_0, a, says, as_str());
    }
    assert(texts.2->Object_0 =~= called_each("lower"@, texts.1, case)->Object_0);
    assert forall|y: means::Term| #[trigger] says_term(texts.2, y) implies reads_row(
        w,
        y,
        small,
    ) by {
        assert("lower"@ != "cast"@) by {
            letters!["lower" "cast"];
        }
        lemma_each_function("lower"@, texts.1, case, y);
        let a = (y->Call_1)[0];
        assert(y->Call_1 =~= seq![a]);
        assert(says_term(texts.0, a));
        assert forall|row: Record, inner: spec_fn(int, Means) -> Fate<Means>| #[trigger]
            call(e, y->Call_0, seq![plain(row)], true, inner) == Ok::<Means, Stop>(small(row)) by {
            lemma_read_texts(says(row));
            lemma_lowers(e, plain(row), inner);
        }
        lemma_called_term(w, y->Call_0, a, plain, small);
    }
    let read = picked(e, "key_case"@, plain, small);
    let split = |row: Record|
        match read(row) {
            Means::Missing => Means::Missing,
            v => Means::List(different(listed(v))),
        };
    assert forall|y: means::Term| #[trigger] says_term(made.1.formal(), y) implies reads_row(
        w,
        y,
        split,
    ) by {
        let a = (y->Call_1)[0];
        let all = each_term(made.0)->List_0;
        assert(all.len() == 1 && all[0] == made.0[0].formal());
        assert(says_term(all[0], a));
        assert(y->Call_1 =~= seq![a]);
        lemma_open_reads(w, whys.0, "key_case"@, texts.0, texts.2, plain, small, a);
        lemma_distinct(w, a, y->Call_0, each_term(made.0), read, split);
    }
    let alone = alike_read(e, says);
    lemma_open_reads(
        w,
        whys.1,
        "key_lists"@,
        made.1.formal(),
        made.2.formal(),
        split,
        alone,
        x,
    );
    let out = picked(e, "key_lists"@, split, alone);
    assert forall|row: Record| #[trigger] out(row) == several_read(e, says)(row) by {
        let v = says(row);
        lemma_each_alike(e, v);
        if !(one(v) is List) {
            lemma_no_list(v, Kind::Str, Fraction::Cut);
            let t = alike(e, v);
            assert(read(row) == t);
            if !(t is Missing) {
                assert(listed(t) == seq![t]);
                lemma_different_one(t);
            }
        }
    }
    lemma_same_reading(w, x, out, several_read(e, says));
}

/// One value is one that is different.
proof fn lemma_different_one(v: Means)
    ensures
        different(seq![v]) == seq![v],
{
    reveal_with_fuel(different, 2);
    assert(seq![v].drop_last() =~= Seq::empty());
    assert(Seq::empty().push(v) =~= seq![v]);
}

// ---- one split ----
/// A column that is split, and the one that numbers its elements.
pub(in super::super) ghost struct Part {
    pub column: Text,
    pub index: Option<Text>,
}

/// Whether a plan is another one split by a column.
pub(in super::super) open spec fn splits_one(q: means::Plan, p: means::Plan, part: Part) -> bool {
    p matches means::Plan::Expand { input, columns, index, missing, empty, maps } && {
        &&& *input == q
        &&& columns == seq![(part.column, part.column)]
        &&& index == part.index
        &&& missing == means::Choice::Set(DropKeep::Keep)
        &&& empty == means::Choice::Set(DropKeep::Keep)
        &&& maps == means::Choice::Set(Maps::One)
    }
}

/// What the node is read as.
pub(in super::super) proof fn lemma_node(
    j: formal::Json,
    from: formal::Json,
    columns: Seq<(String, String)>,
    part: Part,
    p: means::Plan,
)
    requires
        says_plan(j, p),
        columns.len() == 1,
        columns[0].0@ == part.column,
        columns[0].1@ == part.column,
        is_node(
            j,
            "expand"@,
            seq![("input"@, from), ("columns"@, each_two(columns))] + (match part.index {
                Some(name) => seq![("index"@, formal::Json::Str(name))],
                None => Seq::empty(),
            }) + seq![
                ("missing"@, DropKeep::Keep.formal()),
                ("empty"@, DropKeep::Keep.formal()),
                ("maps"@, Maps::One.formal()),
            ],
        ),
    ensures
        p matches means::Plan::Expand { input, .. } && says_plan(from, *input) && splits_one(
            *input,
            p,
            part,
        ),
{
    letters!["node" "input" "columns" "index" "missing" "empty" "maps"];
    let more = match part.index {
        Some(name) => seq![("index"@, formal::Json::Str(name))],
        None => Seq::empty(),
    };
    let members = seq![("node"@, formal::Json::Str("expand"@))] + (seq![
        ("input"@, from),
        ("columns"@, each_two(columns)),
    ] + more + seq![
        ("missing"@, DropKeep::Keep.formal()),
        ("empty"@, DropKeep::Keep.formal()),
        ("maps"@, Maps::One.formal()),
    ]);
    let n = more.len() as int;
    lemma_under(members, "node"@, 0);
    lemma_under(members, "input"@, 1);
    lemma_under(members, "columns"@, 2);
    lemma_under(members, "index"@, if n == 1 { 3 } else { -1 });
    lemma_under(members, "missing"@, 3 + n);
    lemma_under(members, "empty"@, 4 + n);
    lemma_under(members, "maps"@, 5 + n);
    assert(get(j, "node"@) == opentide_semantics::canonical::member(members, "node"@));
    assert(get(j, "input"@) == opentide_semantics::canonical::member(members, "input"@));
    assert(get(j, "columns"@) == opentide_semantics::canonical::member(members, "columns"@));
    assert(get(j, "index"@) == opentide_semantics::canonical::member(members, "index"@));
    assert(get(j, "missing"@) == opentide_semantics::canonical::member(members, "missing"@));
    assert(get(j, "empty"@) == opentide_semantics::canonical::member(members, "empty"@));
    assert(get(j, "maps"@) == opentide_semantics::canonical::member(members, "maps"@));
    lemma_expand_says(j, p);
    DropKeep::Keep.lemma_reads();
    Maps::One.lemma_reads();
    let read = p->Expand_columns;
    let written = each_two(columns)->List_0;
    assert(written.len() == 1);
    assert(written[0] == two(columns[0]));
    crate::made::nodes::lemma_two_names(columns);
    assert(read =~= seq![(part.column, part.column)]);
}

// ---- the row of one element ----
/// The row of one element of a column: what is at a place, or nothing, and its number.
pub(in super::super) open spec fn one_row(part: Part, row: Record, at: int) -> Record {
    let all = spread(column(Means::Map(row), part.column));
    let v = if at < all.len() {
        one(all[at])
    } else {
        Means::Missing
    };
    let made = with(row, part.column, v);
    match part.index {
        Some(name) => with(made, name, Means::Int(at)),
        None => made,
    }
}

/// A row gives one for each element, or one where there are none.
proof fn lemma_expanded(t: Tuple, part: Part)
    ensures
        ({
            let out = expanded(
                t,
                seq![(part.column, part.column)],
                part.index,
                DropKeep::Keep,
                DropKeep::Keep,
                Maps::One,
            );
            let all = spread(column(Means::Map(t.row), part.column));
            &&& forall|i: int| 0 <= i < out.len() <==> is_place(all, i)
            &&& forall|i: int|
                0 <= i < out.len() ==> #[trigger] out[i] == (Tuple {
                    row: one_row(part, t.row, i),
                    ..t
                })
        }),
{
    let columns = seq![(part.column, part.column)];
    let out = expanded(t, columns, part.index, DropKeep::Keep, DropKeep::Keep, Maps::One);
    let v = column(Means::Map(t.row), part.column);
    let all = spread(v);
    let values = columns.map_values(|c: (Text, Text)| column(Means::Map(t.row), c.0));
    let lists = values.map_values(
        |v: Means|
            match v {
                Means::Missing => Seq::empty(),
                Means::Map(r) => if Maps::One is Entries {
                    r.map_values(|x: (Text, Means)| Means::Map(seq![x]))
                } else {
                    seq![v]
                },
                _ => listed(v),
            },
    );
    assert(values =~= seq![v]);
    assert(lists =~= seq![all]);
    reveal_with_fuel(longest, 2);
    assert(lists.drop_last() =~= Seq::empty());
    assert(longest(lists) == all.len());
    assert(out.len() == if all.len() == 0 {
        1
    } else {
        all.len()
    });
    assert forall|i: int| 0 <= i < out.len() implies #[trigger] out[i] == (Tuple {
        row: one_row(part, t.row, i),
        ..t
    }) by {
        let x = if i < all.len() {
            one(all[i])
        } else {
            Means::Missing
        };
        let new = Seq::new(
            columns.len(),
            |c: int|
                (
                    columns[c].1,
                    if i < lists[c].len() {
                        one(lists[c][i])
                    } else {
                        Means::Missing
                    },
                ),
        );
        assert(new =~= seq![(part.column, x)]);
        lemma_over_one(t.row, part.column, x);
    }
}

/// One value over a record.
proof fn lemma_over_one(row: Record, name: Text, v: Means)
    ensures
        over(row, seq![(name, v)]) == with(row, name, v),
{
    reveal_with_fuel(over, 2);
    assert(seq![(name, v)].drop_last() =~= Seq::empty());
}

// ---- the rows after several splits ----
/// The row of one element of each of some columns, split one after the other.
pub(in super::super) open spec fn split_row(parts: Seq<Part>, row: Record, pick: Seq<int>) -> Record
    decreases parts.len(),
{
    if parts.len() == 0 {
        row
    } else {
        one_row(parts.last(), split_row(parts.drop_last(), row, pick.drop_last()), pick.last())
    }
}

/// Whether there are those elements.
pub(in super::super) open spec fn fits(parts: Seq<Part>, row: Record, pick: Seq<int>) -> bool
    decreases parts.len(),
{
    if parts.len() == 0 {
        true
    } else {
        let mid = split_row(parts.drop_last(), row, pick.drop_last());
        &&& fits(parts.drop_last(), row, pick.drop_last())
        &&& is_place(spread(column(Means::Map(mid), parts.last().column)), pick.last())
    }
}

/// Which row each of the split ones is of, and which elements it has.
pub(in super::super) ghost struct Split {
    pub from: Seq<int>,
    pub at: Seq<Seq<int>>,
}

/// Whether the rows of `b` are those of `a`, each once with each of its elements.
pub(in super::super) open spec fn is_split(
    parts: Seq<Part>,
    a: Table,
    b: Table,
    split: Split,
) -> bool {
    &&& split.from.len() == b.len()
    &&& split.at.len() == b.len()
    &&& forall|j: int|
        0 <= j < b.len() ==> {
            let t = a[split.from[j]];
            &&& 0 <= split.from[j] < a.len()
            &&& split.at[j].len() == parts.len()
            &&& fits(parts, t.row, split.at[j])
            &&& #[trigger] b[j] == Tuple { row: split_row(parts, t.row, split.at[j]), ..t }
        }
    &&& forall|i: int, pick: Seq<int>|
        0 <= i < a.len() && pick.len() == parts.len() && #[trigger] fits(parts, a[i].row, pick)
            ==> has_pick(split, i, pick)
    &&& forall|j: int, k: int|
        0 <= j < k < b.len() && split.from[j] == split.from[k] ==> #[trigger] split.at[j]
            != #[trigger] split.at[k]
}

/// Whether one of the rows is of that row with those elements.
pub(in super::super) open spec fn has_pick(split: Split, i: int, pick: Seq<int>) -> bool {
    exists|j: int|
        0 <= j < split.at.len() && split.from[j] == i && #[trigger] split.at[j] == pick
}

/// No split leaves the rows as they are.
proof fn lemma_no_split(a: Table)
    ensures
        is_split(
            Seq::empty(),
            a,
            a,
            Split { from: Seq::new(a.len(), |j: int| j), at: Seq::new(a.len(), |j: int| Seq::empty()) },
        ),
{
    let split = Split {
        from: Seq::new(a.len(), |j: int| j),
        at: Seq::new(a.len(), |j: int| Seq::<int>::empty()),
    };
    assert forall|i: int, pick: Seq<int>|
        0 <= i < a.len() && pick.len() == 0 && #[trigger] fits(
            Seq::empty(),
            a[i].row,
            pick,
        ) implies has_pick(split, i, pick) by {
        assert(split.at[i] =~= pick);
    }
}

/// The rows of each row that is split once more.
spec fn opened(part: Part) -> spec_fn(Tuple) -> Table {
    |t: Tuple|
        expanded(
            t,
            seq![(part.column, part.column)],
            part.index,
            DropKeep::Keep,
            DropKeep::Keep,
            Maps::One,
        )
}

/// One split more.
#[verifier::spinoff_prover]
proof fn lemma_split_more(
    parts: Seq<Part>,
    part: Part,
    a: Table,
    b: Table,
    split: Split,
) -> (more: Split)
    requires
        is_split(parts, a, b, split),
    ensures
        is_split(parts.push(part), a, b.map_values(opened(part)).flatten(), more),
{
    let all = parts.push(part);
    assert(all.drop_last() =~= parts);
    let blocks = b.map_values(opened(part));
    let c = blocks.flatten();
    let found = |p: int|
        choose|f: (int, int)|
            0 <= f.0 < blocks.len() && 0 <= f.1 < blocks[f.0].len() && #[trigger] off(blocks, f.0)
                + f.1 == p;
    let more = Split {
        from: Seq::new(c.len(), |p: int| split.from[found(p).0]),
        at: Seq::new(c.len(), |p: int| split.at[found(p).0].push(found(p).1)),
    };
    assert forall|p: int| 0 <= p < c.len() implies {
        let f = #[trigger] found(p);
        &&& 0 <= f.0 < blocks.len()
        &&& 0 <= f.1 < blocks[f.0].len()
        &&& off(blocks, f.0) + f.1 == p
        &&& c[p] == blocks[f.0][f.1]
    } by {
        let f = lemma_find(blocks, p);
        assert(off(blocks, f.0) + f.1 == p);
        let g = found(p);
        lemma_at(blocks, g.0, g.1);
    }
    assert forall|p: int| 0 <= p < c.len() implies {
        let t = a[more.from[p]];
        &&& 0 <= more.from[p] < a.len()
        &&& more.at[p].len() == all.len()
        &&& fits(all, t.row, more.at[p])
        &&& #[trigger] c[p] == Tuple { row: split_row(all, t.row, more.at[p]), ..t }
    } by {
        let (m, i) = found(p);
        assert(b[m] == b[m]);
        lemma_expanded(b[m], part);
        assert(more.at[p].drop_last() =~= split.at[m]);
        assert(more.at[p].last() == i);
        assert(blocks[m] == opened(part)(b[m]));
    }
    assert forall|i: int, pick: Seq<int>|
        0 <= i < a.len() && pick.len() == all.len() && #[trigger] fits(
            all,
            a[i].row,
            pick,
        ) implies has_pick(more, i, pick) by {
        let less = pick.drop_last();
        assert(fits(parts, a[i].row, less));
        assert(has_pick(split, i, less));
        let m = choose|m: int|
            0 <= m < split.at.len() && split.from[m] == i && #[trigger] split.at[m] == less;
        assert(b[m] == b[m]);
        lemma_expanded(b[m], part);
        assert(blocks[m] == opened(part)(b[m]));
        lemma_at(blocks, m, pick.last());
        let p = off(blocks, m) + pick.last();
        lemma_one_place(blocks, found(p), (m, pick.last()));
        assert(more.at[p] =~= pick);
    }
    assert forall|j: int, k: int|
        0 <= j < k < c.len() && more.from[j] == more.from[k] implies #[trigger] more.at[j]
        != #[trigger] more.at[k] by {
        if more.at[j] == more.at[k] {
            let (f, g) = (found(j), found(k));
            assert(more.at[j].drop_last() =~= split.at[f.0]);
            assert(more.at[k].drop_last() =~= split.at[g.0]);
            assert(more.at[j].last() == f.1);
            assert(more.at[k].last() == g.1);
            if f.0 < g.0 {
                assert(split.at[f.0] != split.at[g.0]);
            } else if g.0 < f.0 {
                assert(split.at[g.0] != split.at[f.0]);
            }
        }
    }
    more
}

/// A place among all is one place in one block.
proof fn lemma_one_place<T>(of: Seq<Seq<T>>, a: (int, int), b: (int, int))
    requires
        0 <= a.0 < of.len(),
        0 <= a.1 < of[a.0].len(),
        0 <= b.0 < of.len(),
        0 <= b.1 < of[b.0].len(),
        off(of, a.0) + a.1 == off(of, b.0) + b.1,
    ensures
        a == b,
{
    if a.0 < b.0 {
        lemma_off_below(of, a.0, b.0);
    } else if b.0 < a.0 {
        lemma_off_below(of, b.0, a.0);
    }
}

// ---- the plans ----
/// Whether a plan is another one split by some columns, one after the other.
pub(in super::super) open spec fn splits(q: means::Plan, p: means::Plan, parts: Seq<Part>) -> bool
    decreases parts.len(),
{
    if parts.len() == 0 {
        p == q
    } else {
        p matches means::Plan::Expand { input, .. } && splits_one(*input, p, parts.last())
            && splits(q, *input, parts.drop_last())
    }
}

/// Whether a table is that of `q` so split.
pub(in super::super) open spec fn has_split(
    parts: Seq<Part>,
    from: Fate<Table>,
    made: Fate<Table>,
) -> bool {
    match from {
        Err(stop) => made == Err::<Table, Stop>(stop),
        Ok(a) => made matches Ok(b) && exists|split: Split| #[trigger] is_split(parts, a, b, split),
    }
}

/// A table that is split is one that has the split.
proof fn lemma_has_split(parts: Seq<Part>, a: Table, b: Table, split: Split)
    requires
        is_split(parts, a, b, split),
    ensures
        has_split(parts, Ok::<Table, Stop>(a), Ok::<Table, Stop>(b)),
{
    let from = Ok::<Table, Stop>(a);
    let made = Ok::<Table, Stop>(b);
    assert(made matches Ok(found) && found == b);
    assert(from matches Ok(found) && found == a);
    assert(exists|s: Split| #[trigger] is_split(parts, a, b, s));
}

/// Such a plan has that table.
pub(in super::super) proof fn lemma_splits(
    w: World,
    q: means::Plan,
    p: means::Plan,
    parts: Seq<Part>,
    at: Scope,
) -> (below: Scope)
    requires
        splits(q, p, parts),
    ensures
        has_split(parts, table(w, q, below), table(w, p, at)),
    decreases parts.len(),
{
    if parts.len() == 0 {
        if let Ok(a) = table(w, q, at) {
            lemma_no_split(a);
            assert(parts =~= Seq::empty());
        }
        at
    } else {
        let mid = *p->Expand_input;
        let part = parts.last();
        let less = parts.drop_last();
        let below = lemma_splits(w, q, mid, less, at.part(0));
        expand_is(w, p, at);
        if let Ok(a) = table(w, q, below) {
            let b = table(w, mid, at.part(0))->Ok_0;
            let split = choose|split: Split| #[trigger] is_split(less, a, b, split);
            assert(table(w, mid, at.part(0)) == Ok::<Table, Stop>(b));
            assert(is_split(less, a, b, split));
            let more = lemma_split_more(less, part, a, b, split);
            assert(less.push(part) =~= parts);
            let each = |t: Tuple|
                expanded(
                    t,
                    p->Expand_columns,
                    p->Expand_index,
                    taken(w.env, p->Expand_missing),
                    taken(w.env, p->Expand_empty),
                    taken(w.env, p->Expand_maps),
                );
            assert(b.map_values(each) =~= b.map_values(opened(part)));
            let c = b.map_values(opened(part)).flatten();
            assert(p is Expand);
            assert(table(w, p, at) == Ok::<Table, Stop>(b.map_values(each).flatten()));
            assert(table(w, p, at) == Ok::<Table, Stop>(c));
            assert(is_split(parts, a, c, more));
            assert(table(w, q, below) == Ok::<Table, Stop>(a));
            lemma_has_split(parts, a, c, more);
        } else {
            let stop = table(w, q, below)->Err_0;
            assert(table(w, q, below) == Err::<Table, Stop>(stop));
            assert(table(w, mid, at.part(0)) == Err::<Table, Stop>(stop));
            assert(table(w, p, at) == Err::<Table, Stop>(stop));
        }
        below
    }
}

/// Whether a draft is of the plan of another one so split.
pub(in super::super) open spec fn split_from(
    from: formal::Json,
    made: formal::Json,
    parts: Seq<Part>,
) -> bool {
    forall|p: means::Plan| #[trigger]
        says_plan(made, p) ==> exists|q: means::Plan| #[trigger]
            says_plan(from, q) && splits(q, p, parts)
}

/// Whether it is split once more.
pub(in super::super) open spec fn one_more(
    from: formal::Json,
    made: formal::Json,
    part: Part,
) -> bool {
    forall|p: means::Plan| #[trigger]
        says_plan(made, p) ==> exists|q: means::Plan| #[trigger]
            says_plan(from, q) && splits_one(q, p, part)
}

/// A draft is of its own plan, split by nothing.
pub(in super::super) proof fn lemma_unsplit(from: formal::Json)
    ensures
        split_from(from, from, Seq::empty()),
{
    assert forall|p: means::Plan| #[trigger] says_plan(from, p) implies exists|q: means::Plan|
     #[trigger] says_plan(from, q) && splits(q, p, Seq::empty()) by {
        assert(says_plan(from, p) && splits(p, p, Seq::empty()));
    }
}

/// And of one split more.
pub(in super::super) proof fn lemma_split_from(
    from: formal::Json,
    mid: formal::Json,
    made: formal::Json,
    parts: Seq<Part>,
    part: Part,
)
    requires
        split_from(from, mid, parts),
        one_more(mid, made, part),
    ensures
        split_from(from, made, parts.push(part)),
{
    let all = parts.push(part);
    assert(all.drop_last() =~= parts);
    assert forall|p: means::Plan| #[trigger] says_plan(made, p) implies exists|q: means::Plan|
     #[trigger] says_plan(from, q) && splits(q, p, all) by {
        let m = choose|m: means::Plan| #[trigger] says_plan(mid, m) && splits_one(m, p, part);
        let q = choose|q: means::Plan| #[trigger] says_plan(from, q) && splits(q, m, parts);
        assert(says_plan(from, q) && splits(q, p, all));
    }
}

// ---- what a split row has ----
/// Whether a name is one that a split sets.
pub(in super::super) open spec fn sets(part: Part, name: Text) -> bool {
    part.column == name || part.index == Some(name)
}

/// Whether some splits set columns of a correlation's own, each once.
pub(in super::super) open spec fn are_apart(parts: Seq<Part>) -> bool {
    &&& forall|i: int, name: Text|
        0 <= i < parts.len() && #[trigger] sets(parts[i], name) ==> is_own(name)
    &&& forall|i: int| 0 <= i < parts.len() ==> (#[trigger] parts[i]).index != Some(parts[i].column)
    &&& forall|i: int, j: int, name: Text|
        0 <= i < parts.len() && 0 <= j < parts.len() && #[trigger] sets(parts[i], name)
            && #[trigger] sets(parts[j], name) ==> i == j
}

/// The element that a split takes.
pub(in super::super) open spec fn taken_at(all: Seq<Means>, at: int) -> Means {
    if at < all.len() {
        one(all[at])
    } else {
        Means::Missing
    }
}

/// A record with one of a correlation's own columns set.
pub(in super::super) proof fn lemma_own_set(row: Record, name: Text, v: Means)
    requires
        in_order(row),
        is_own(name),
    ensures
        in_order(with(row, name, v)),
        same_fields(row, with(row, name, v)),
        forall|c: Text| #[trigger]
            holds(with(row, name, v), c) == (c == name || holds(row, c)),
        forall|c: Text| #[trigger]
            value_at(with(row, name, v), c) == if c == name {
                v
            } else {
                value_at(row, c)
            },
{
    let says = seq![|r: Record| v];
    lemma_set_row(row, seq![name], says);
    let cols = Seq::new(1, |k: int| (seq![name][k], values_of(says, row)[k]));
    assert(cols =~= seq![(name, v)]);
    lemma_over_one(row, name, v);
    assert(row_with(seq![name], says, row) == with(row, name, v));
    assert forall|c: Text| #[trigger] holds(with(row, name, v), c) == (c == name || holds(row, c))
        && value_at(with(row, name, v), c) == if c == name {
        v
    } else {
        value_at(row, c)
    } by {
        lemma_over(row, cols, c);
        opentide_semantics::kept_columns::lemma_listed(cols, c);
        assert(cols[0] == (name, v));
        assert(seq![name][0] == name);
        if c == name {
            assert(holds(cols, c));
        }
    }
    assert forall|c: Text| #[trigger] value_at(with(row, name, v), c) == if c == name {
        v
    } else {
        value_at(row, c)
    } by {
        assert(holds(with(row, name, v), c) == (c == name || holds(row, c)));
    }
}

/// The splits before the last one are apart, and set none of its names.
proof fn lemma_apart_less(parts: Seq<Part>)
    requires
        are_apart(parts),
        parts.len() > 0,
    ensures
        are_apart(parts.drop_last()),
        forall|k: int, name: Text|
            0 <= k < parts.len() - 1 && #[trigger] sets(parts[k], name) ==> !sets(
                parts.last(),
                name,
            ),
{
    let less = parts.drop_last();
    let n = less.len() as int;
    assert(parts[n] == parts.last());
    assert forall|i: int| 0 <= i < n implies #[trigger] less[i] == parts[i] by {}
    assert forall|i: int, name: Text|
        0 <= i < less.len() && #[trigger] sets(less[i], name) implies is_own(name) by {
        assert(sets(parts[i], name));
    }
    assert forall|i: int, j: int, name: Text|
        0 <= i < less.len() && 0 <= j < less.len() && #[trigger] sets(less[i], name)
            && #[trigger] sets(less[j], name) implies i == j by {
        assert(sets(parts[i], name) && sets(parts[j], name));
    }
    assert forall|k: int, name: Text|
        0 <= k < n && #[trigger] sets(parts[k], name) implies !sets(parts.last(), name) by {
        if sets(parts.last(), name) {
            assert(sets(parts[n], name));
        }
    }
}

/// What the row of one element has.
proof fn lemma_one_row_sets(part: Part, row: Record, at: int)
    requires
        in_order(row),
        forall|name: Text| #[trigger] sets(part, name) ==> is_own(name),
        part.index != Some(part.column),
    ensures
        ({
            let made = one_row(part, row, at);
            &&& in_order(made)
            &&& same_fields(row, made)
            &&& holds(made, part.column)
            &&& holds(row, part.column) ==> value_at(made, part.column) == taken_at(
                spread(value_at(row, part.column)),
                at,
            )
            &&& part.index matches Some(index) ==> holds(made, index) && value_at(made, index)
                == Means::Int(at)
            &&& forall|c: Text|
                !sets(part, c) ==> #[trigger] holds(made, c) == holds(row, c) && value_at(made, c)
                    == value_at(row, c)
        }),
{
    reveal(column);
    let name = part.column;
    assert(sets(part, name));
    let v = taken_at(spread(column(Means::Map(row), name)), at);
    assert(holds(row, name) ==> column(Means::Map(row), name) == value_at(row, name));
    lemma_own_set(row, name, v);
    let set = with(row, name, v);
    let made = one_row(part, row, at);
    if let Some(index) = part.index {
        assert(sets(part, index));
        lemma_own_set(set, index, Means::Int(at));
        assert(made == with(set, index, Means::Int(at)));
        assert(holds(set, name));
        assert(holds(made, name));
        assert forall|c: Text| !is_own(c) implies #[trigger] seen(row, c) == seen(made, c) by {
            assert(seen(row, c) == seen(set, c));
        }
    } else {
        assert(made == set);
    }
    assert forall|c: Text| !sets(part, c) implies #[trigger] holds(made, c) == holds(row, c)
        && value_at(made, c) == value_at(row, c) by {
        assert(holds(set, c) == holds(row, c));
    }
}

/// The names that no split sets are kept.
proof fn lemma_split_kept(parts: Seq<Part>, row: Record, pick: Seq<int>)
    requires
        in_order(row),
        are_apart(parts),
        pick.len() == parts.len(),
    ensures
        in_order(split_row(parts, row, pick)),
        same_fields(row, split_row(parts, row, pick)),
        forall|name: Text|
            (forall|k: int| 0 <= k < parts.len() ==> !sets(#[trigger] parts[k], name)) ==> (
            #[trigger] holds(split_row(parts, row, pick), name) == holds(row, name) && value_at(
                split_row(parts, row, pick),
                name,
            ) == value_at(row, name)),
    decreases parts.len(),
{
    if parts.len() > 0 {
        let less = parts.drop_last();
        let part = parts.last();
        let n = less.len() as int;
        let (before, at) = (pick.drop_last(), pick.last());
        assert(parts[n] == part);
        lemma_apart_less(parts);
        lemma_split_kept(less, row, before);
        let mid = split_row(less, row, before);
        assert forall|name: Text| #[trigger] sets(part, name) implies is_own(name) by {
            assert(sets(parts[n], name));
        }
        lemma_one_row_sets(part, mid, at);
        let made = one_row(part, mid, at);
        assert(split_row(parts, row, pick) == made);
        assert forall|c: Text| !is_own(c) implies #[trigger] seen(row, c) == seen(made, c) by {
            assert(seen(row, c) == seen(mid, c));
        }
        assert forall|c: Text|
            (forall|k: int| 0 <= k < parts.len() ==> !sets(#[trigger] parts[k], c)) implies
        #[trigger] holds(made, c) == holds(row, c) && value_at(made, c) == value_at(row, c) by {
            assert(!sets(parts[n], c));
            assert forall|k: int| 0 <= k < less.len() implies !sets(#[trigger] less[k], c) by {
                assert(less[k] == parts[k]);
            }
            assert(holds(mid, c) == holds(row, c));
        }
    }
}

/// One split column has the element picked of it, and its number.
proof fn lemma_split_value(parts: Seq<Part>, row: Record, pick: Seq<int>, k: int)
    requires
        in_order(row),
        are_apart(parts),
        pick.len() == parts.len(),
        0 <= k < parts.len(),
        holds(row, parts[k].column),
    ensures
        ({
            let made = split_row(parts, row, pick);
            let name = parts[k].column;
            &&& holds(made, name)
            &&& value_at(made, name) == taken_at(spread(value_at(row, name)), pick[k])
            &&& parts[k].index matches Some(index) ==> holds(made, index) && value_at(made, index)
                == Means::Int(pick[k])
        }),
    decreases parts.len(),
{
    let less = parts.drop_last();
    let part = parts.last();
    let n = less.len() as int;
    let (before, at) = (pick.drop_last(), pick.last());
    let name = parts[k].column;
    assert(parts[n] == part);
    lemma_apart_less(parts);
    lemma_split_kept(less, row, before);
    let mid = split_row(less, row, before);
    assert forall|c: Text| #[trigger] sets(part, c) implies is_own(c) by {
        assert(sets(parts[n], c));
    }
    lemma_one_row_sets(part, mid, at);
    let last = one_row(part, mid, at);
    assert(split_row(parts, row, pick) == last);
    assert(sets(parts[k], name));
    if k == n {
        lemma_split_keeps(less, row, before, name);
    } else {
        assert(less[k] == parts[k]);
        assert(before[k] == pick[k]);
        lemma_split_value(less, row, before, k);
        assert(!sets(part, name));
        assert(holds(last, name) == holds(mid, name));
        if let Some(index) = parts[k].index {
            assert(sets(parts[k], index));
            assert(!sets(part, index));
            assert(holds(last, index) == holds(mid, index));
        }
    }
}

/// The splits before the last one keep what the last one reads.
proof fn lemma_split_keeps(less: Seq<Part>, row: Record, pick: Seq<int>, name: Text)
    requires
        in_order(row),
        are_apart(less),
        pick.len() == less.len(),
        forall|k: int| 0 <= k < less.len() ==> !sets(#[trigger] less[k], name),
    ensures
        holds(split_row(less, row, pick), name) == holds(row, name),
        value_at(split_row(less, row, pick), name) == value_at(row, name),
{
    lemma_split_kept(less, row, pick);
    assert(holds(split_row(less, row, pick), name) == holds(row, name));
}

/// The picked elements are there when each is one of its column in the row.
proof fn lemma_split_fits(parts: Seq<Part>, row: Record, pick: Seq<int>)
    requires
        in_order(row),
        are_apart(parts),
        pick.len() == parts.len(),
        forall|k: int| 0 <= k < parts.len() ==> holds(row, (#[trigger] parts[k]).column),
    ensures
        fits(parts, row, pick) <==> forall|k: int|
            0 <= k < parts.len() ==> is_place(
                spread(value_at(row, (#[trigger] parts[k]).column)),
                pick[k],
            ),
    decreases parts.len(),
{
    if parts.len() > 0 {
        let less = parts.drop_last();
        let part = parts.last();
        let n = less.len() as int;
        let (before, at) = (pick.drop_last(), pick.last());
        assert(parts[n] == part);
        lemma_apart_less(parts);
        assert forall|k: int| 0 <= k < less.len() implies holds(row, (#[trigger] less[k]).column) by {
            assert(less[k] == parts[k]);
        }
        lemma_split_fits(less, row, before);
        let mid = split_row(less, row, before);
        let name = part.column;
        assert(sets(parts[n], name));
        assert forall|k: int| 0 <= k < less.len() implies !sets(#[trigger] less[k], name) by {
            assert(less[k] == parts[k]);
            if sets(parts[k], name) {
                assert(!sets(part, name));
            }
        }
        lemma_split_keeps(less, row, before, name);
        assert(column(Means::Map(mid), name) == value_at(mid, name)) by {
            reveal(column);
            assert(holds(row, parts[n].column));
        }
        let each = forall|k: int|
            0 <= k < parts.len() ==> is_place(
                spread(value_at(row, (#[trigger] parts[k]).column)),
                pick[k],
            );
        if fits(parts, row, pick) {
            assert forall|k: int| 0 <= k < parts.len() implies is_place(
                spread(value_at(row, (#[trigger] parts[k]).column)),
                pick[k],
            ) by {
                if k < n {
                    assert(less[k] == parts[k]);
                    assert(before[k] == pick[k]);
                }
            }
        }
        if each {
            assert forall|k: int| 0 <= k < less.len() implies is_place(
                spread(value_at(row, (#[trigger] less[k]).column)),
                before[k],
            ) by {
                assert(less[k] == parts[k]);
            }
            assert(is_place(spread(value_at(row, parts[n].column)), pick[n]));
        }
    }
}

/// What a row has once it is split: the elements that were picked, their numbers, and the rest as
/// before.
pub(in super::super) proof fn lemma_split_row(parts: Seq<Part>, row: Record, pick: Seq<int>)
    requires
        in_order(row),
        are_apart(parts),
        pick.len() == parts.len(),
        forall|k: int| 0 <= k < parts.len() ==> holds(row, (#[trigger] parts[k]).column),
    ensures
        ({
            let made = split_row(parts, row, pick);
            &&& in_order(made)
            &&& same_fields(row, made)
            &&& forall|k: int|
                0 <= k < parts.len() ==> {
                    let name = (#[trigger] parts[k]).column;
                    &&& holds(made, name)
                    &&& value_at(made, name) == taken_at(spread(value_at(row, name)), pick[k])
                    &&& parts[k].index matches Some(index) ==> holds(made, index) && value_at(
                        made,
                        index,
                    ) == Means::Int(pick[k])
                }
            &&& forall|name: Text|
                (forall|k: int| 0 <= k < parts.len() ==> !sets(#[trigger] parts[k], name)) ==> (
                #[trigger] holds(made, name) == holds(row, name) && value_at(made, name)
                    == value_at(row, name))
        }),
        fits(parts, row, pick) <==> forall|k: int|
            0 <= k < parts.len() ==> is_place(
                spread(value_at(row, (#[trigger] parts[k]).column)),
                pick[k],
            ),
{
    lemma_split_kept(parts, row, pick);
    assert forall|k: int| 0 <= k < parts.len() implies {
        let made = split_row(parts, row, pick);
        let name = (#[trigger] parts[k]).column;
        &&& holds(made, name)
        &&& value_at(made, name) == taken_at(spread(value_at(row, name)), pick[k])
        &&& parts[k].index matches Some(index) ==> holds(made, index) && value_at(made, index)
            == Means::Int(pick[k])
    } by {
        lemma_split_value(parts, row, pick, k);
    }
    lemma_split_fits(parts, row, pick);
}

} // verus!
