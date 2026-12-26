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
use crate::told::{lemma_each, lemma_known};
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
    let x = means::Term::Call(f, seq![a], true);
    let out = each_of(says, read);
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
        assert(of_one(w.env, f, seq![v], inner, read));
        lemma_call_each(w.env, f, seq![v], inner, read);
    }
    lemma_rows_read(w, x, out);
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

/// And `lower`.
proof fn lemma_lowers(e: Env, v: Means, inner: spec_fn(int, Means) -> Fate<Means>)
    ensures
        of_one(
            e,
            means::Function::Lower { case: means::Choice::Set(Case::Ascii) },
            seq![v],
            inner,
            as_small(),
        ),
{
    let f = means::Function::Lower { case: means::Choice::Set(Case::Ascii) };
    assert forall|a: Means| !(a is Missing) && !(a is List) implies {
        &&& function(e, f, #[trigger] seq![v].update(0, a), inner) == Ok::<Means, Stop>(
            as_small()(a),
        )
        &&& !(as_small()(a) is List)
    } by {
        reveal(function);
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
    lemma_known("list_distinct"@, args, f);
    assert(f is ListDistinct);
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
        assert forall|v: Means, inner: spec_fn(int, Means) -> Fate<Means>| #[trigger]
            of_one(e, y->Call_0, seq![v], inner, as_small()) by {
            lemma_lowers(e, v, inner);
        }
        lemma_each_term(w, y->Call_0, a, plain, as_small());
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

} // verus!
