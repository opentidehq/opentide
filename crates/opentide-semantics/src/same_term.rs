//! Each term, predicate and test reads the same in the canonical form.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::alike::*;
#[cfg(verus_keep_ghost)]
use crate::canonical::*;
#[cfg(verus_keep_ghost)]
use crate::defaults as word;
#[cfg(verus_keep_ghost)]
use crate::form::*;
use crate::json::Json;
#[cfg(verus_keep_ghost)]
use crate::kept::*;
#[cfg(verus_keep_ghost)]
use crate::module::Argument;
#[cfg(verus_keep_ghost)]
use crate::records::lemma_same_value;
#[cfg(verus_keep_ghost)]
use crate::same::{lemma_parts, same};
#[cfg(verus_keep_ghost)]
use crate::same_function::lemma_function;
#[cfg(verus_keep_ghost)]
use crate::still::{lemma_kept, lemma_not_kept, lemma_plain_parts};
#[cfg(verus_keep_ghost)]
use crate::truth::Truth;
use crate::value::Text;
use crate::words::*;

/// The names of keys, letter by letter.
#[cfg(verus_keep_ghost)]
macro_rules! letters {
    ($($name:literal)*) => {
        verus_proof_expr! {{ $( reveal_strlit($name); )* }}
    };
}

verus! {

/// What is under a key that holds a constant: it, with the names in it in
/// order, unless that is the default.
pub proof fn lemma_constant_kept(j: Json, name: Text)
    requires
        is_plain(j),
        holds_a_constant(j, name),
        !says_nothing(name),
    ensures
        match get(j, name) {
            None => get(canonical(j), name) is None,
            Some(v) => is_plain(v) && if default_of(j, name) == Some(ordered_json(v)) {
                get(canonical(j), name) is None
            } else {
                get(canonical(j), name) == Some(ordered_json(v))
            },
        },
{
    if get(j, name) is None {
        lemma_not_kept(j, name);
    } else {
        let of = j->Object_0;
        crate::ordered::lemma_member(of, name);
        lemma_plain_parts(j);
        let i = choose|i: int|
            0 <= i < of.len() && (#[trigger] of[i]).0 == name && of[i].1 == get(j, name)->0;
        lemma_kept(j, i);
    }
}

/// `const` has no default.
#[verifier::spinoff_prover]
proof fn lemma_const_stays(j: Json)
    requires
        is_plain(j),
    ensures
        match get(j, "const"@) {
            None => get(canonical(j), "const"@) is None,
            Some(v) => is_plain(v) && get(canonical(j), "const"@) == Some(ordered_json(v)),
        },
{
    letters!["const" "at" "via" "written" "reason" "clock" "window" "list_key" "maps" "partial"
        "ties" "past" "per" "clash" "in_order" "reuse" "missing" "no_match" "on_fail" "fraction"
        "empty_list" "skip_missing" "one" "empty" "reads" "same_answer" "rows" "times" "trigger"
        "edges" "match" "elements" "negated" "case" "flags" "wildcards"];
    lemma_constant_kept(j, "const"@);
}

/// The object that says that an argument is the whole row is its own
/// canonical form, and no other value's.
proof fn lemma_whole_row(j: Json)
    requires
        is_plain(j),
    ensures
        ({
            let row = Json::Object(seq![("row"@, Json::Bool(true))]);
            &&& j == row ==> canonical(j) == row
            &&& canonical(j) == row ==> is_whole_row(j)
        }),
{
    reveal(free_1);
    reveal(free_2);
    reveal(free_3);
    reveal(free_4);
    reveal(free_5);
    reveal(free_6);
    reveal(free_7);
    reveal(free_8);
    lemma_free(j, "row"@);
    let one = ("row"@, Json::Bool(true));
    let of = seq![one];
    assert(of.last() == one);
    assert(member(of, "row"@) == Some(Json::Bool(true)));
    if j == Json::Object(of) {
        letters!["row" "const" "example" "empty" "plans" "tokenizers" "names" "at" "via" "written"
            "reason"];
        let all = canonical_members(j);
        assert(all =~= of);
        assert(of.drop_last() =~= Seq::empty());
        assert(is_said(j, one));
        reveal_with_fuel(said, 3);
        assert(said(j, all) =~= of);
        reveal_with_fuel(by_name, 3);
        assert(by_name(of) =~= of);
    }
    if canonical(j) == Json::Object(of) {
        lemma_kind(get(j, "row"@)->0);
    }
}

} // verus!

verus! {

/// One that nests at most so deep.
proof fn lemma_arguments(r: Readers, q: Readers, deep: nat)
    requires
        agree(r, q, deep),
    ensures
        forall|v: Json|
            #![trigger arguments(q, canonical(v))]
            fits_in(v, deep) && arguments(r, v) is Some ==> arguments(q, canonical(v)) == arguments(
                r,
                v,
            ),
{
    let read = |a: Json| argument(r, a);
    let again = |a: Json| argument(q, a);
    assert(carries(read, again, deep)) by {
        assert forall|v: Json| fits_in(v, deep) && (#[trigger] read(v)) is Some implies again(
            canonical(v),
        ) == read(v) by {
            lemma_an_argument(r, q, v, deep);
        }
    }
    assert forall|v: Json|
        #![trigger arguments(q, canonical(v))]
        fits_in(v, deep) && arguments(r, v) is Some implies arguments(q, canonical(v)) == arguments(
        r,
        v,
    ) by {
        lemma_all(v, read, again, deep);
    }
}

/// An argument that nests at most so deep.
proof fn lemma_an_argument(r: Readers, q: Readers, j: Json, deep: nat)
    requires
        agree(r, q, deep),
        fits_in(j, deep),
        argument(r, j) is Some,
    ensures
        argument(q, canonical(j)) == argument(r, j),
{
    lemma_whole_row(j);
    lemma_kind(j);
    if j == Json::Object(seq![("row"@, Json::Bool(true))]) {
    } else if j is List {
        lemma_simple();
        let name = |v: Json| a_name(v);
        assert(carries(name, name, deep));
        lemma_two(j, name, name, r.term, q.term, deep);
    } else {
        assert((r.term)(j) is Some);
    }
}

} // verus!

same! {
    /// A box's call and signature.
    lemma_opaque(r, q, j) of [opaque(r, j)] => [opaque(q, canonical(j))],
    when [true],
    keys ["why" "box" "args" "on_failure" "holds"],
    words [Depends Repeats OnFailure],
    {
        reveal(opaque);
        lemma_reads(j);
        lemma_same_answer(j);
        word::lemma_depends();
        word::lemma_repeats();
        lemma_arguments(r, q, below(j));
        lemma_kind(get(j, "why"@)->0);
    }
}

same! {
    /// A constant.
    lemma_constant(r, q, j) of [constant(j)] => [constant(canonical(j))],
    when [true],
    keys ["type"],
    words [],
    {
        reveal(constant);
        lemma_const_stays(j);
        lemma_same_value(get(j, "const"@)->0);
        if get(j, "type"@) is Some {
            lemma_kind(get(j, "type"@)->0);
        }
    }
}

same! {
    /// A term.
    #[verifier::rlimit(40)]
    lemma_term(r, q, j) of [term_form(r, j)] => [term_form(q, canonical(j))],
    when [true],
    keys ["field" "of" "from" "call" "args" "lists" "choose" "else" "bool" "scalar" "column"
        "params" "run" "param" "element" "row" "box" "held"],
    words [],
    {
        reveal(term_form);
        lemma_const_stays(j);
        lemma_only_any(j);
        if has_key(j, "field"@) {
        } else if has_key(j, "const"@) {
            lemma_constant(r, q, j);
        } else if has_key(j, "call"@) {
            lemma_function(r, q, j);
            if get(j, "lists"@) is Some {
                lemma_kind(get(j, "lists"@)->0);
            }
        } else if has_key(j, "choose"@) {
        } else if has_key(j, "bool"@) {
        } else if has_key(j, "scalar"@) {
        } else if has_key(j, "run"@) {
            lemma_kind(get(j, "run"@)->0);
        } else if has_key(j, "param"@) {
        } else if has_key(j, "element"@) {
        } else if has_key(j, "row"@) {
            lemma_kind(get(j, "row"@)->0);
        } else if has_key(j, "box"@) {
            lemma_opaque(r, q, j);
        } else if has_key(j, "held"@) {
        } else {
            lemma_open_inside(j, r.term, q.term);
        }
    }
}

verus! {

/// A canonical form has no key too many, whichever its object may have.
pub proof fn lemma_only_any(j: Json)
    requires
        is_plain(j),
    ensures
        forall|keys: Seq<Text>| only(j, keys) ==> #[trigger] only(canonical(j), keys),
        forall|keys: Seq<Text>| exactly(j, keys) ==> #[trigger] exactly(canonical(j), keys),
{
    assert forall|keys: Seq<Text>| only(j, keys) implies #[trigger] only(canonical(j), keys) by {
        lemma_only(j, keys);
    }
    assert forall|keys: Seq<Text>| exactly(j, keys) implies #[trigger] exactly(
        canonical(j),
        keys,
    ) by {
        lemma_exactly(j, keys);
    }
}

/// An open value whose candidates are alike as deep as they nest.
pub proof fn lemma_open_inside<T>(
    j: Json,
    read: spec_fn(Json) -> Option<T>,
    again: spec_fn(Json) -> Option<T>,
)
    requires
        is_plain(j),
        carries(read, again, below(j)),
        open_form(j, read) is Some,
    ensures
        open_form(canonical(j), again) == open_form(j, read),
{
    lemma_open_key(j);
    reveal(free_1);
    reveal(free_2);
    reveal(free_3);
    reveal(free_4);
    reveal(free_5);
    reveal(free_6);
    reveal(free_7);
    reveal(free_8);
    lemma_free(j, "id"@);
    lemma_only(j, seq!["open"@, "id"@, "reason"@, "example"@]);
    let of = get(j, "open"@)->0;
    lemma_kind(of);
    if of != Json::Str("any"@) {
        lemma_all(of, read, again, below(j));
    }
}

/// No term says that it is the whole row.
#[verifier::spinoff_prover]
pub proof fn lemma_term_is_no_row(r: Readers, j: Json)
    requires
        term_form(r, j) is Some,
    ensures
        !is_whole_row(j),
{
    reveal(term_form);
    reveal(function_form);
    letters!["field" "of" "const" "type" "from" "call" "args" "lists" "choose" "else" "bool"
        "scalar" "column" "params" "run" "param" "element" "row" "box" "at" "via" "written"];
    if is_whole_row(j) {
        if has_key(j, "field"@) {
            lemma_lacks(j, seq!["field"@, "of"@], "row"@);
        } else if has_key(j, "const"@) {
            lemma_lacks(j, seq!["const"@, "type"@, "from"@], "row"@);
        } else if has_key(j, "call"@) {
            crate::same_function::lemma_call_is_no_row(r, j);
        } else if has_key(j, "choose"@) {
            lemma_lacks(j, seq!["choose"@, "else"@], "row"@);
        } else if has_key(j, "bool"@) {
            lemma_lacks(j, seq!["bool"@], "row"@);
        } else if has_key(j, "scalar"@) {
            lemma_lacks(j, seq!["scalar"@, "column"@, "params"@], "row"@);
        } else if has_key(j, "run"@) {
            lemma_lacks(j, seq!["run"@], "row"@);
        } else if has_key(j, "param"@) {
            lemma_lacks(j, seq!["param"@], "row"@);
        } else if has_key(j, "element"@) {
            lemma_lacks(j, seq!["element"@], "row"@);
        }
    }
}

} // verus!

same! {
    /// How a test compares.
    lemma_op(r, q, j) of [op_form(j)] => [op_form(canonical(j))],
    when [has_key(j, "test"@)],
    keys ["op" "dialect" "span" "tokenizer" "part"],
    words [Dialect Span WordPart Wildcards],
    {
        reveal(op_form);
        letters!["regex" "word" "glob"];
        lemma_flags(j);
        lemma_wildcards(j);
        word::lemma_wildcards();
        lemma_kind(get(j, "op"@)->0);
    }
}

same! {
    /// A test.
    #[verifier::rlimit(40)]
    lemma_test(r, q, j) of [test_form(r, j)] => [test_form(q, canonical(j))],
    when [has_key(j, "test"@)],
    keys ["test" "op" "values" "both_missing" "as" "from"],
    words [Wildcards Quantor Case As Elements bool Truth],
    {
        reveal(test_form);
        letters!["test" "op" "values" "match" "case" "elements" "negated" "missing" "both_missing"
            "dialect" "flags" "span" "wildcards" "tokenizer" "part" "as" "from" "call" "at" "via"
            "written"];
        lemma_only_any(j);
        lemma_op(r, q, j);
        lemma_match(j);
        lemma_case(j);
        lemma_elements(j);
        lemma_negated(j);
        lemma_missing(j);
        lemma_wildcards(j);
        lemma_lacks(j, seq!["test"@, "op"@, "values"@, "match"@, "case"@, "elements"@, "negated"@,
            "missing"@, "both_missing"@, "dialect"@, "flags"@, "span"@, "wildcards"@, "tokenizer"@,
            "part"@, "as"@, "from"@], "call"@);
        word::lemma_quantor();
        word::lemma_case();
        word::lemma_elements();
        word::lemma_bool(false);
        lemma_kind(get(j, "op"@)->0);
    }
}

same! {
    /// A predicate.
    #[verifier::rlimit(40)]
    lemma_predicate(r, q, j) of [predicate_form(r, j)] => [predicate_form(q, canonical(j))],
    when [true],
    keys ["all" "any" "not" "settle" "lit" "present" "truth" "some" "every" "test" "where" "as"],
    words [bool Truth],
    {
        reveal(predicate_form);
        lemma_only_any(j);
        lemma_empty_list(j);
        word::lemma_bool(false);
        if has_key(j, "all"@) {
        } else if has_key(j, "any"@) {
        } else if has_key(j, "not"@) {
        } else if has_key(j, "settle"@) {
        } else if has_key(j, "lit"@) {
        } else if has_key(j, "present"@) {
        } else if has_key(j, "truth"@) {
        } else if has_key(j, "some"@) {
        } else if has_key(j, "every"@) {
        } else if has_key(j, "test"@) {
            lemma_test(r, q, j);
        } else {
            lemma_open_inside(j, r.predicate, q.predicate);
        }
    }
}
