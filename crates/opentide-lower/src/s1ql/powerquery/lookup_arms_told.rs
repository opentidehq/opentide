//! The arms of `key_test`: each predicate is true of the rows that the code matches.
//!
//! Only ghost code: a normal build has none of it.

use opentide_s1ql::hunt::How;
use opentide_semantics::address::{ip_text, place, read_network, short_number};
use opentide_semantics::canonical::{get, member};
use opentide_semantics::env::{Env, Fate, Scope, Stop, taken};
use opentide_semantics::form;
use opentide_semantics::function::{call, function, in_base};
use opentide_semantics::json as formal;
use opentide_semantics::meaning::{World, pred};
use opentide_semantics::module as means;
use opentide_semantics::spelled::{lemma_pred, nth_term};
use opentide_semantics::test::{compare, compared_with, folded, lemma_compared_alone, stands_for};
use opentide_semantics::text::{
    decimal, digits_value, find, fold, glob, joined, leading, pieces, split,
};
use opentide_semantics::value::{Text, Value, key, listed, one};
use opentide_semantics::words::{Case, Wildcards};
use opentide_semantics::written::lemma_decimal;
use vstd::prelude::*;

use super::super::calls::{casting, comes, lemma_cast_made, lemma_core};
use super::super::meaning::case_of;
use super::flows::{Hunting, carries, hunted};
use super::lookup_read_told::*;
use super::lookup_told::*;
use super::meaning::combine::{
    has_pattern, key_matches, like, prefix_length, printed, read_as_texts,
};
use super::meaning::{Hunted, second};
use super::meaning::{cell, on};
use crate::called::{lemma_arguments_give, lemma_call_gives};
use crate::form::{Op, Predicate, Term, Unknown, Value as _};
use crate::made::{
    Reads as _, call_json, case_says, compares, dressed, lemma_absent, lemma_dressed,
    lemma_dressed_term, lemma_test, lemma_usual, op_says, open_json, opens, put_in, says,
    says_function, says_term, terms_say,
};
use crate::told::fields::{lemma_open_option, lemma_param_gives};
use crate::told::plans::{Ground, Names, ground};
use crate::told::{
    alike, gives, lemma_each, lemma_open_tells, lemma_test_holds, meets, plain, tells, true_when,
    usual, worth,
};
use crate::words::{As, Elements};

/// The names of functions and members, letter by letter.
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

verus! {

// ---- The arms of `key_test`
/// Whether a predicate is true of the rows of a table that the code matches.
pub(super) open spec fn tells_key(
    r: Predicate,
    names: Names,
    of: Hunting,
    how: How,
    text: bool,
    param: Text,
    column: Text,
) -> bool {
    forall|w: World, here: Scope, v: Value|
        #![trigger carries(w, names), here.params.contains_pair(param, v)]
        carries(w, names) && here.elements == Map::<Text, Value>::empty()
            && here.params.contains_pair(param, v) ==> true_when(
            w,
            r,
            here,
            code_key(
                hunted(ground(w), of),
                how,
                text,
                case_of(on(hunted(ground(w), of), here.row, Seq::empty()), false),
                v,
                cell(here.row, column),
            ),
        )
}

/// Whether two terms read the key's column of the table's row and the value passed in.
pub open spec fn reads_key(held: Term, value: Term, param: Text, column: Text) -> bool {
    &&& forall|w: World, here: Scope| #[trigger] worth(w, held, here, one(cell(here.row, column)))
    &&& forall|w: World, here: Scope, v: Value|
        here.params.contains_pair(param, v) ==> #[trigger] worth(w, value, here, v)
}

/// `=` of a text.
pub(super) proof fn lemma_key_text(
    r: Predicate,
    first: formal::Json,
    whole: formal::Json,
    made: formal::Json,
    held: Term,
    value: Term,
    names: Names,
    of: Hunting,
    param: Text,
    column: Text,
)
    requires
        reads_key(held, value, param, column),
        compares(
            first,
            held.formal(),
            Op::Eq(None),
            formal::Json::List(seq![value.formal()]),
            crate::words::Truth::False.formal(),
        ),
        put_in(first, "elements"@, Elements::Whole.formal(), whole),
        put_in(whole, "both_missing"@, crate::words::Truth::True.formal(), made),
        dressed(r.formal(), made),
    ensures
        tells_key(r, names, of, How::Exact, true, param, column),
{
    assert forall|w: World, here: Scope, v: Value|
        #![trigger carries(w, names), here.params.contains_pair(param, v)]
        carries(w, names) && here.elements == Map::<Text, Value>::empty()
            && here.params.contains_pair(param, v) implies true_when(
        w,
        r,
        here,
        code_key(
            hunted(ground(w), of),
            How::Exact,
            true,
            case_of(on(hunted(ground(w), of), here.row, Seq::empty()), false),
            v,
            cell(here.row, column),
        ),
    ) by {
        let x = one(cell(here.row, column));
        assert(worth(w, held, here, x));
        assert(worth(w, value, here, v));
        lemma_exact_reads(w);
        lemma_whole_predicate(
            w,
            r,
            first,
            whole,
            made,
            made,
            held,
            Op::Eq(None),
            value,
            here,
            x,
            v,
            means::Op::Eq,
            Case::Exact,
            false,
        );
        opentide_semantics::value::lemma_one_is_settled(cell(here.row, column));
        opentide_semantics::value::lemma_one_is_settled(v);
        lemma_truth_one(
            w.env,
            w.module.tokenizers,
            means::Op::Eq,
            Case::Exact,
            false,
            x,
            cell(here.row, column),
            v,
            one(v),
        );
    }
}

/// `=` of what is not known to be a text: the two as they are, or as texts.
pub(super) proof fn lemma_key_either(
    r: Predicate,
    made: formal::Json,
    why: Unknown,
    a: Predicate,
    b: Predicate,
    held: Term,
    value: Term,
    held_text: Term,
    value_text: Term,
    bare_held: Term,
    call_held: formal::Json,
    held_args: Seq<Term>,
    bare_value: Term,
    call_value: formal::Json,
    value_args: Seq<Term>,
    names: Names,
    of: Hunting,
    param: Text,
    column: Text,
)
    requires
        reads_key(held, value, param, column),
        dressed(held_text.formal(), bare_held.formal()),
        call_held == call_json("cast"@, crate::made::each(held_args)),
        put_in(call_held, "to"@, formal::Json::Str("string"@), bare_held.formal()),
        held_args.len() == 1,
        held_args[0].formal() == held.formal(),
        dressed(value_text.formal(), bare_value.formal()),
        call_value == call_json("cast"@, crate::made::each(value_args)),
        put_in(call_value, "to"@, formal::Json::Str("string"@), bare_value.formal()),
        value_args.len() == 1,
        value_args[0].formal() == value.formal(),
        forall|w: World, at: Scope, x: Value, y: Value|
            #![trigger worth(w, held, at, x), worth(w, value, at, y)]
            worth(w, held, at, x) && worth(w, value, at, y) ==> true_when(
                w,
                a,
                at,
                truth(w.env, w.module.tokenizers, means::Op::Eq, Case::Exact, false, x, y),
            ),
        forall|w: World, at: Scope, x: Value, y: Value|
            #![trigger worth(w, held_text, at, x), worth(w, value_text, at, y)]
            worth(w, held_text, at, x) && worth(w, value_text, at, y) ==> true_when(
                w,
                b,
                at,
                truth(w.env, w.module.tokenizers, means::Op::Eq, Case::Exact, false, x, y),
            ),
        dressed(r.formal(), made),
        forall|p: means::Predicate| #[trigger]
            says(made, p) ==> (p matches means::Predicate::Open(open) && opens(
                open,
                why,
                a.formal(),
                b.formal(),
            )),
        forall|w: World| #[trigger]
            carries(w, names) ==> why.name() == "powerquery"@ + seq![':'] + "lookup-key-type"@,
    ensures
        tells_key(r, names, of, How::Exact, false, param, column),
{
    assert forall|w: World, here: Scope, v: Value|
        #![trigger carries(w, names), here.params.contains_pair(param, v)]
        carries(w, names) && here.elements == Map::<Text, Value>::empty()
            && here.params.contains_pair(param, v) implies true_when(
        w,
        r,
        here,
        code_key(
            hunted(ground(w), of),
            How::Exact,
            false,
            case_of(on(hunted(ground(w), of), here.row, Seq::empty()), false),
            v,
            cell(here.row, column),
        ),
    ) by {
        let s = hunted(ground(w), of);
        let x = one(cell(here.row, column));
        assert(worth(w, held, here, x));
        assert(worth(w, value, here, v));
        lemma_text_cast(w, held_text, bare_held, call_held, held_args, held, here, x);
        lemma_text_cast(w, value_text, bare_value, call_value, value_args, value, here, v);
        lemma_printed(s, cell(here.row, column));
        lemma_printed(s, v);
        opentide_semantics::value::lemma_one_is_settled(cell(here.row, column));
        opentide_semantics::value::lemma_one_is_settled(v);
        lemma_truth_one(
            w.env,
            w.module.tokenizers,
            means::Op::Eq,
            Case::Exact,
            false,
            x,
            cell(here.row, column),
            v,
            one(v),
        );
        let hb = printed(s, x);
        let vb = printed(s, v);
        assert(worth(w, held_text, here, hb));
        assert(worth(w, value_text, here, vb));
        lemma_open_text(
            w,
            r,
            made,
            why,
            a.formal(),
            b.formal(),
            a,
            b,
            here,
            truth(w.env, w.module.tokenizers, means::Op::Eq, Case::Exact, false, x, v),
            truth(w.env, w.module.tokenizers, means::Op::Eq, Case::Exact, false, hb, vb),
        );
    }
}

/// `=:anycase`.
pub(super) proof fn lemma_key_anycase(
    r: Predicate,
    case: formal::Json,
    op: Op,
    made: formal::Json,
    held: Term,
    value: Term,
    names: Names,
    of: Hunting,
    text: bool,
    param: Text,
    column: Text,
)
    requires
        reads_key(held, value, param, column),
        op matches Op::Eq(Some(c)) && c.formal() == case,
        whole_test(made, held.formal(), op, value.formal()),
        answers_texts(r, names, made, made, text),
        forall|w: World, here: Scope, c: means::Choice<Case>|
            #![trigger carries(w, names), taken(w.env, c), here.row]
            carries(w, names) && here.elements == Map::<Text, Value>::empty() && form::option::<
                Case,
            >(case) == Some(c) ==> taken(w.env, c) == case_of(
                on(hunted(ground(w), of), here.row, Seq::empty()),
                false,
            ),
    ensures
        tells_key(r, names, of, How::Anycase, text, param, column),
{
    assert forall|w: World, here: Scope, v: Value|
        #![trigger carries(w, names), here.params.contains_pair(param, v)]
        carries(w, names) && here.elements == Map::<Text, Value>::empty()
            && here.params.contains_pair(param, v) implies true_when(
        w,
        r,
        here,
        code_key(
            hunted(ground(w), of),
            How::Anycase,
            text,
            case_of(on(hunted(ground(w), of), here.row, Seq::empty()), false),
            v,
            cell(here.row, column),
        ),
    ) by {
        let s = hunted(ground(w), of);
        let c = case_of(on(s, here.row, Seq::empty()), false);
        let x = one(cell(here.row, column));
        assert(worth(w, held, here, x));
        assert(worth(w, value, here, v));
        reveal_strlit("case");
        assert forall|o: means::Op, cs: means::Choice<Case>| #[trigger]
            op_says(op, o) && #[trigger] case_says(op, cs) implies o == means::Op::Eq && taken(
            w.env,
            cs,
        ) == c by {
            assert(taken(w.env, cs) == c);
        }
        assert(op_reads(op, w, means::Op::Eq, c));
        assert(text_asked(w, names, made, held, op, value, here, x, v, means::Op::Eq, c));
        opentide_semantics::value::lemma_one_is_settled(cell(here.row, column));
        opentide_semantics::value::lemma_one_is_settled(v);
        lemma_truth_one(
            w.env,
            w.module.tokenizers,
            means::Op::Eq,
            c,
            read_as_texts(s, text),
            x,
            cell(here.row, column),
            v,
            one(v),
        );
    }
}

/// `=:wildcard`: the event's value against the pattern of the table, which is `pattern` where the
/// two are read as they are and `loose` where they are read as texts.
pub(super) proof fn lemma_key_glob(
    r: Predicate,
    why: Unknown,
    op: Op,
    op2: Op,
    made: formal::Json,
    made_loose: formal::Json,
    held: Term,
    value: Term,
    pattern: Term,
    loose: Term,
    names: Names,
    of: Hunting,
    text: bool,
    param: Text,
    column: Text,
)
    requires
        reads_key(held, value, param, column),
        op matches Op::Glob(case, wildcards) && case.formal() == open_json(
            why,
            formal::Json::List(seq![Case::Exact.formal(), Case::Ascii.formal()]),
        ) && wildcards == Wildcards::Sql,
        op2 matches Op::Glob(case, wildcards) && case.formal() == open_json(
            why,
            formal::Json::List(seq![Case::Exact.formal(), Case::Ascii.formal()]),
        ) && wildcards == Wildcards::Sql,
        forall|w: World| #[trigger]
            carries(w, names) ==> why.name() == "powerquery"@ + seq![':'] + "wildcard-key-case"@,
        whole_test(made, value.formal(), op, pattern.formal()),
        whole_test(made_loose, value.formal(), op2, loose.formal()),
        forall|w: World, here: Scope| #[trigger]
            worth(w, pattern, here, strict_pattern(one(cell(here.row, column)))),
        !text ==> forall|w: World, here: Scope| #[trigger]
            worth(w, loose, here, loose_pattern(one(cell(here.row, column)))),
        text ==> made_loose == made && op2 == op && loose == pattern,
        answers_texts(r, names, made, made_loose, text),
    ensures
        tells_key(r, names, of, How::Wildcard, text, param, column),
{
    assert forall|w: World, here: Scope, v: Value|
        #![trigger carries(w, names), here.params.contains_pair(param, v)]
        carries(w, names) && here.elements == Map::<Text, Value>::empty()
            && here.params.contains_pair(param, v) implies true_when(
        w,
        r,
        here,
        code_key(
            hunted(ground(w), of),
            How::Wildcard,
            text,
            case_of(on(hunted(ground(w), of), here.row, Seq::empty()), false),
            v,
            cell(here.row, column),
        ),
    ) by {
        let s = hunted(ground(w), of);
        let c = if second(s, "wildcard-key-case"@) {
            Case::Ascii
        } else {
            Case::Exact
        };
        let m = means::Op::Glob(means::Choice::Set(Wildcards::Sql));
        let b = one(cell(here.row, column));
        let y = strict_pattern(b);
        let y2 = if text {
            y
        } else {
            loose_pattern(b)
        };
        assert(worth(w, value, here, v));
        assert(worth(w, pattern, here, y));
        assert(worth(w, loose, here, y2));
        lemma_glob_reads(w, why, op);
        lemma_glob_reads(w, why, op2);
        assert(text_asked(w, names, made, value, op, pattern, here, v, y, m, c));
        assert(text_asked(w, names, made_loose, value, op2, loose, here, v, y2, m, c));
        opentide_semantics::value::lemma_one_is_settled(cell(here.row, column));
        opentide_semantics::value::lemma_one_is_settled(v);
        assert(loose_run(w.env, text) == read_as_texts(s, text));
        if loose_run(w.env, text) {
            lemma_truth_one(w.env, w.module.tokenizers, m, c, true, one(v), v, y2, y2);
        } else {
            lemma_truth_one(w.env, w.module.tokenizers, m, c, false, one(v), v, y, y);
        }
    }
}

/// `=:cidr`.
pub(super) proof fn lemma_key_cidr(
    r: Predicate,
    first: formal::Json,
    made: formal::Json,
    held: Term,
    value: Term,
    names: Names,
    of: Hunting,
    text: bool,
    param: Text,
    column: Text,
)
    requires
        reads_key(held, value, param, column),
        compares(
            first,
            value.formal(),
            Op::Cidr,
            formal::Json::List(seq![held.formal()]),
            crate::words::Truth::False.formal(),
        ),
        put_in(first, "elements"@, Elements::Whole.formal(), made),
        dressed(r.formal(), made),
    ensures
        tells_key(r, names, of, How::Cidr, text, param, column),
{
    assert forall|w: World, here: Scope, v: Value|
        #![trigger carries(w, names), here.params.contains_pair(param, v)]
        carries(w, names) && here.elements == Map::<Text, Value>::empty()
            && here.params.contains_pair(param, v) implies true_when(
        w,
        r,
        here,
        code_key(
            hunted(ground(w), of),
            How::Cidr,
            text,
            case_of(on(hunted(ground(w), of), here.row, Seq::empty()), false),
            v,
            cell(here.row, column),
        ),
    ) by {
        let x = one(cell(here.row, column));
        assert(worth(w, held, here, x));
        assert(worth(w, value, here, v));
        lemma_cidr_predicate(w, r, first, made, value, held, here, v, x);
        opentide_semantics::value::lemma_one_is_settled(cell(here.row, column));
        opentide_semantics::value::lemma_one_is_settled(v);
    }
}

} // verus!
