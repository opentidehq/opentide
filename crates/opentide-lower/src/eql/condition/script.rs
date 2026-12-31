//! What a script computes: the values of expressions.

use crate::called::concat;
#[cfg(verus_keep_ghost)]
use crate::called::{all_worth, together};
#[cfg(verus_keep_ghost)]
use crate::called::{
    comes_out, lemma_call_worth, lemma_called, lemma_calls, lemma_option, made_call,
};
use crate::cast::as_a;
#[cfg(verus_keep_ghost)]
use crate::cast::as_kind;
#[cfg(verus_keep_ghost)]
use crate::eql::meaning::values::{
    all_reads, all_worked, are_picks, astral, boxed_name, calc_of, called, combined,
    divides_by_a_literal, is_whole, lemma_literal_node, lemma_run_prefix, lemma_under_number,
    lemma_unsigned, literal_in, lowered_where, may, may_after, may_be_signed, may_each,
    may_each_of, may_write, minus, minus_after, minus_each, minus_each_of, named_after,
    names_a_field, numeric, picked, place_in, places_from, reads, run_made, run_may, run_minus,
    run_names, run_reads, run_type, run_types, sliced, some_argument_stops, some_names,
    some_operand_stops, stops, string_of, strings_of, text_in, text_units, too_long, type_in,
    type_of_written, under_zero, worked, worked_each, writes, written_as_ipv6 as ipv6_written,
};
#[cfg(verus_keep_ghost)]
use crate::eql::meaning::{Asked, column_of, kind, read_as, unread, value_of};
use crate::eql::value::Literal;
use crate::esql::value::Ty;
use crate::form::{Choice, Constant, Op, Predicate, Term};
use crate::index::{Val, pure, test};
#[cfg(verus_keep_ghost)]
use crate::indexed::Written;
#[cfg(verus_keep_ghost)]
use crate::indexed::itself;
#[cfg(verus_keep_ghost)]
use crate::made::Reads as _;
#[cfg(verus_keep_ghost)]
use crate::made::cases_say;
#[cfg(verus_keep_ghost)]
use crate::made::{
    call_json, each, each_says, plainly, put_in, says, says_function, says_term, terms_say,
};
#[cfg(verus_keep_ghost)]
use crate::made::{dressed, lemma_dressed_term};
#[cfg(verus_keep_ghost)]
use crate::told::{
    alike, answer, gives, lemma_all_tells, lemma_any_tells, lemma_asks_worth, lemma_constant_is,
    lemma_constant_worth, lemma_known, lemma_plain_gives, lemma_present_tells, lemma_tests_tell,
    lemma_text_worth, lemma_type_gives, one_meets, plain, second, tells, there, true_when,
    type_said, value_in, worth,
};
use crate::words::Case;
use crate::words::Kind;
use opentide_eql::reading::{Calc, Expr, Says};
#[cfg(verus_keep_ghost)]
use opentide_semantics::alike::lemma_word;
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::get;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Fate, Scope, Stop, taken};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form::{divide_form, function_form, length_form, modulo_form};
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::admits;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::length;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::type_name;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{some_list, some_missing};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::as_text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::{Operation, arithmetic, cast, divide, int_value, modulo};
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::on_texts;
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::{compare, said};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::starts;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Key, Value, key, keys, lemma_one_is_settled, listed, one, two_to};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::Case as LetterCase;
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::TextUnit;
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Quotient, Whole};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
#[cfg(verus_keep_ghost)]
use super::Reads;
#[cfg(verus_keep_ghost)]
use super::chain;
#[cfg(verus_keep_ghost)]
use super::renamed;
#[cfg(verus_keep_ghost)]
use super::texts::{between_value, found_value, sliced_value};
use super::texts::{cut, found_at, taken_between};
use super::{Bound, Lower, calculation, element, is_minus_zero, literal_of};
#[cfg(verus_keep_ghost)]
use crate::eql::value::{is_above_nought, is_nought};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use vstd::float::FloatBitsProperties;

/// The names of keys, letter by letter.
#[cfg(verus_keep_ghost)]
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

verus! {

/// The texts of some strings.
pub(super) open spec fn views(of: Seq<String>) -> Seq<Seq<char>> {
    of.map_values(|s: String| s@)
}

/// The optional fields after one more is read.
pub(super) open spec fn with_field(of: Seq<Seq<char>>, name: Seq<char>, optional: bool) -> Seq<
    Seq<char>,
> {
    if optional && !of.contains(name) {
        of.push(name)
    } else {
        of
    }
}

/// An element where a column has a value, and nothing where it has none.
pub(super) open spec fn element_or_none(
    x: means::Term,
    column: Seq<char>,
    name: Seq<char>,
) -> bool {
    x matches means::Term::Choose(cases, other) && cases.len() == 1 && cases[0].0
        == means::Predicate::Present(means::Term::Field(column, None), means::Choice::Set(false))
        && cases[0].1 == means::Term::Element(name) && other is None
}

/// It gives the element or nothing.
proof fn lemma_element_or_none(
    w: World,
    x: means::Term,
    column: Seq<char>,
    name: Seq<char>,
    at: Scope,
)
    requires
        element_or_none(x, column, name),
        at.elements.contains_key(name),
    ensures
        gives(
            w,
            x,
            at,
            if there(chain::column_in(at, column)) {
                at.elements[name]
            } else {
                Value::Missing
            },
        ),
{
    let of = chain::column_in(at, column);
    let field = means::Term::Field(column, None);
    let element = means::Term::Element(name);
    let cases = x->Choose_0;
    let other = x->Choose_1;
    let v = if there(of) {
        at.elements[name]
    } else {
        Value::Missing
    };
    assert forall|here: Scope| #[trigger] alike(here, at) implies (
    opentide_semantics::meaning::term(w, x, here) matches Ok(u) && u == v) by {
        opentide_semantics::spelled::lemma_choose(w, cases, other, here);
        let first = here.part(0);
        assert(alike(first, at));
        assert(chain::column_in(first, column) == of);
        lemma_plain_gives(w, field, first, of);
        lemma_present_tells(w, field, first, of);
        lemma_plain_gives(w, element, first, at.elements[name]);
        reveal(tells);
        reveal(gives);
        assert(alike(first, first));
        reveal_with_fuel(opentide_semantics::meaning::first_case, 3);
    }
    reveal(gives);
}

} // verus!

/// Whether a name is among some.
#[verus_spec(r =>
    ensures
        r == views(of@).contains(name@),
)]
fn is_among(of: &[String], name: &str) -> bool {
    let mut n: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= of@.len(),
            forall|i: int| 0 <= i < n ==> (#[trigger] of@[i])@ != name@,
        decreases of@.len() - n,
    ))]
    while n < of.len() {
        if of[n].as_str() == name {
            proof! { assert(views(of@)[n as int] == name@); }
            return true;
        }
        n += 1;
    }
    proof! {
        if views(of@).contains(name@) {
            let i = choose|i: int| 0 <= i < views(of@).len() && views(of@)[i] == name@;
            assert(of@[i]@ == name@);
        }
    }
    false
}

/// Gives a script one more name, for a value of a column, and reads it.
#[verus_spec(r =>
    ensures
        final(bounds)@ == old(bounds)@.push(
            if or_null {
                Bound::OrNull(column)
            } else {
                Bound::Value(column)
            },
        ),
        chain::columns(final(bounds)@) == chain::columns(old(bounds)@).push(column@),
        plainly(r.formal()),
        forall|w: World, at: Scope, all: Seq<Bound>, picks: Seq<Value>, here: Scope|
            #![trigger chain::named(w, at, all, picks, here), worth(w, r, here, picks[chain::columns(old(bounds)@).len() as int])]
            all.len() >= final(bounds)@.len() && all.take(final(bounds)@.len() as int) == final(bounds)@ && chain::named(
                w,
                at,
                all,
                picks,
                here,
            ) ==> worth(w, r, here, picks[chain::columns(old(bounds)@).len() as int]),
)]
fn bind(bounds: &mut Vec<Bound>, column: String, or_null: bool) -> Term {
    proof_decl! { let ghost (before, asked) = (bounds@, column@); }
    let bound = if or_null {
        Bound::OrNull(column.clone())
    } else {
        Bound::Value(column.clone())
    };
    proof_decl! { let ghost made = bound; }
    bounds.push(bound);
    // The place of the name, once there is one more: it is below `usize::MAX`.
    let n = bounds.len() - 1;
    let name = element(n);
    let term = if or_null {
        let there = Predicate::present(Term::field(&column, None));
        let read = Term::element(&name);
        proof_decl! { let ghost (when, then) = (there, read); }
        let term = Term::choose(vec![(there, read)], None);
        proof! {
            assert forall|x: means::Term| #[trigger] says_term(term.formal(), x) implies element_or_none(x, asked, name@) by {
                let cases = x->Choose_0;
                assert(says(when.formal(), cases[0].0) && says_term(then.formal(), cases[0].1));
            }
        }
        term
    } else {
        Term::element(&name)
    };
    proof! {
        let after = bounds@;
        assert(after.drop_last() =~= before);
        assert forall|w: World, at: Scope, all: Seq<Bound>, picks: Seq<Value>, here: Scope|
            #![trigger chain::named(w, at, all, picks, here), worth(w, term, here, picks[chain::columns(before).len() as int])]
            all.len() >= after.len() && all.take(after.len() as int) == after && chain::named(
                w,
                at,
                all,
                picks,
                here,
            ) implies worth(w, term, here, picks[chain::columns(before).len() as int]) by {
            let k = n as int;
            assert(all[k] == all.take(after.len() as int)[k]);
            assert(all.take(k) =~= before) by {
                assert(all.take(k) =~= all.take(after.len() as int).take(k));
            }
            chain::lemma_element(w, at, all, picks, here, k);
            let pick = picks[chain::columns(before).len() as int];
            assert forall|x: means::Term| #[trigger] says_term(term.formal(), x) implies gives(w, x, here, pick) by {
                if or_null {
                    lemma_element_or_none(w, x, asked, name@, here);
                    chain::lemma_named_picked(w, at, all, picks, here, k);
                } else {
                    lemma_plain_gives(w, x, here, pick);
                }
            }
        }
    }
    term
}

/// The most terms of a run of `+` or `*`: each is a level in the module, which
/// nests no deeper than 64.
#[verus_verify]
const LONGEST: usize = 32;

/// A script reads each value as a level of its own, and each step of a run is
/// two more. A run of more steps than this names what it has come to every
/// [`NAMED`] steps, so that a long one stays within what a module nests.
#[verus_verify]
const SHORT: usize = 8;

/// How many steps of a long run stand between two names.
#[verus_verify]
const NAMED: usize = 4;

#[verus_spec(r =>
    ensures
        made_call(r, utf16_length(), seq![of]),
        plainly(r.formal()),
)]
pub(super) fn utf16(of: Term) -> Term {
    proof_decl! { let ghost given = seq![of]; }
    let args = vec![of];
    proof! { assert(args@ =~= given); }
    let call = Term::call("length", args);
    proof_decl! { let ghost first = call; }
    let r = call.with("unit", "utf16");
    proof! { lemma_utf16_made(first, r, given); }
    r
}

#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope| #[trigger] worth(w, r, at, Value::Int(n as int)),
        forall|x: means::Term| #[trigger] says_term(r.formal(), x) ==> x == means::Term::Const(
            Value::Int(n as int),
        ),
)]
pub(super) fn whole(n: i64) -> Term {
    let of = Constant::Int(n);
    let r = Term::constant(of);
    proof! {
        assert forall|w: World, at: Scope| #[trigger] worth(w, r, at, Value::Int(n as int)) by {
            assert(value_in(of) == Some(Value::Int(n as int)));
            lemma_constant_worth(w, of, r, at);
        }
        assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies x
            == means::Term::Const(Value::Int(n as int)) by {
            lemma_constant_is(of, x->Const_0);
        }
    }
    r
}

verus! {

// What a function of texts is asked ------------------------------------------
/// A place a literal writes, where Elasticsearch keeps it: 32 bits of one.
pub(super) open(super) spec fn place_written(literal: Option<Literal>) -> Option<int> {
    match literal {
        Some(Literal::Int(n)) => if -0x8000_0000 <= n <= 0x7fff_ffff {
            Some(n as int)
        } else {
            None
        },
        _ => None,
    }
}

/// A text a literal writes that is not empty.
pub(super) open(super) spec fn text_written(literal: Option<Literal>) -> Option<Seq<char>> {
    match literal {
        Some(Literal::Text(text)) => if text@.len() > 0 {
            Some(text@)
        } else {
            None
        },
        _ => None,
    }
}

/// What `indexOf` looks for, and from where.
pub(super) open(super) spec fn sought(literals: Seq<Option<Literal>>) -> Option<(Seq<char>, int)> {
    if literals.len() != 2 && literals.len() != 3 {
        None
    } else {
        let from = if literals.len() == 3 {
            place_written(literals[2])
        } else {
            Some(0int)
        };
        match (text_written(literals[1]), from) {
            (Some(what), Some(from)) => Some((what, from)),
            _ => None,
        }
    }
}

/// The two texts `between` takes what stands between, and whether up to the last.
pub(super) open(super) spec fn sides_sought(literals: Seq<Option<Literal>>) -> Option<
    (Seq<char>, Seq<char>, bool),
> {
    if literals.len() != 3 && literals.len() != 4 {
        None
    } else {
        let greedy = if literals.len() == 4 {
            // Up to the last one fails the query where it stands before the end of the
            // first (`between(s, "a", "a", true)` of "ab", measured): a box.
            match literals[3] {
                Some(Literal::Bool(false)) => Some(false),
                _ => None,
            }
        } else {
            Some(false)
        };
        match (text_written(literals[1]), text_written(literals[2]), greedy) {
            (Some(left), Some(right), Some(greedy)) => Some((left, right, greedy)),
            _ => None,
        }
    }
}

/// Whether the values of a call are of these arguments.
spec fn args_are(
    q: Asked,
    args: Seq<Expr>,
    given: Seq<Val>,
    literals: Seq<Option<Literal>>,
) -> bool {
    &&& args.len() == given.len()
    &&& literals.len() == given.len()
    &&& forall|i: int|
        0 <= i < args.len() ==> given[i].ty == type_in(q, #[trigger] args[i]) && written(
            literals[i],
        ) == literal_in(args[i])
}

/// The places `substring` is written with: from one, or between two.
spec fn places(literals: Seq<Option<Literal>>) -> Option<(int, Option<int>)> {
    if literals.len() == 2 {
        match place_written(literals[1]) {
            Some(from) => Some((from, None)),
            None => None,
        }
    } else if literals.len() == 3 {
        match (place_written(literals[1]), place_written(literals[2])) {
            (Some(from), Some(to)) => Some((from, Some(to))),
            _ => None,
        }
    } else {
        None
    }
}

/// What `made` says of a function it gives no node: the meaning is what its row
/// says of the values.
spec fn boxed_by(
    name: Seq<char>,
    given: Seq<Val>,
    literals: Seq<Option<Literal>>,
    case: Case,
) -> bool {
    forall|q: Asked, w: World, at: Scope, folded: bool, args: Seq<Expr>, values: Seq<Value>|
        #![trigger called(q, name, folded, args, values), each_worth(w, terms_of(given), at, values)]
        each_worth(w, terms_of(given), at, values) && args_are(q, args, given, literals) && case
            == (if folded {
            Case::Simple
        } else {
            Case::Exact
        }) ==> called(q, name, folded, args, values) == row_value(
            q.env,
            boxed_name(name, folded),
            values,
        )
}

/// What `made` says of the node it gives.
spec fn says_call(
    name: Seq<char>,
    given: Seq<Val>,
    literals: Seq<Option<Literal>>,
    case: Case,
    t: Term,
) -> bool {
    forall|q: Asked, w: World, at: Scope, folded: bool, args: Seq<Expr>, values: Seq<Value>|
        #![trigger called(q, name, folded, args, values), each_worth(w, terms_of(given), at, values)]
        admits(w.module, w.env) && q.env == w.env && q.own == w.module.tokenizers && each_worth(
            w,
            terms_of(given),
            at,
            values,
        ) && args_are(q, args, given, literals) && case == (if folded {
            Case::Simple
        } else {
            Case::Exact
        }) ==> worth(w, t, at, called(q, name, folded, args, values))
}

/// What a literal writes is what its argument does.
proof fn lemma_written(literal: Option<Literal>, of: Expr)
    requires
        written(literal) == literal_in(of),
    ensures
        place_written(literal) == place_in(of),
        text_written(literal) == text_in(of),
        literal matches Some(Literal::Bool(is)) ==> literal_in(of) == Some(Written::Bool(is)),
        literal_in(of) matches Some(Written::Bool(is)) ==> literal == Some(Literal::Bool(is)),
{
}

/// A box of a name with `~` is that box, and a function of another count.
proof fn lemma_row_boxed(e: Env, name: Seq<char>, folded: bool, values: Seq<Value>)
    requires
        calc_of(name) is None || values.len() != 2,
        !(values.len() == 1 && name == "length"@ && !folded),
    ensures
        row_value(e, boxed_name(name, folded), values) == answer(
            e,
            boxed_name(name, folded),
            values,
        ),
{
    let full = boxed_name(name, folded);
    reveal_strlit("~");
    reveal_strlit("add");
    reveal_strlit("subtract");
    reveal_strlit("multiply");
    reveal_strlit("divide");
    reveal_strlit("modulo");
    reveal_strlit("length");
    if folded {
        assert(full.last() == '~');
    }
}

/// A function this lowering makes no node of, whatever it is asked.
proof fn lemma_made_boxed(
    name: Seq<char>,
    given: Seq<Val>,
    literals: Seq<Option<Literal>>,
    case: Case,
)
    requires
        calc_of(name) is None || given.len() != 2,
        name != "concat"@,
        name == "string"@ ==> given.len() != 1,
        name == "substring"@ ==> !(given.len() == 2 || given.len() == 3),
        name == "indexOf"@ ==> !(given.len() == 2 || given.len() == 3),
        name == "between"@ ==> !(given.len() == 3 || given.len() == 4),
    ensures
        boxed_by(name, given, literals, case),
{
    assert forall|q: Asked, w: World, at: Scope, folded: bool, args: Seq<Expr>, values: Seq<Value>|
        #![trigger called(q, name, folded, args, values), each_worth(w, terms_of(given), at, values)]
        each_worth(w, terms_of(given), at, values) && args_are(q, args, given, literals) && case
            == (if folded {
            Case::Simple
        } else {
            Case::Exact
        }) implies called(q, name, folded, args, values) == row_value(
        q.env,
        boxed_name(name, folded),
        values,
    ) by {
        assert(values.len() == given.len() && args.len() == given.len());
        if values.len() == 1 && name == "length"@ && !folded {
            reveal_strlit("length");
            reveal_strlit("concat");
            reveal_strlit("string");
            assert(boxed_name(name, folded) == name);
        } else {
            lemma_row_boxed(q.env, name, folded, values);
        }
    }
}

/// The names of the functions of texts differ.
pub(super) proof fn lemma_text_names()
    ensures
        "string"@ != "concat"@,
        "string"@ != "length"@,
        "string"@ != "substring"@,
        "string"@ != "indexOf"@,
        "string"@ != "between"@,
        "concat"@ != "length"@,
        "substring"@ != "concat"@,
        "substring"@ != "length"@,
        "substring"@ != "indexOf"@,
        "substring"@ != "between"@,
        "indexOf"@ != "concat"@,
        "indexOf"@ != "length"@,
        "indexOf"@ != "between"@,
        "between"@ != "concat"@,
        "between"@ != "length"@,
        calc_of("string"@) is None,
        calc_of("concat"@) is None,
        calc_of("substring"@) is None,
        calc_of("indexOf"@) is None,
        calc_of("between"@) is None,
{
    reveal_strlit("string");
    reveal_strlit("concat");
    reveal_strlit("length");
    reveal_strlit("substring");
    reveal_strlit("indexOf");
    reveal_strlit("between");
    reveal_strlit("add");
    reveal_strlit("subtract");
    reveal_strlit("multiply");
    reveal_strlit("divide");
    reveal_strlit("modulo");
    assert("string"@[0] != "concat"@[0]);
    assert("string"@[0] != "length"@[0]);
    assert("concat"@[0] != "length"@[0]);
    assert("indexOf"@[0] != "between"@[0]);
    assert("string"@[0] != "divide"@[0]);
    assert("string"@[0] != "modulo"@[0]);
    assert("concat"@[0] != "divide"@[0]);
    assert("concat"@[0] != "modulo"@[0]);
}

/// `string` of one value.
proof fn lemma_made_string(
    given: Seq<Val>,
    literals: Seq<Option<Literal>>,
    case: Case,
    r: Option<Term>,
)
    requires
        given.len() == 1,
        r is Some <==> writes(given[0].ty),
        r matches Some(t) ==> forall|q: Asked, w: World, at: Scope, v: Value|
            #![trigger string_of(q, given[0].ty, v), worth(w, given[0].term, at, v)]
            admits(w.module, w.env) && q.env == w.env && worth(w, given[0].term, at, v) ==> worth(
                w,
                t,
                at,
                string_of(q, given[0].ty, v),
            ),
    ensures
        match r {
            Some(t) => says_call("string"@, given, literals, case, t),
            None => boxed_by("string"@, given, literals, case),
        },
{
    let name = "string"@;
    lemma_text_names();
    assert forall|q: Asked, w: World, at: Scope, folded: bool, args: Seq<Expr>, values: Seq<Value>|
        #![trigger called(q, name, folded, args, values), each_worth(w, terms_of(given), at, values)]
        each_worth(w, terms_of(given), at, values) && args_are(q, args, given, literals) implies (
    match r {
        Some(t) => admits(w.module, w.env) && q.env == w.env ==> worth(
            w,
            t,
            at,
            called(q, name, folded, args, values),
        ),
        None => called(q, name, folded, args, values) == row_value(
            q.env,
            boxed_name(name, folded),
            values,
        ),
    }) by {
        assert(values.len() == 1 && args.len() == 1);
        assert(given[0].ty == type_in(q, args[0]));
        assert(terms_of(given)[0] == given[0].term);
        assert(worth(w, terms_of(given)[0], at, values[0]));
        if r is None {
            lemma_row_boxed(q.env, name, folded, values);
        }
    }
}

/// `concat()`.
proof fn lemma_made_empty(given: Seq<Val>, literals: Seq<Option<Literal>>, case: Case, r: Term)
    requires
        given.len() == 0,
        forall|x: means::Term| #[trigger]
            says_term(r.formal(), x) ==> x == means::Term::Const(Value::Str(""@)),
    ensures
        says_call("concat"@, given, literals, case, r),
{
    let name = "concat"@;
    lemma_text_names();
    reveal_strlit("");
    assert(""@ =~= Seq::<char>::empty());
    assert forall|q: Asked, w: World, at: Scope, folded: bool, args: Seq<Expr>, values: Seq<Value>|
        #![trigger called(q, name, folded, args, values), each_worth(w, terms_of(given), at, values)]
        args_are(q, args, given, literals) implies worth(
        w,
        r,
        at,
        called(q, name, folded, args, values),
    ) by {
        lemma_text_worth(w, r, at, ""@);
    }
}

/// `concat` with a value the module does not write.
proof fn lemma_made_unwritten(given: Seq<Val>, literals: Seq<Option<Literal>>, case: Case, n: int)
    requires
        0 <= n < given.len(),
        !writes(given[n].ty),
    ensures
        boxed_by("concat"@, given, literals, case),
{
    let name = "concat"@;
    lemma_text_names();
    assert forall|q: Asked, w: World, at: Scope, folded: bool, args: Seq<Expr>, values: Seq<Value>|
        #![trigger called(q, name, folded, args, values), each_worth(w, terms_of(given), at, values)]
        each_worth(w, terms_of(given), at, values) && args_are(
            q,
            args,
            given,
            literals,
        ) implies called(q, name, folded, args, values) == row_value(
        q.env,
        boxed_name(name, folded),
        values,
    ) by {
        assert(values.len() == given.len() && args.len() == given.len());
        assert(given[n].ty == type_in(q, args[n]));
        assert(!writes(type_in(q, args[n])));
        lemma_row_boxed(q.env, name, folded, values);
    }
}

/// Whether a term is what `string` writes of a value.
spec fn written_text(of: Val, t: Term) -> bool {
    &&& plainly(t.formal())
    &&& forall|q: Asked, w: World, at: Scope, v: Value|
        #![trigger string_of(q, of.ty, v), worth(w, of.term, at, v)]
        admits(w.module, w.env) && q.env == w.env && worth(w, of.term, at, v) ==> worth(
            w,
            t,
            at,
            string_of(q, of.ty, v),
        )
}

/// `concat` of the texts of some values.
proof fn lemma_made_concat(
    given: Seq<Val>,
    literals: Seq<Option<Literal>>,
    case: Case,
    all: Seq<Term>,
    r: Term,
)
    requires
        given.len() > 0,
        all.len() == given.len(),
        forall|i: int| 0 <= i < given.len() ==> writes((#[trigger] given[i]).ty),
        forall|i: int| 0 <= i < given.len() ==> written_text(given[i], #[trigger] all[i]),
        forall|w: World, at: Scope, values: Seq<Value>| #[trigger]
            all_worth(w, all, at, values) ==> worth(w, r, at, together(values, Seq::empty())),
    ensures
        says_call("concat"@, given, literals, case, r),
{
    let name = "concat"@;
    lemma_text_names();
    assert forall|q: Asked, w: World, at: Scope, folded: bool, args: Seq<Expr>, values: Seq<Value>|
        #![trigger called(q, name, folded, args, values), each_worth(w, terms_of(given), at, values)]
        admits(w.module, w.env) && q.env == w.env && each_worth(w, terms_of(given), at, values)
            && args_are(q, args, given, literals) implies worth(
        w,
        r,
        at,
        called(q, name, folded, args, values),
    ) by {
        assert(values.len() == given.len() && args.len() == given.len());
        let texts = strings_of(q, args, values);
        assert forall|i: int| 0 <= i < all.len() implies worth(
            w,
            #[trigger] all[i],
            at,
            texts[i],
        ) by {
            assert(terms_of(given)[i] == given[i].term);
            assert(worth(w, terms_of(given)[i], at, values[i]));
            assert(written_text(given[i], all[i]));
            assert(given[i].ty == type_in(q, args[i]));
        }
        assert(all_worth(w, all, at, texts));
        assert forall|i: int| 0 <= i < args.len() implies writes(
            #[trigger] type_in(q, args[i]),
        ) by {
            assert(given[i].ty == type_in(q, args[i]));
        }
    }
}

/// `substring` of one value.
proof fn lemma_made_substring(
    given: Seq<Val>,
    literals: Seq<Option<Literal>>,
    case: Case,
    r: Option<Term>,
)
    requires
        given.len() > 0,
        literals.len() == given.len(),
        r is Some <==> places(literals) is Some,
        r matches Some(t) ==> forall|w: World, at: Scope, values: Seq<Value>|
            #![trigger each_worth(w, terms_of(given), at, values)]
            admits(w.module, w.env) && each_worth(w, terms_of(given), at, values) ==> worth(
                w,
                t,
                at,
                if astral_in(w, values[0]) {
                    row_value(w.env, boxed_name("substring"@, case == Case::Simple), values)
                } else {
                    sliced_value(values[0], (places(literals)->0).0, (places(literals)->0).1)
                },
            ),
    ensures
        match r {
            Some(t) => says_call("substring"@, given, literals, case, t),
            None => boxed_by("substring"@, given, literals, case),
        },
{
    let name = "substring"@;
    lemma_text_names();
    assert forall|q: Asked, w: World, at: Scope, folded: bool, args: Seq<Expr>, values: Seq<Value>|
        #![trigger called(q, name, folded, args, values), each_worth(w, terms_of(given), at, values)]
        each_worth(w, terms_of(given), at, values) && args_are(q, args, given, literals) && case
            == (if folded {
            Case::Simple
        } else {
            Case::Exact
        }) implies (match r {
        Some(t) => admits(w.module, w.env) && q.env == w.env && q.own == w.module.tokenizers
            ==> worth(w, t, at, called(q, name, folded, args, values)),
        None => called(q, name, folded, args, values) == row_value(
            q.env,
            boxed_name(name, folded),
            values,
        ),
    }) by {
        assert(values.len() == given.len() && args.len() == given.len());
        assert(terms_of(given)[0] == given[0].term);
        assert(worth(w, terms_of(given)[0], at, values[0]));
        if args.len() == 2 || args.len() == 3 {
            assert(written(literals[1]) == literal_in(args[1]));
            lemma_written(literals[1], args[1]);
            if args.len() == 3 {
                assert(written(literals[2]) == literal_in(args[2]));
                lemma_written(literals[2], args[2]);
            }
        }
        if r is None {
            lemma_row_boxed(q.env, name, folded, values);
        } else if admits(w.module, w.env) && q.env == w.env && q.own == w.module.tokenizers {
            lemma_row_boxed(q.env, name, folded, values);
            assert(astral(q, values[0]) == astral_in(w, values[0]));
            assert(folded == (case == Case::Simple));
        }
    }
}

/// `indexOf`.
proof fn lemma_made_index(
    given: Seq<Val>,
    literals: Seq<Option<Literal>>,
    case: Case,
    r: Option<Term>,
)
    requires
        given.len() > 0,
        literals.len() == given.len(),
        r is Some <==> sought(literals) is Some,
        r matches Some(t) ==> forall|w: World, at: Scope, v: Value|
            #![trigger worth(w, given[0].term, at, v)]
            admits(w.module, w.env) && worth(w, given[0].term, at, v) ==> worth(
                w,
                t,
                at,
                found_value(
                    v,
                    (sought(literals)->0).0,
                    (sought(literals)->0).1,
                    case == Case::Simple,
                ),
            ),
    ensures
        match r {
            Some(t) => says_call("indexOf"@, given, literals, case, t),
            None => boxed_by("indexOf"@, given, literals, case),
        },
{
    let name = "indexOf"@;
    lemma_text_names();
    assert forall|q: Asked, w: World, at: Scope, folded: bool, args: Seq<Expr>, values: Seq<Value>|
        #![trigger called(q, name, folded, args, values), each_worth(w, terms_of(given), at, values)]
        each_worth(w, terms_of(given), at, values) && args_are(q, args, given, literals) && case
            == (if folded {
            Case::Simple
        } else {
            Case::Exact
        }) implies (match r {
        Some(t) => admits(w.module, w.env) ==> worth(
            w,
            t,
            at,
            called(q, name, folded, args, values),
        ),
        None => called(q, name, folded, args, values) == row_value(
            q.env,
            boxed_name(name, folded),
            values,
        ),
    }) by {
        assert(values.len() == given.len() && args.len() == given.len());
        assert(terms_of(given)[0] == given[0].term);
        assert(worth(w, terms_of(given)[0], at, values[0]));
        if args.len() == 2 || args.len() == 3 {
            assert(written(literals[1]) == literal_in(args[1]));
            lemma_written(literals[1], args[1]);
            if args.len() == 3 {
                assert(written(literals[2]) == literal_in(args[2]));
                lemma_written(literals[2], args[2]);
            }
        }
        if r is None {
            lemma_row_boxed(q.env, name, folded, values);
        }
    }
}

/// `between`.
proof fn lemma_made_between(
    given: Seq<Val>,
    literals: Seq<Option<Literal>>,
    case: Case,
    r: Option<Term>,
)
    requires
        given.len() > 0,
        literals.len() == given.len(),
        r is Some <==> sides_sought(literals) is Some,
        r matches Some(t) ==> forall|w: World, at: Scope, v: Value|
            #![trigger worth(w, given[0].term, at, v)]
            admits(w.module, w.env) && worth(w, given[0].term, at, v) ==> worth(
                w,
                t,
                at,
                between_value(v, sides_sought(literals)->0, case == Case::Simple),
            ),
    ensures
        match r {
            Some(t) => says_call("between"@, given, literals, case, t),
            None => boxed_by("between"@, given, literals, case),
        },
{
    let name = "between"@;
    lemma_text_names();
    assert forall|q: Asked, w: World, at: Scope, folded: bool, args: Seq<Expr>, values: Seq<Value>|
        #![trigger called(q, name, folded, args, values), each_worth(w, terms_of(given), at, values)]
        each_worth(w, terms_of(given), at, values) && args_are(q, args, given, literals) && case
            == (if folded {
            Case::Simple
        } else {
            Case::Exact
        }) implies (match r {
        Some(t) => admits(w.module, w.env) ==> worth(
            w,
            t,
            at,
            called(q, name, folded, args, values),
        ),
        None => called(q, name, folded, args, values) == row_value(
            q.env,
            boxed_name(name, folded),
            values,
        ),
    }) by {
        assert(values.len() == given.len() && args.len() == given.len());
        assert(terms_of(given)[0] == given[0].term);
        assert(worth(w, terms_of(given)[0], at, values[0]));
        if args.len() == 3 || args.len() == 4 {
            assert(written(literals[1]) == literal_in(args[1]));
            lemma_written(literals[1], args[1]);
            assert(written(literals[2]) == literal_in(args[2]));
            lemma_written(literals[2], args[2]);
            if args.len() == 4 {
                assert(written(literals[3]) == literal_in(args[3]));
                lemma_written(literals[3], args[3]);
            }
        }
        if r is None {
            lemma_row_boxed(q.env, name, folded, values);
        }
    }
}

} // verus!

/// The node of a function that this lowering makes itself. `None` where the
/// function's row or a box says it.
#[verus_spec(r =>
    requires
        given@.len() == literals@.len(),
        forall|i: int| 0 <= i < given@.len() ==> plainly((#[trigger] given@[i]).term.formal()),
        calc_of(name@) is None || given@.len() != 2,
    ensures
        match r {
            Some(t) => plainly(t.formal()) && says_call(name@, given@, literals@, case, t),
            None => boxed_by(name@, given@, literals@, case),
        },
)]
fn made(name: &str, given: &[Val], literals: &[Option<Literal>], case: Case) -> Option<Term> {
    proof! {
        reveal_strlit("string");
        reveal_strlit("concat");
        reveal_strlit("length");
        reveal_strlit("substring");
        reveal_strlit("indexOf");
        reveal_strlit("between");
    }
    if name == "string" {
        if given.len() == 1 {
            let r = printed(&given[0]);
            proof! { lemma_made_string(given@, literals@, case, r); }
            return r;
        }
        proof! { lemma_made_boxed(name@, given@, literals@, case); }
        return None;
    }
    if name == "concat" {
        return joined_texts(given, literals, case);
    }
    if given.is_empty() {
        proof! { lemma_made_boxed(name@, given@, literals@, case); }
        return None;
    }
    let of = &given[0].term;
    if name == "substring" {
        #[expect(clippy::manual_map, reason = "a closure has no contract for the proof")]
        let r = match sliced_of(of, literals) {
            Some(cut) => Some(guarded_slice(given, literals, case, cut)),
            None => None,
        };
        proof! { lemma_made_substring(given@, literals@, case, r); }
        return r;
    }
    if name == "indexOf" {
        let r = found_at(of, literals, case);
        proof! { lemma_made_index(given@, literals@, case, r); }
        return r;
    }
    if name == "between" {
        let r = taken_between(of, literals, case);
        proof! { lemma_made_between(given@, literals@, case, r); }
        return r;
    }
    proof! { lemma_made_boxed(name@, given@, literals@, case); }
    None
}

/// `concat` of values, where the module writes each of them as a text itself.
#[verus_spec(r =>
    requires
        given@.len() == literals@.len(),
        forall|i: int| 0 <= i < given@.len() ==> plainly((#[trigger] given@[i]).term.formal()),
    ensures
        match r {
            Some(t) => plainly(t.formal()) && says_call("concat"@, given@, literals@, case, t),
            None => boxed_by("concat"@, given@, literals@, case),
        },
)]
fn joined_texts(
    given: &[Val],
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(unused_variables, reason = "only the proof reads it")
    )]
    literals: &[Option<Literal>],
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(unused_variables, reason = "only the proof reads it")
    )]
    case: Case,
) -> Option<Term> {
    if given.is_empty() {
        let r = Term::text("");
        proof! { lemma_made_empty(given@, literals@, case, r); }
        return Some(r);
    }
    let mut all: Vec<Term> = Vec::new();
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= given@.len(),
            all@.len() == n,
            forall|i: int| 0 <= i < given@.len() ==> plainly((#[trigger] given@[i]).term.formal()),
            forall|i: int| 0 <= i < n ==> writes((#[trigger] given@[i]).ty),
            forall|i: int| 0 <= i < n ==> written_text(given@[i], #[trigger] all@[i]),
        decreases given@.len() - n,
    ))]
    while n < given.len() {
        let text = printed(&given[n]);
        match text {
            Some(text) => all.push(text),
            None => {
                proof! { lemma_made_unwritten(given@, literals@, case, n as int); }
                return None;
            }
        }
        n += 1;
    }
    proof_decl! { let ghost said = all@; }
    let r = concat(all);
    proof! { lemma_made_concat(given@, literals@, case, said, r); }
    Some(r)
}

/// A place of a text that the query writes. Elasticsearch keeps 32 bits of one,
/// so a longer number is left to a box.
#[verus_spec(r =>
    ensures
        match r {
            Some(n) => place_written(*literal) == Some(n as int),
            None => place_written(*literal) is None,
        },
)]
#[expect(clippy::ref_option, reason = "the proof names the literal itself")]
pub(super) fn place(literal: &Option<Literal>) -> Option<i64> {
    match literal {
        Some(Literal::Int(n)) if *n >= -0x8000_0000 && *n <= 0x7fff_ffff => Some(*n),
        _ => None,
    }
}

/// `substring`, from a place or between two.
#[verus_spec(r =>
    requires
        plainly(of.formal()),
    ensures
        r is Some <==> places(literals@) is Some,
        r matches Some(t) ==> plainly(t.formal()) && forall|w: World, at: Scope, v: Value|
            #![trigger worth(w, *of, at, v)]
            admits(w.module, w.env) && worth(w, *of, at, v) ==> worth(
                w,
                t,
                at,
                sliced_value(v, (places(literals@)->0).0, (places(literals@)->0).1),
            ),
)]
fn sliced_of(of: &Term, literals: &[Option<Literal>]) -> Option<Term> {
    if literals.len() == 2 {
        let from = place(&literals[1])?;
        Some(cut(of, from, None))
    } else if literals.len() == 3 {
        let from = place(&literals[1])?;
        let to = place(&literals[2])?;
        Some(cut(of, from, Some(to)))
    } else {
        None
    }
}

/// The name of the function an operator is.
#[verus_spec(r =>
    ensures
        calc is Add ==> r@ == "add"@,
        calc is Subtract ==> r@ == "subtract"@,
        calc is Multiply ==> r@ == "multiply"@,
        calc is Divide ==> r@ == "divide"@,
        calc is Modulo ==> r@ == "modulo"@,
)]
const fn calc_name(calc: Calc) -> &'static str {
    match calc {
        Calc::Add => "add",
        Calc::Subtract => "subtract",
        Calc::Multiply => "multiply",
        Calc::Divide => "divide",
        Calc::Modulo => "modulo",
    }
}

/// A value as `string` writes it. `None` where how it does is not one of the
/// module's own ways.
#[verus_spec(r =>
    requires
        plainly(of.term.formal()),
    ensures
        r is Some <==> writes(of.ty),
        r matches Some(t) ==> written_text(*of, t),
)]
fn printed(of: &Val) -> Option<Term> {
    proof_decl! { let ghost (ty, term) = (of.ty, of.term); }
    match of.ty {
        Ty::Text | Ty::Null => {
            let r = of.term.again();
            proof! { lemma_printed_itself(*of, r); }
            Some(r)
        }
        Ty::Int | Ty::Long | Ty::Bool => {
            let r = cast_to_text(of);
            proof! { lemma_printed_cast(*of, r); }
            Some(r)
        }
        Ty::Ip => {
            let six = written_as_ipv6(of);
            let java = java_writes(of);
            let text = cast_to_text(of);
            proof_decl! { let ghost (a, b, c) = (six, java, text); }
            let r = Term::choose(vec![(six, java)], Some(text));
            proof! { lemma_printed_address(*of, a, b, c, r); }
            Some(r)
        }
        Ty::Unknown => {
            // A `double` and a date are written in Java's form.
            let own = own_form(of);
            let first = java_writes(of);
            let six = written_as_ipv6(of);
            let second = java_writes(of);
            let text = cast_to_text(of);
            proof_decl! { let ghost (a, b, c, d, e) = (own, first, six, second, text); }
            let r = Term::choose(vec![(own, first), (six, second)], Some(text));
            proof! { lemma_printed_unknown(*of, a, b, c, d, e, r); }
            Some(r)
        }
        _ => None,
    }
}

/// Whether a value is one that Java writes in its own way.
#[verus_spec(r =>
    requires
        plainly(of.term.formal()),
    ensures
        forall|w: World, at: Scope, v: Value|
            #![trigger worth(w, of.term, at, v)]
            worth(w, of.term, at, v) ==> true_when(w, r, at, v is Real || v is Time),
)]
fn own_form(of: &Val) -> Predicate {
    let args = vec![of.term.again()];
    proof_decl! { let ghost given = args@; }
    proof! { assert(given =~= seq![given[0]]); }
    let kind = Term::call("type_of", args);
    proof_decl! { let ghost said = kind; }
    let number = Term::text("real");
    let date = Term::text("time");
    proof_decl! { let ghost words = seq![number, date]; }
    let own = vec![number, date];
    proof! { assert(own@ =~= words); }
    let r = test(kind, Op::Eq(None), own);
    proof! {
        reveal_strlit("real");
        reveal_strlit("time");
        reveal_strlit("missing");
        assert forall|w: World, at: Scope, v: Value|
            #![trigger worth(w, of.term, at, v)]
            worth(w, of.term, at, v) implies true_when(w, r, at, v is Real || v is Time) by {
            assert(given[0].formal() == of.term.formal());
            lemma_type_of(w, said, given[0], at, v);
            lemma_text_worth(w, words[0], at, "real"@);
            lemma_text_worth(w, words[1], at, "time"@);
            let values = seq![Value::Str("real"@), Value::Str("time"@)];
            assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(
                w,
                p,
                at,
                v is Real || v is Time,
            ) by {
                lemma_tests_tell(w, p, said, Op::Eq(None), words, at, type_said(v), values);
                lemma_own_form(w.env, w.module.tokenizers, v);
            }
        }
    }
    r
}

verus! {

/// What `type_of` gives of a value.
proof fn lemma_type_of(w: World, kind: Term, of: Term, at: Scope, v: Value)
    requires
        forall|x: means::Term| #[trigger]
            says_term(kind.formal(), x) ==> (x matches means::Term::Call(f, xs, false) && terms_say(
                each(seq![of]),
                xs,
            ) && says_function(call_json("type_of"@, each(seq![of])), f)),
        worth(w, of, at, v),
    ensures
        worth(w, kind, at, type_said(v)),
{
    assert forall|x: means::Term| #[trigger] says_term(kind.formal(), x) implies gives(
        w,
        x,
        at,
        type_said(v),
    ) by {
        let (f, xs) = (x->Call_0, x->Call_1);
        lemma_known("type_of"@, each(seq![of]), f);
        let all = each(seq![of])->List_0;
        assert(all.len() == 1 && all[0] == of.formal());
        lemma_type_gives(w, xs, at, v);
    }
}

/// `real` and `time` name the types of those values and of no other.
proof fn lemma_own_names(v: Value)
    ensures
        (type_name(v) == "real"@) == (v is Real),
        (type_name(v) == "time"@) == (v is Time),
{
    reveal_strlit("real");
    reveal_strlit("time");
    match v {
        Value::Missing => {
            reveal_strlit("missing");
            assert("missing"@.len() != 4);
        },
        Value::Bool(_) => {
            reveal_strlit("bool");
            assert("bool"@[0] != "real"@[0] && "bool"@[0] != "time"@[0]);
        },
        Value::Int(_) => {
            reveal_strlit("int");
            assert("int"@.len() != 4);
        },
        Value::Real(_) => {
            assert("time"@[0] != "real"@[0]);
        },
        Value::Str(_) => {
            reveal_strlit("string");
            assert("string"@.len() != 4);
        },
        Value::Time(_) => {
            assert("time"@[0] != "real"@[0]);
        },
        Value::Duration(_) => {
            reveal_strlit("duration");
            assert("duration"@.len() != 4);
        },
        Value::Ip(..) => {
            reveal_strlit("ip");
            assert("ip"@.len() != 4);
        },
        Value::List(_) => {
            reveal_strlit("list");
            assert("list"@[0] != "real"@[0] && "list"@[0] != "time"@[0]);
        },
        Value::Map(_) => {
            reveal_strlit("map");
            assert("map"@.len() != 4);
        },
    }
}

/// Two texts are equal to `==` as they are.
proof fn lemma_eq_texts(e: Env, own: Map<Seq<char>, Seq<char>>, a: Seq<char>, b: Seq<char>)
    ensures
        (compare(
            e,
            own,
            plain(means::Op::Eq, LetterCase::Exact),
            Value::Str(a),
            Value::Str(b),
        ) is True) == (a == b),
{
    reveal_with_fuel(one, 2);
}

/// One of two texts is met.
proof fn lemma_one_of_two(
    e: Env,
    own: Map<Seq<char>, Seq<char>>,
    name: Seq<char>,
    a: Seq<char>,
    b: Seq<char>,
)
    ensures
        one_meets(
            e,
            own,
            means::Op::Eq,
            LetterCase::Exact,
            Value::Str(name),
            seq![Value::Str(a), Value::Str(b)],
        ) == (name == a || name == b),
{
    hide(compare);
    reveal_with_fuel(one, 2);
    let values = seq![Value::Str(a), Value::Str(b)];
    let test = plain(means::Op::Eq, LetterCase::Exact);
    let all = listed(one(Value::Str(name)));
    assert(all =~= seq![Value::Str(name)]);
    lemma_eq_texts(e, own, name, a);
    lemma_eq_texts(e, own, name, b);
    if name == a {
        assert(compare(e, own, test, all[0], values[0]) is True);
    }
    if name == b {
        assert(compare(e, own, test, all[0], values[1]) is True);
    }
}

/// A type is `real` or `time` as its value is.
proof fn lemma_own_form(e: Env, own: Map<Seq<char>, Seq<char>>, v: Value)
    ensures
        one_meets(
            e,
            own,
            means::Op::Eq,
            LetterCase::Exact,
            type_said(v),
            seq![Value::Str("real"@), Value::Str("time"@)],
        ) == (v is Real || v is Time),
{
    hide(compare);
    lemma_own_names(v);
    if v is Missing {
        reveal_with_fuel(one, 2);
        let kind = type_said(v);
        assert(listed(one(kind))[0] is Missing);
        reveal(compare);
    } else {
        lemma_one_of_two(e, own, type_name(v), "real"@, "time"@);
    }
}

/// A text begins with `::ffff:`, as the module asks it.
proof fn lemma_ipv6_prefix(e: Env, own: Map<Seq<char>, Seq<char>>, op: means::Op, c: Value)
    requires
        op is Prefix,
        c is Str || c is Missing,
    ensures
        one_meets(e, own, op, LetterCase::Exact, c, seq![Value::Str("::ffff:"@)]) == (
        c matches Value::Str(s) && starts(s, "::ffff:"@)),
{
    reveal(on_texts);
    reveal_with_fuel(one, 2);
    let values = seq![Value::Str("::ffff:"@)];
    let test = plain(op, LetterCase::Exact);
    assert(listed(one(c)) =~= seq![c]);
    if let Value::Str(s) = c {
        assert((compare(e, own, test, c, values[0]) is True) == starts(s, "::ffff:"@));
        if starts(s, "::ffff:"@) {
            assert(compare(e, own, test, listed(one(c))[0], values[0]) is True);
        }
    }
}

/// A text is itself.
proof fn lemma_printed_itself(of: Val, r: Term)
    requires
        of.ty is Text || of.ty is Null,
        r.formal() == of.term.formal(),
        plainly(of.term.formal()),
    ensures
        written_text(of, r),
{
}

/// A call of `cast` to a text gives a value its text.
spec fn casts_text(of: Term, r: Term) -> bool {
    forall|w: World, at: Scope, v: Value| #[trigger]
        worth(w, of, at, v) ==> worth(
            w,
            r,
            at,
            match as_text(v) {
                Some(s) => Value::Str(s),
                None => Value::Missing,
            },
        )
}

/// A whole number or a truth value is cast.
proof fn lemma_printed_cast(of: Val, r: Term)
    requires
        of.ty is Int || of.ty is Long || of.ty is Bool,
        plainly(r.formal()),
        casts_text(of.term, r),
    ensures
        written_text(of, r),
{
}

/// An address is cast, but for one written as IPv6 that may be an IPv4 address.
proof fn lemma_printed_address(of: Val, six: Predicate, java: Term, text: Term, r: Term)
    requires
        of.ty is Ip,
        plainly(r.formal()),
        forall|x: means::Term| #[trigger]
            says_term(r.formal(), x) ==> (x matches means::Term::Choose(ps, other) && cases_say(
                seq![(six, java)],
                ps,
            ) && (other matches Some(o) && says_term(text.formal(), *o))),
        asks_prefix(of.term, six),
        asks_java(of.term, java),
        casts_text(of.term, text),
    ensures
        written_text(of, r),
{
    assert forall|q: Asked, w: World, at: Scope, v: Value|
        #![trigger string_of(q, of.ty, v), worth(w, of.term, at, v)]
        admits(w.module, w.env) && q.env == w.env && worth(w, of.term, at, v) implies worth(
        w,
        r,
        at,
        string_of(q, of.ty, v),
    ) by {
        let u = string_of(q, of.ty, v);
        let is = ipv6_written(v);
        let said = answer(q.env, "string"@, seq![v]);
        let plain = match as_text(v) {
            Some(s) => Value::Str(s),
            None => Value::Missing,
        };
        assert(true_when(w, six, at, is));
        assert(worth(w, java, at, said));
        assert(worth(w, text, at, plain));
        assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(
            w,
            x,
            at,
            u,
        ) by {
            let (cases, other) = (x->Choose_0, x->Choose_1);
            assert(cases.len() == 1);
            assert(says((seq![(six, java)][0]).0.formal(), cases[0].0));
            assert(says_term((seq![(six, java)][0]).1.formal(), cases[0].1));
            lemma_choose_one(w, x, at, is, said, plain);
        }
    }
}

/// Where the type is not known, also a real number and a time are Java's.
proof fn lemma_printed_unknown(
    of: Val,
    own: Predicate,
    first: Term,
    six: Predicate,
    second: Term,
    text: Term,
    r: Term,
)
    requires
        of.ty is Unknown,
        plainly(r.formal()),
        forall|x: means::Term| #[trigger]
            says_term(r.formal(), x) ==> (x matches means::Term::Choose(ps, other) && cases_say(
                seq![(own, first), (six, second)],
                ps,
            ) && (other matches Some(o) && says_term(text.formal(), *o))),
        forall|w: World, at: Scope, v: Value|
            #![trigger worth(w, of.term, at, v)]
            worth(w, of.term, at, v) ==> true_when(w, own, at, v is Real || v is Time),
        asks_prefix(of.term, six),
        asks_java(of.term, first),
        asks_java(of.term, second),
        casts_text(of.term, text),
    ensures
        written_text(of, r),
{
    assert forall|q: Asked, w: World, at: Scope, v: Value|
        #![trigger string_of(q, of.ty, v), worth(w, of.term, at, v)]
        admits(w.module, w.env) && q.env == w.env && worth(w, of.term, at, v) implies worth(
        w,
        r,
        at,
        string_of(q, of.ty, v),
    ) by {
        let u = string_of(q, of.ty, v);
        let java = v is Real || v is Time;
        let is = ipv6_written(v);
        let said = answer(q.env, "string"@, seq![v]);
        let plain = match as_text(v) {
            Some(s) => Value::Str(s),
            None => Value::Missing,
        };
        assert(true_when(w, own, at, java));
        assert(true_when(w, six, at, is));
        assert(worth(w, first, at, said));
        assert(worth(w, second, at, said));
        assert(worth(w, text, at, plain));
        assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(
            w,
            x,
            at,
            u,
        ) by {
            let (cases, other) = (x->Choose_0, x->Choose_1);
            let all = seq![(own, first), (six, second)];
            assert(cases.len() == 2);
            assert(says((all[0]).0.formal(), cases[0].0) && says_term(
                (all[0]).1.formal(),
                cases[0].1,
            ));
            assert(says((all[1]).0.formal(), cases[1].0) && says_term(
                (all[1]).1.formal(),
                cases[1].1,
            ));
            lemma_choose_two(w, x, at, java, is, said, said, plain);
        }
    }
}

/// What the predicate of an address written as IPv6 tells.
spec fn asks_prefix(of: Term, p: Predicate) -> bool {
    forall|w: World, at: Scope, v: Value|
        #![trigger worth(w, of, at, v)]
        worth(w, of, at, v) ==> true_when(w, p, at, ipv6_written(v))
}

/// What the box of `string` of a value is.
spec fn asks_java(of: Term, r: Term) -> bool {
    forall|w: World, at: Scope, v: Value|
        #![trigger worth(w, of, at, v)]
        admits(w.module, w.env) && worth(w, of, at, v) ==> worth(
            w,
            r,
            at,
            answer(w.env, "string"@, seq![v]),
        )
}

/// A choice of one case and another.
proof fn lemma_choose_one(w: World, x: means::Term, at: Scope, is: bool, a: Value, b: Value)
    requires
        x matches means::Term::Choose(cases, other) && cases.len() == 1 && tells(
            w,
            cases[0].0,
            at,
            is,
        ) && gives(w, cases[0].1, at, a) && (other matches Some(o) && gives(w, *o, at, b)),
    ensures
        gives(
            w,
            x,
            at,
            if is {
                a
            } else {
                b
            },
        ),
{
    let cases = x->Choose_0;
    let other = x->Choose_1;
    reveal(tells);
    reveal(gives);
    assert forall|here: Scope| #[trigger] alike(here, at) implies (
    opentide_semantics::meaning::term(w, x, here) matches Ok(u) && u == if is {
        a
    } else {
        b
    }) by {
        opentide_semantics::spelled::lemma_choose(w, cases, other, here);
        assert(alike(here.part(0), at));
        assert(alike(here.part(1), at));
        reveal_with_fuel(opentide_semantics::meaning::first_case, 3);
    }
}

/// A choice of two cases and another.
proof fn lemma_choose_two(
    w: World,
    x: means::Term,
    at: Scope,
    first: bool,
    second: bool,
    a: Value,
    b: Value,
    c: Value,
)
    requires
        x matches means::Term::Choose(cases, other) && cases.len() == 2 && tells(
            w,
            cases[0].0,
            at,
            first,
        ) && gives(w, cases[0].1, at, a) && tells(w, cases[1].0, at, second) && gives(
            w,
            cases[1].1,
            at,
            b,
        ) && (other matches Some(o) && gives(w, *o, at, c)),
    ensures
        gives(
            w,
            x,
            at,
            if first {
                a
            } else if second {
                b
            } else {
                c
            },
        ),
{
    let cases = x->Choose_0;
    let other = x->Choose_1;
    reveal(tells);
    reveal(gives);
    assert forall|here: Scope| #[trigger] alike(here, at) implies (
    opentide_semantics::meaning::term(w, x, here) matches Ok(u) && u == if first {
        a
    } else if second {
        b
    } else {
        c
    }) by {
        opentide_semantics::spelled::lemma_choose(w, cases, other, here);
        assert(alike(here.part(0), at));
        assert(alike(here.part(1), at));
        assert(alike(here.part(2), at));
        reveal_with_fuel(opentide_semantics::meaning::first_case, 4);
    }
}

} // verus!

#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        casts_text(of.term, r),
)]
fn cast_to_text(of: &Val) -> Term {
    let value = of.term.again();
    proof_decl! { let ghost said = value; }
    let r = as_a(value, Kind::Str, None);
    proof! {
        assert forall|w: World, at: Scope, v: Value| #[trigger] worth(w, of.term, at, v) implies worth(
            w,
            r,
            at,
            match as_text(v) {
                Some(s) => Value::Str(s),
                None => Value::Missing,
            },
        ) by {
            assert(worth(w, said, at, v));
            lemma_cast_text(v);
        }
    }
    r
}

verus! {

/// "A value that is no text" becomes its text.
proof fn lemma_cast_text(v: Value)
    ensures
        as_kind(v, Kind::Str, None) == match as_text(v) {
            Some(s) => Value::Str(s),
            None => Value::Missing,
        },
{
    reveal(cast);
    reveal_with_fuel(one, 2);
    lemma_one_is_settled(v);
}

} // verus!

/// What Elasticsearch writes of one value, as a box.
#[verus_spec(r =>
    requires
        plainly(of.term.formal()),
    ensures
        plainly(r.formal()),
        asks_java(of.term, r),
)]
fn java_writes(of: &Val) -> Term {
    let args = vec![of.term.again()];
    proof_decl! { let ghost given = args@; }
    proof! { assert(given =~= seq![given[0]]); }
    let r = pure("string", args);
    proof! {
        assert forall|w: World, at: Scope, v: Value|
            #![trigger worth(w, of.term, at, v)]
            admits(w.module, w.env) && worth(w, of.term, at, v) implies worth(
            w,
            r,
            at,
            answer(w.env, "string"@, seq![v]),
        ) by {
            assert(given[0].formal() == of.term.formal());
            assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(
                w,
                x,
                at,
                answer(w.env, "string"@, seq![v]),
            ) by {
                lemma_asks_worth(w, x, "string"@, given, at, seq![v]);
            }
        }
    }
    r
}

/// `length` of a text in characters.
#[verus_spec(r =>
    ensures
        made_call(r, char_length(), seq![of]),
        plainly(r.formal()),
)]
pub(super) fn chars(of: Term) -> Term {
    proof_decl! { let ghost given = seq![of]; }
    let args = vec![of];
    proof! { assert(args@ =~= given); }
    let call = Term::call("length", args);
    proof_decl! { let ghost first = call; }
    let r = call.with("unit", "char");
    proof! { lemma_char_made(first, r, given); }
    r
}

/// Whether a text has a character of two UTF-16 units: its length in those is more than
/// its length in characters.
#[verus_spec(r =>
    requires
        plainly(of.formal()),
    ensures
        forall|w: World, at: Scope, v: Value|
            #![trigger worth(w, *of, at, v)]
            worth(w, *of, at, v) ==> true_when(w, r, at, astral_in(w, v)),
)]
fn astral_text(of: &Term) -> Predicate {
    let one = of.again();
    proof_decl! { let ghost said_one = one; }
    let first = utf16(one);
    let two = of.again();
    proof_decl! { let ghost said_two = two; }
    let second = chars(two);
    proof_decl! { let ghost (long, short) = (first, second); let ghost given = seq![second]; }
    let r = test(first, Op::Gt, vec![second]);
    proof! {
        assert forall|w: World, at: Scope, v: Value|
            #![trigger worth(w, *of, at, v)]
            worth(w, *of, at, v) implies true_when(w, r, at, astral_in(w, v)) by {
            assert(worth(w, said_one, at, v));
            assert(worth(w, said_two, at, v));
            lemma_length_out(w.env, v);
            lemma_char_length_out(w.env, v);
            lemma_call_worth(w, long, utf16_length(), seq![said_one], at, seq![v], length_value(v));
            lemma_call_worth(w, short, char_length(), seq![said_two], at, seq![v], text_units(v, TextUnit::Char));
            assert(!(text_units(v, TextUnit::Char) is List));
            assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(
                w,
                p,
                at,
                astral_in(w, v),
            ) by {
                lemma_tests_tell(
                    w,
                    p,
                    long,
                    Op::Gt,
                    given,
                    at,
                    length_value(v),
                    seq![text_units(v, TextUnit::Char)],
                );
            }
        }
    }
    r
}

/// The box of a function of these.
#[verus_spec(r =>
    requires
        name@ == "substring"@,
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, values: Seq<Value>|
            #![trigger worth(w, r, at, row_value(w.env, boxed_name(name@, folded), values))]
            admits(w.module, w.env) && each_worth(w, terms_of(given@), at, values) ==> worth(
                w,
                r,
                at,
                row_value(w.env, boxed_name(name@, folded), values),
            ),
)]
fn boxed_of(name: &str, folded: bool, given: &[Val]) -> Term {
    let mut terms: Vec<Term> = Vec::new();
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= given@.len(),
            terms@.len() == n,
            forall|i: int| 0 <= i < n ==> (#[trigger] terms@[i]).formal() == given@[i].term.formal(),
        decreases given@.len() - n,
    ))]
    while n < given.len() {
        terms.push(given[n].term.again());
        n += 1;
    }
    let mut full = name.to_owned();
    if folded {
        full.push('~');
    }
    proof! {
        reveal_strlit("~");
        reveal_strlit("substring");
        reveal_strlit("add");
        reveal_strlit("subtract");
        reveal_strlit("multiply");
        reveal_strlit("length");
        assert(full@ =~= boxed_name(name@, folded));
        if folded {
            assert(full@.last() == '~');
        }
        assert(name@.len() == 9 && "add"@.len() == 3 && "subtract"@.len() == 8
            && "multiply"@.len() == 8 && "length"@.len() == 6);
        assert(full@.len() >= 9);
    }
    proof_decl! { let ghost made = terms@; }
    let r = box_row(&full, terms);
    proof! {
        assert forall|w: World, at: Scope, values: Seq<Value>|
            #![trigger worth(w, r, at, row_value(w.env, boxed_name(name@, folded), values))]
            admits(w.module, w.env) && each_worth(w, terms_of(given@), at, values) implies worth(
            w,
            r,
            at,
            row_value(w.env, boxed_name(name@, folded), values),
        ) by {
            assert(each_worth(w, made, at, values)) by {
                assert(made.len() == terms_of(given@).len());
                assert forall|i: int| 0 <= i < made.len() implies plainly((#[trigger] made[i]).formal())
                    && worth(w, made[i], at, values[i]) by {
                    assert(terms_of(given@)[i] == given@[i].term);
                    assert(made[i].formal() == given@[i].term.formal());
                }
            }
        }
    }
    r
}

/// What a script cuts of a text, where it has no character of two UTF-16 units, and a box
/// where it has one.
#[verus_spec(r =>
    requires
        given@.len() > 0,
        places(literals@) is Some,
        plainly(cut.formal()),
        forall|w: World, at: Scope, v: Value|
            #![trigger worth(w, given@[0].term, at, v)]
            admits(w.module, w.env) && worth(w, given@[0].term, at, v) ==> worth(
                w,
                cut,
                at,
                sliced_value(v, (places(literals@)->0).0, (places(literals@)->0).1),
            ),
        plainly(given@[0].term.formal()),
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, values: Seq<Value>|
            #![trigger each_worth(w, terms_of(given@), at, values)]
            admits(w.module, w.env) && each_worth(w, terms_of(given@), at, values) ==> worth(
                w,
                r,
                at,
                if astral_in(w, values[0]) {
                    row_value(
                        w.env,
                        boxed_name("substring"@, case == Case::Simple),
                        values,
                    )
                } else {
                    sliced_value(
                        values[0],
                        (places(literals@)->0).0,
                        (places(literals@)->0).1,
                    )
                },
            ),
)]
fn guarded_slice(given: &[Val], literals: &[Option<Literal>], case: Case, cut: Term) -> Term {
    // The places are named by the proof alone.
    let _ = literals;
    let folded = matches!(case, Case::Simple);
    let guard = astral_text(&given[0].term);
    let boxed = boxed_of("substring", folded, given);
    proof_decl! { let ghost (when, then, other) = (guard, boxed, cut); }
    let r = Term::choose(vec![(guard, boxed)], Some(cut));
    proof! {
        reveal_strlit("substring");
        assert forall|w: World, at: Scope, values: Seq<Value>|
            #![trigger each_worth(w, terms_of(given@), at, values)]
            admits(w.module, w.env) && each_worth(w, terms_of(given@), at, values) implies worth(
            w,
            r,
            at,
            if astral_in(w, values[0]) {
                row_value(w.env, boxed_name("substring"@, folded), values)
            } else {
                sliced_value(
                    values[0],
                    (places(literals@)->0).0,
                    (places(literals@)->0).1,
                )
            },
        ) by {
            assert(terms_of(given@)[0] == given@[0].term);
            assert(worth(w, given@[0].term, at, values[0]));
            assert(true_when(w, when, at, astral_in(w, values[0])));
            assert(worth(w, then, at, row_value(w.env, boxed_name("substring"@, folded), values)));
            assert(worth(
                w,
                other,
                at,
                sliced_value(values[0], (places(literals@)->0).0, (places(literals@)->0).1),
            ));
            let is = astral_in(w, values[0]);
            let a = row_value(w.env, boxed_name("substring"@, folded), values);
            let b = sliced_value(values[0], (places(literals@)->0).0, (places(literals@)->0).1);
            assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(
                w,
                x,
                at,
                if is {
                    a
                } else {
                    b
                },
            ) by {
                let (cases, last) = (x->Choose_0, x->Choose_1);
                let all = seq![(when, then)];
                assert(cases.len() == 1);
                assert(says((all[0]).0.formal(), cases[0].0));
                assert(says_term((all[0]).1.formal(), cases[0].1));
                lemma_choose_one(w, x, at, is, a, b);
            }
        }
    }
    r
}

/// Whether a value is written as IPv6 and may be an IPv4 address, which
/// Elasticsearch writes as that.
#[verus_spec(r =>
    ensures
        asks_prefix(of.term, r),
)]
fn written_as_ipv6(of: &Val) -> Predicate {
    let value = cast_to_text(of);
    proof_decl! { let ghost said = value; }
    let prefix = Term::text("::ffff:");
    proof_decl! { let ghost words = seq![prefix]; }
    let given = vec![prefix];
    proof! { assert(given@ =~= words); }
    let case = Choice::of(Case::Exact);
    proof! { Case::Exact.lemma_reads(); }
    let op = Op::Prefix(case);
    proof_decl! { let ghost asked = op; }
    let r = test(value, op, given);
    proof! {
        assert forall|w: World, at: Scope, v: Value|
            #![trigger worth(w, of.term, at, v)]
            worth(w, of.term, at, v) implies true_when(w, r, at, ipv6_written(v)) by {
            let c = match as_text(v) {
                Some(s) => Value::Str(s),
                None => Value::Missing,
            };
            assert(worth(w, said, at, c));
            lemma_text_worth(w, words[0], at, "::ffff:"@);
            let values = seq![Value::Str("::ffff:"@)];
            assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(
                w,
                p,
                at,
                ipv6_written(v),
            ) by {
                lemma_tests_tell(w, p, said, asked, words, at, c, values);
                lemma_ipv6_prefix(w.env, w.module.tokenizers, p->Test_0.op, c);
            }
        }
    }
    r
}

/// A value, and the sign of the zero it may be.
#[verus_verify]
pub(super) struct Number {
    pub(super) val: Val,
    /// 1 or -1, also for a zero, which has no sign in a module. `None` where it is
    /// never minus zero, and where nobody asks. A field is taken to hold none.
    pub(super) sign: Option<Term>,
}

verus! {

/// How a sign is carried: -1 or 1.
pub(super) open spec fn sign_value(below: bool) -> Value {
    Value::Int(
        if below {
            -1int
        } else {
            1int
        },
    )
}

/// Whether a value is below 0, as a test finds it.
pub(super) open spec fn under(w: World, v: Value) -> bool {
    one_meets(w.env, w.module.tokenizers, means::Op::Lt, LetterCase::Exact, v, seq![Value::Int(0)])
}

pub(super) proof fn lemma_two_to_positive(n: nat)
    ensures
        two_to(n) > 0,
    decreases n,
{
    reveal_with_fuel(two_to, 2);
    if n > 0 {
        lemma_two_to_positive((n - 1) as nat);
    }
}

/// A test of a whole number beside a whole number.
pub(super) proof fn lemma_int_meets(w: World, a: int, b: int)
    ensures
        one_meets(
            w.env,
            w.module.tokenizers,
            means::Op::Eq,
            LetterCase::Exact,
            Value::Int(a),
            seq![Value::Int(b)],
        ) <==> a == b,
        under(w, Value::Int(a)) <==> a < 0,
{
    let one_k = two_to(1074) as int;
    lemma_two_to_positive(1074);
    assert(a * one_k == b * one_k <==> a == b) by (nonlinear_arith)
        requires
            one_k > 0,
    ;
    assert(a * one_k < 0 <==> a < 0) by (nonlinear_arith)
        requires
            one_k > 0,
    ;
    reveal_with_fuel(key, 2);
    reveal_with_fuel(keys, 2);
    let values = seq![Value::Int(b)];
    let eq = plain(means::Op::Eq, LetterCase::Exact);
    let lt = plain(means::Op::Lt, LetterCase::Exact);
    let all = listed(one(Value::Int(a)));
    assert(all =~= seq![Value::Int(a)]);
    assert(key(Value::Int(a)) == Key::Number(a * one_k));
    assert(key(Value::Int(b)) == Key::Number(b * one_k));
    assert(key(Value::Int(0)) == Key::Number(0));
    assert(compare(w.env, w.module.tokenizers, eq, all[0], values[0]) == said(a == b));
    let zero = seq![Value::Int(0)];
    assert(compare(w.env, w.module.tokenizers, lt, all[0], zero[0]) == said(a < 0));
}

/// -1 where a predicate holds, and else 1.
proof fn lemma_minus_where(w: World, x: means::Term, at: Scope, below: bool)
    requires
        x matches means::Term::Choose(cases, other) && cases.len() == 1 && tells(
            w,
            cases[0].0,
            at.part(0),
            below,
        ) && cases[0].1 == means::Term::Const(sign_value(true)) && (other matches Some(o) && *o
            == means::Term::Const(sign_value(false))),
    ensures
        gives(w, x, at, sign_value(below)),
{
    let cases = x->Choose_0;
    let other = x->Choose_1;
    assert forall|here: Scope| #[trigger] alike(here, at) implies (
    opentide_semantics::meaning::term(w, x, here) matches Ok(u) && u == sign_value(below)) by {
        opentide_semantics::spelled::lemma_choose(w, cases, other, here);
        opentide_semantics::spelled::lemma_const(w, sign_value(true), here.part(0));
        opentide_semantics::spelled::lemma_const(w, sign_value(false), here.part(1));
        assert(alike(here.part(0), at.part(0)));
        reveal(tells);
        reveal_with_fuel(opentide_semantics::meaning::first_case, 3);
    }
    reveal(gives);
}

/// The function of one of the calls of arithmetic.
pub(super) open(super) spec fn operator(name: Seq<char>) -> means::Function {
    if name == "add"@ {
        means::Function::Add
    } else if name == "subtract"@ {
        means::Function::Subtract
    } else {
        means::Function::Multiply
    }
}

/// A call of one of them without options is that function.
pub(super) proof fn lemma_operator_made(name: Seq<char>, args: Seq<Term>, r: Term)
    requires
        name == "add"@ || name == "subtract"@ || name == "multiply"@,
        forall|x: means::Term| #[trigger]
            says_term(r.formal(), x) ==> (x matches means::Term::Call(f, xs, false) && terms_say(
                each(args),
                xs,
            ) && says_function(call_json(name, each(args)), f)),
    ensures
        made_call(r, operator(name), args),
{
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (
    x matches means::Term::Call(g, xs, false) && g == operator(name) && terms_say(
        each(args),
        xs,
    )) by {
        let f = x->Call_0;
        lemma_operator_read(name, each(args), f);
    }
}

proof fn lemma_operator_read(name: Seq<char>, args: formal::Json, f: means::Function)
    requires
        name == "add"@ || name == "subtract"@ || name == "multiply"@,
        says_function(call_json(name, args), f),
    ensures
        f == operator(name),
{
    letters!["lower" "upper" "length" "substring" "concat" "trim" "replace" "capture" "split" "join" "truncate" "cast" "add" "subtract" "multiply" "divide" "modulo" "abs" "floor" "ceil" "sqrt" "log" "pow" "round" "least" "greatest" "coalesce" "bin" "date_diff" "date_part" "format_time" "parse_time" "format_number" "parse_json" "to_json" "get" "list" "size" "list_distinct" "list_sort" "list_sum" "list_concat" "list_zip" "reverse" "bit_and" "bit_or" "bit_xor" "sin" "cos" "tan" "asin" "acos" "atan" "exp" "atan2" "type_of" "index_of" "slice" "entries" "list_map" "list_filter" "url_decode" "base64_decode" "hex_decode" "hash" "args"];
    lemma_calls(name, args);
    reveal(says_function);
    reveal(function_form);
}

/// What an operator of arithmetic gives.
pub(super) open(super) spec fn operated(e: Env, f: means::Function, a: Value, b: Value) -> Value {
    match f {
        means::Function::Add => arithmetic(Operation::Add, a, b),
        means::Function::Subtract => arithmetic(Operation::Subtract, a, b),
        means::Function::Multiply => arithmetic(Operation::Multiply, a, b),
        means::Function::Divide { result } => divide(a, b, taken(e, result)),
        means::Function::Modulo { result } => modulo(a, b, taken(e, result)),
        _ => Value::Missing,
    }
}

/// Such a call passes its two arguments on, each as the one value it is, and
/// gives `missing` where one is `missing` or a list.
proof fn lemma_operator_passed(
    e: Env,
    f: means::Function,
    a: Value,
    b: Value,
    inner: spec_fn(int, Value) -> Fate<Value>,
)
    requires
        f is Add || f is Subtract || f is Multiply || f is Divide || f is Modulo,
    ensures
        opentide_semantics::function::call(e, f, seq![a, b], false, inner) == if one(a) is Missing
            || one(b) is Missing || one(a) is List || one(b) is List {
            Ok::<Value, Stop>(Value::Missing)
        } else {
            opentide_semantics::function::function(e, f, seq![one(a), one(b)], inner)
        },
{
    hide(opentide_semantics::function::function);
    hide(one);
    reveal(opentide_semantics::function::call);
    let args = seq![a, b].map_values(|v: Value| one(v));
    assert(args =~= seq![one(a), one(b)]);
    assert(args[0] == one(a) && args[1] == one(b));
    if some_missing(args) {
        let i = choose|i: int| 0 <= i < args.len() && (#[trigger] args[i]) is Missing;
        assert(i == 0 || i == 1);
    } else if some_list(args, 0) {
        let i = choose|i: int| 0 <= i < args.len() && (#[trigger] args[i]) is List;
        assert(i == 0 || i == 1);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_add_function(
    e: Env,
    f: means::Function,
    a: Value,
    b: Value,
    inner: spec_fn(int, Value) -> Fate<Value>,
)
    requires
        f is Add,
    ensures
        opentide_semantics::function::function(e, f, seq![a, b], inner) == Ok::<Value, Stop>(
            operated(e, f, a, b),
        ),
{
    hide(arithmetic);
    reveal(opentide_semantics::function::function);
}

#[verifier::spinoff_prover]
proof fn lemma_subtract_function(
    e: Env,
    f: means::Function,
    a: Value,
    b: Value,
    inner: spec_fn(int, Value) -> Fate<Value>,
)
    requires
        f is Subtract,
    ensures
        opentide_semantics::function::function(e, f, seq![a, b], inner) == Ok::<Value, Stop>(
            operated(e, f, a, b),
        ),
{
    hide(arithmetic);
    reveal(opentide_semantics::function::function);
}

#[verifier::spinoff_prover]
proof fn lemma_multiply_function(
    e: Env,
    f: means::Function,
    a: Value,
    b: Value,
    inner: spec_fn(int, Value) -> Fate<Value>,
)
    requires
        f is Multiply,
    ensures
        opentide_semantics::function::function(e, f, seq![a, b], inner) == Ok::<Value, Stop>(
            operated(e, f, a, b),
        ),
{
    hide(arithmetic);
    reveal(opentide_semantics::function::function);
}

#[verifier::spinoff_prover]
proof fn lemma_divide_function(
    e: Env,
    f: means::Function,
    a: Value,
    b: Value,
    inner: spec_fn(int, Value) -> Fate<Value>,
)
    requires
        f is Divide,
    ensures
        opentide_semantics::function::function(e, f, seq![a, b], inner) == Ok::<Value, Stop>(
            operated(e, f, a, b),
        ),
{
    reveal(opentide_semantics::function::function);
}

#[verifier::spinoff_prover]
proof fn lemma_modulo_function(
    e: Env,
    f: means::Function,
    a: Value,
    b: Value,
    inner: spec_fn(int, Value) -> Fate<Value>,
)
    requires
        f is Modulo,
    ensures
        opentide_semantics::function::function(e, f, seq![a, b], inner) == Ok::<Value, Stop>(
            operated(e, f, a, b),
        ),
{
    reveal(opentide_semantics::function::function);
}

/// An operator's own value is what it gives.
proof fn lemma_operator_function(
    e: Env,
    f: means::Function,
    a: Value,
    b: Value,
    inner: spec_fn(int, Value) -> Fate<Value>,
)
    requires
        f is Add || f is Subtract || f is Multiply || f is Divide || f is Modulo,
    ensures
        opentide_semantics::function::function(e, f, seq![a, b], inner) == Ok::<Value, Stop>(
            operated(e, f, a, b),
        ),
{
    hide(operated);
    match f {
        means::Function::Add => lemma_add_function(e, f, a, b, inner),
        means::Function::Subtract => lemma_subtract_function(e, f, a, b, inner),
        means::Function::Multiply => lemma_multiply_function(e, f, a, b, inner),
        means::Function::Divide { .. } => lemma_divide_function(e, f, a, b, inner),
        _ => lemma_modulo_function(e, f, a, b, inner),
    }
}

/// An operator takes each side as the one value it is, and gives `missing`
/// where one is `missing` or a list.
proof fn lemma_operator_sides(e: Env, f: means::Function, a: Value, b: Value)
    requires
        f is Add || f is Subtract || f is Multiply || f is Divide || f is Modulo,
    ensures
        operated(e, f, a, b) == if one(a) is Missing || one(b) is Missing || one(a) is List || one(
            b,
        ) is List {
            Value::Missing
        } else {
            operated(e, f, one(a), one(b))
        },
{
    lemma_one_is_settled(a);
    lemma_one_is_settled(b);
}

pub(super) proof fn lemma_operator_out(e: Env, f: means::Function, a: Value, b: Value)
    requires
        f is Add || f is Subtract || f is Multiply || f is Divide || f is Modulo,
    ensures
        comes_out(e, f, seq![a, b], operated(e, f, a, b)),
{
    hide(operated);
    hide(one);
    lemma_operator_sides(e, f, a, b);
    let given = seq![a, b];
    assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
        opentide_semantics::function::call(e, f, given, false, inner) == Ok::<Value, Stop>(
            operated(e, f, a, b),
        ) by {
        lemma_operator_passed(e, f, a, b, inner);
        lemma_operator_function(e, f, one(a), one(b), inner);
    }
}

/// Such a call is worth what its function gives.
pub(super) proof fn lemma_operator_worth(
    w: World,
    r: Term,
    f: means::Function,
    left: Term,
    right: Term,
    at: Scope,
    a: Value,
    b: Value,
)
    requires
        f is Add || f is Subtract || f is Multiply || f is Divide || f is Modulo,
        made_call(r, f, seq![left, right]),
        worth(w, left, at, a),
        worth(w, right, at, b),
    ensures
        worth(w, r, at, operated(w.env, f, a, b)),
{
    lemma_operator_out(w.env, f, a, b);
    let args = seq![left, right];
    let values = seq![a, b];
    assert forall|i: int| 0 <= i < args.len() implies worth(
        w,
        #[trigger] args[i],
        at,
        values[i],
    ) by {
        assert(i == 0 || i == 1);
    }
    lemma_call_worth(w, r, f, args, at, values, operated(w.env, f, a, b));
}

/// `divide` or `modulo` with the way it cuts.
proof fn lemma_quotient_made(first: Term, r: Term, over: bool, args: Seq<Term>, to_real: bool)
    requires
        first.formal() == call_json(
            if over {
                "divide"@
            } else {
                "modulo"@
            },
            each(args),
        ),
        put_in(
            first.formal(),
            "result"@,
            formal::Json::Str(
                if to_real {
                    "real"@
                } else {
                    "truncate"@
                },
            ),
            r.formal(),
        ),
        to_real ==> over,
    ensures
        made_call(
            r,
            if over {
                means::Function::Divide {
                    result: means::Choice::Set(
                        if to_real {
                            Quotient::Real
                        } else {
                            Quotient::Truncate
                        },
                    ),
                }
            } else {
                means::Function::Modulo { result: means::Choice::Set(Whole::Truncate) }
            },
            args,
        ),
        plainly(r.formal()),
{
    letters!["result" "real" "truncate" "floor" "call" "args" "lists" "field" "const" "row" "divide" "modulo"];
    let name = if over {
        "divide"@
    } else {
        "modulo"@
    };
    let word = if to_real {
        "real"@
    } else {
        "truncate"@
    };
    let v = formal::Json::Str(word);
    lemma_calls(name, each(args));
    lemma_option(first.formal(), name, each(args), "result"@, v, r.formal());
    lemma_plain_with(first.formal(), name, each(args), "result"@, v, r.formal());
    assert("real"@.len() != "truncate"@.len() && "real"@.len() != "floor"@.len());
    assert("truncate"@ != "floor"@) by {
        assert("truncate"@.len() != "floor"@.len());
    }
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (
    x matches means::Term::Call(g, xs, false) && g == (if over {
        means::Function::Divide {
            result: means::Choice::Set(
                if to_real {
                    Quotient::Real
                } else {
                    Quotient::Truncate
                },
            ),
        }
    } else {
        means::Function::Modulo { result: means::Choice::Set(Whole::Truncate) }
    }) && terms_say(each(args), xs)) by {
        let deep = lemma_called(r.formal(), name, each(args), x);
        reveal(function_form);
        reveal(divide_form);
        reveal(modulo_form);
        if over {
            if to_real {
                lemma_word(Quotient::Real, v);
            } else {
                lemma_word(Quotient::Truncate, v);
            }
        } else {
            lemma_word(Whole::Truncate, v);
        }
    }
}

impl Number {
    /// Whether this is the sign of a value: the one it carries, and where it
    /// carries none that of the literal it is, or whether it is below 0.
    pub(super) open spec fn signed_by(
        self,
        w: World,
        at: Scope,
        literal: Option<Literal>,
        v: Value,
        below: bool,
    ) -> bool {
        match self.sign {
            Some(sign) => worth(w, sign, at, sign_value(below)),
            None => match literal {
                Some(Literal::Int(n)) => below == (n < 0),
                Some(Literal::Real(x, _)) => below == (x.to_bits_spec() > 0x8000_0000_0000_0000u64),
                _ => below == under(w, v),
            },
        }
    }

    /// Whether it is one side of an operator, with this value and sign.
    pub(super) open spec fn side(
        self,
        w: World,
        at: Scope,
        literal: Option<Literal>,
        v: Value,
        below: bool,
    ) -> bool {
        &&& plainly(self.val.term.formal())
        &&& worth(w, self.val.term, at, v)
        &&& self.signed_by(w, at, literal, v, below)
        &&& literal matches Some(of) ==> is_above_nought(of.means()) ==> !below
    }
}

/// The same of the two.
pub(super) open spec fn sides(
    w: World,
    at: Scope,
    left: Number,
    right: Number,
    literals: Seq<Option<Literal>>,
    a: Value,
    b: Value,
    under_a: bool,
    under_b: bool,
) -> bool {
    left.side(w, at, literals[0], a, under_a) && right.side(w, at, literals[1], b, under_b)
}

/// A term keeps its worth in a part of a scope.
proof fn lemma_worth_part(w: World, of: Term, at: Scope, i: nat, v: Value)
    requires
        worth(w, of, at, v),
    ensures
        worth(w, of, at.part(i), v),
{
    chain::lemma_worth_alike(w, of, at, at.part(i), v);
}

/// The product of two signs.
proof fn lemma_sign_product(a: bool, b: bool)
    ensures
        arithmetic(Operation::Multiply, sign_value(a), sign_value(b)) == sign_value(a != b),
{
    reveal_with_fuel(opentide_semantics::value::one, 2);
}

/// How many UTF-16 units a value has as a text; nothing of a list of several.
pub(super) open(super) spec fn length_value(v: Value) -> Value {
    match as_text(v) {
        Some(s) => int_value(length(s, TextUnit::Utf16) as int),
        None => Value::Missing,
    }
}

/// `length` in UTF-16 units.
proof fn lemma_utf16_made(first: Term, r: Term, args: Seq<Term>)
    requires
        first.formal() == call_json("length"@, each(args)),
        put_in(first.formal(), "unit"@, formal::Json::Str("utf16"@), r.formal()),
    ensures
        made_call(r, utf16_length(), args),
        plainly(r.formal()),
{
    letters!["unit" "utf16" "field" "const" "call" "args" "lists" "row" "length"];
    let v = formal::Json::Str("utf16"@);
    lemma_calls("length"@, each(args));
    lemma_option(first.formal(), "length"@, each(args), "unit"@, v, r.formal());
    lemma_plain_with(first.formal(), "length"@, each(args), "unit"@, v, r.formal());
    lemma_word(TextUnit::Utf16, v);
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (
    x matches means::Term::Call(g, xs, false) && g == utf16_length() && terms_say(
        each(args),
        xs,
    )) by {
        let deep = lemma_called(r.formal(), "length"@, each(args), x);
        reveal(function_form);
        reveal(length_form);
    }
}

pub(super) open(super) spec fn utf16_length() -> means::Function {
    means::Function::Length { unit: means::Choice::Set(TextUnit::Utf16) }
}

pub(super) proof fn lemma_length_out(e: Env, v: Value)
    ensures
        comes_out(e, utf16_length(), seq![v], length_value(v)),
{
    lemma_one_is_settled(v);
    let given = seq![v];
    let args = given.map_values(|v: Value| one(v));
    assert(args =~= seq![one(v)]);
    assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
        opentide_semantics::function::call(e, utf16_length(), given, false, inner) == Ok::<
            Value,
            Stop,
        >(length_value(v)) by {
        reveal(opentide_semantics::function::call);
        reveal(opentide_semantics::function::function);
        if some_missing(args) {
            let i = choose|i: int| 0 <= i < args.len() && (#[trigger] args[i]) is Missing;
            assert(i == 0);
        } else if some_list(args, 0) {
            let i = choose|i: int| 0 <= i < args.len() && (#[trigger] args[i]) is List;
            assert(i == 0);
        } else {
            assert(args[0] == one(v));
            assert(!(one(v) is Missing) && !(one(v) is List));
        }
    }
}

/// `length` in characters.
proof fn lemma_char_made(first: Term, r: Term, args: Seq<Term>)
    requires
        first.formal() == call_json("length"@, each(args)),
        put_in(first.formal(), "unit"@, formal::Json::Str("char"@), r.formal()),
    ensures
        made_call(r, char_length(), args),
        plainly(r.formal()),
{
    letters!["unit" "char" "field" "const" "call" "args" "lists" "row" "length"];
    let v = formal::Json::Str("char"@);
    lemma_calls("length"@, each(args));
    lemma_option(first.formal(), "length"@, each(args), "unit"@, v, r.formal());
    lemma_plain_with(first.formal(), "length"@, each(args), "unit"@, v, r.formal());
    lemma_word(TextUnit::Char, v);
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies (
    x matches means::Term::Call(g, xs, false) && g == char_length() && terms_say(
        each(args),
        xs,
    )) by {
        let deep = lemma_called(r.formal(), "length"@, each(args), x);
        reveal(function_form);
        reveal(length_form);
    }
}

pub(super) open(super) spec fn char_length() -> means::Function {
    means::Function::Length { unit: means::Choice::Set(TextUnit::Char) }
}

proof fn lemma_char_length_out(e: Env, v: Value)
    ensures
        comes_out(e, char_length(), seq![v], text_units(v, TextUnit::Char)),
{
    lemma_one_is_settled(v);
    let given = seq![v];
    let args = given.map_values(|v: Value| one(v));
    assert(args =~= seq![one(v)]);
    assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
        opentide_semantics::function::call(e, char_length(), given, false, inner) == Ok::<
            Value,
            Stop,
        >(text_units(v, TextUnit::Char)) by {
        reveal(opentide_semantics::function::call);
        reveal(opentide_semantics::function::function);
        if some_missing(args) {
            let i = choose|i: int| 0 <= i < args.len() && (#[trigger] args[i]) is Missing;
            assert(i == 0);
        } else if some_list(args, 0) {
            let i = choose|i: int| 0 <= i < args.len() && (#[trigger] args[i]) is List;
            assert(i == 0);
        } else {
            assert(args[0] == one(v));
            assert(!(one(v) is Missing) && !(one(v) is List));
        }
    }
}

/// Whether a text has a character of two UTF-16 units, as a test of its two lengths
/// finds it.
pub(super) open spec fn astral_in(w: World, v: Value) -> bool {
    one_meets(
        w.env,
        w.module.tokenizers,
        means::Op::Gt,
        LetterCase::Exact,
        length_value(v),
        seq![text_units(v, TextUnit::Char)],
    )
}

/// The type a function gives, as its row says.
pub(super) open spec fn gives_of(name: Seq<char>) -> Ty {
    if name == "length"@ || name == "indexOf"@ || name == "add"@ || name == "subtract"@ || name
        == "multiply"@ {
        Ty::Long
    } else if name == "concat"@ || name == "string"@ || name == "substring"@ || name == "between"@ {
        Ty::Text
    } else if name == "number"@ {
        Ty::Double
    } else {
        Ty::Unknown
    }
}

/// The terms of some values.
pub(super) open spec fn terms_of(of: Seq<Val>) -> Seq<Term> {
    of.map_values(|one: Val| one.term)
}

/// Whether each term has its value.
pub(super) open spec fn each_worth(w: World, of: Seq<Term>, at: Scope, values: Seq<Value>) -> bool {
    &&& values.len() == of.len()
    &&& forall|i: int|
        0 <= i < of.len() ==> plainly((#[trigger] of[i]).formal()) && worth(w, of[i], at, values[i])
}

/// What a function that its row says, or a box, gives for these values.
spec fn row_value(e: Env, name: Seq<char>, values: Seq<Value>) -> Value {
    if values.len() == 2 && (name == "add"@ || name == "subtract"@ || name == "multiply"@) {
        operated(e, operator(name), values[0], values[1])
    } else if values.len() == 1 && name == "length"@ {
        length_value(values[0])
    } else {
        answer(e, name, values)
    }
}

/// A call with an option has only the keys of terms.
pub(super) proof fn lemma_plain_with(
    j: formal::Json,
    name: Seq<char>,
    args: formal::Json,
    key: Seq<char>,
    v: formal::Json,
    r: formal::Json,
)
    requires
        put_in(j, key, v, r),
        j is Object,
        get(j, "row"@) is None,
        key != "row"@,
    ensures
        plainly(r),
{
}

/// One of two terms is worth what the one that is taken is.
proof fn lemma_open_worth(w: World, x: means::Term, at: Scope, one: Value, other: Value)
    requires
        x matches means::Term::Open(of) && of.candidates matches Some(xs) && xs.len() == 2 && gives(
            w,
            xs[0],
            at,
            one,
        ) && gives(w, xs[1], at, other),
    ensures
        gives(
            w,
            x,
            at,
            if second(w.env, x->Open_0.id) {
                other
            } else {
                one
            },
        ),
{
    let of = x->Open_0;
    reveal(gives);
    assert forall|here: Scope| #[trigger] alike(here, at) implies (
    opentide_semantics::meaning::term(w, x, here) matches Ok(u) && u == (if second(w.env, of.id) {
        other
    } else {
        one
    })) by {
        opentide_semantics::spelled::lemma_open_term(w, of, here);
    }
}

} // verus!

verus! {

/// What a literal stands for.
pub(super) open spec fn written(literal: Option<Literal>) -> Option<Written> {
    match literal {
        Some(of) => Some(of.means()),
        None => None,
    }
}

/// The sign it writes, `zero` being whether what it comes to is below 0.
pub(super) open spec fn written_sign(calc: Calc, zero: bool, a: bool, b: bool) -> bool {
    match calc {
        Calc::Multiply | Calc::Divide => a != b,
        Calc::Modulo => a,
        Calc::Add => zero || a && b,
        Calc::Subtract => zero || a && !b,
    }
}

} // verus!

verus! {

/// Where the other side is a number above 0, the sign of a side is that of the
/// product and of the quotient.
proof fn lemma_kept_sign(
    left: Number,
    right: Number,
    literals: Seq<Option<Literal>>,
    of: Option<Term>,
    keeps_left: bool,
)
    requires
        ({
            let (kept, other) = if keeps_left {
                (left, 1int)
            } else {
                (right, 0int)
            };
            &&& literals[other] matches Some(l) && is_above_nought(l.means())
            &&& of is Some <==> kept.sign is Some
            &&& of matches Some(s) ==> s.formal() == kept.sign->0.formal()
        }),
    ensures
        forall|w: World, at: Scope, a: Value, b: Value, under_a: bool, under_b: bool|
            #![trigger sides(w, at, left, right, literals, a, b, under_a, under_b)]
            sides(w, at, left, right, literals, a, b, under_a, under_b) ==> (of matches Some(s)
                ==> worth(w, s, at, sign_value(under_a != under_b))),
{
    assert forall|w: World, at: Scope, a: Value, b: Value, under_a: bool, under_b: bool|
        #![trigger sides(w, at, left, right, literals, a, b, under_a, under_b)]
        sides(w, at, left, right, literals, a, b, under_a, under_b) implies (of matches Some(s)
        ==> worth(w, s, at, sign_value(under_a != under_b))) by {
        if of matches Some(s) {
            if keeps_left {
                assert(left.signed_by(w, at, literals[0], a, under_a));
                assert(!under_b);
                assert(worth(w, left.sign->0, at, sign_value(under_a)));
            } else {
                assert(right.signed_by(w, at, literals[1], b, under_b));
                assert(!under_a);
                assert(worth(w, right.sign->0, at, sign_value(under_b)));
            }
        }
    }
}

} // verus!

/// The sign of a product or quotient: the product of the signs.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, a: Value, b: Value, under_a: bool, under_b: bool|
            #![trigger sides(w, at, *left, *right, literals@, a, b, under_a, under_b)]
            sides(w, at, *left, *right, literals@, a, b, under_a, under_b) ==> worth(
                w,
                r,
                at,
                sign_value(under_a != under_b),
            ),
)]
fn product_sign(left: &Number, right: &Number, literals: &[Option<Literal>; 2]) -> Term {
    let one = left.signs(&literals[0]);
    let two = right.signs(&literals[1]);
    proof_decl! { let ghost (first, second) = (one, two); }
    let args = vec![one, two];
    proof_decl! { let ghost given = args@; }
    let term = Term::call("multiply", args);
    proof! {
        reveal_strlit("add");
        reveal_strlit("subtract");
        reveal_strlit("multiply");
        assert("multiply"@ != "add"@) by { assert("multiply"@[0] != "add"@[0]); }
        assert("multiply"@ != "subtract"@) by { assert("multiply"@[0] != "subtract"@[0]); }
        lemma_operator_made("multiply"@, given, term);
        assert forall|w: World, at: Scope, a: Value, b: Value, under_a: bool, under_b: bool|
            #![trigger sides(w, at, *left, *right, literals@, a, b, under_a, under_b)]
            sides(w, at, *left, *right, literals@, a, b, under_a, under_b) implies worth(
            w,
            term,
            at,
            sign_value(under_a != under_b),
        ) by {
            assert(worth(w, first, at, sign_value(under_a)));
            assert(worth(w, second, at, sign_value(under_b)));
            lemma_sign_product(under_a, under_b);
            assert(given[0] == first && given[1] == second);
            lemma_operator_worth(
                w,
                term,
                means::Function::Multiply,
                given[0],
                given[1],
                at,
                sign_value(under_a),
                sign_value(under_b),
            );
        }
    }
    term
}

/// The sign an operator writes, of the values it has and of what it comes to.
#[verus_spec(r =>
    ensures
        r is Some <==> may_write(
            calc,
            left.sign is Some,
            right.sign is Some,
            written(literals@[0]),
            written(literals@[1]),
        ),
        forall|w: World, at: Scope, a: Value, b: Value, v: Value, under_a: bool, under_b: bool|
            #![trigger sides(w, at, *left, *right, literals@, a, b, under_a, under_b), under(w, v)]
            sides(w, at, *left, *right, literals@, a, b, under_a, under_b) && worth(w, val.term, at, v)
                ==> (r matches Some(s) ==> worth(
                w,
                s,
                at,
                sign_value(written_sign(calc, under(w, v), under_a, under_b)),
            )),
)]
fn operator_sign(
    calc: Calc,
    val: &Val,
    left: &Number,
    right: &Number,
    literals: &[Option<Literal>; 2],
) -> Option<Term> {
    // A number above 0 leaves the sign of the other side as it is.
    let by_above = match literals[1].as_ref() {
        Some(of) => of.is_above_zero(),
        None => false,
    };
    let above_by = match literals[0].as_ref() {
        Some(of) => of.is_above_zero(),
        None => false,
    };
    // One below 0 may come to minus zero, so its sign is written.
    let left_not_below = match literals[0].as_ref() {
        Some(of) => of.is_above_zero() || of.is_zero(),
        None => false,
    };
    let right_not_below = match literals[1].as_ref() {
        Some(of) => of.is_above_zero() || of.is_zero(),
        None => false,
    };
    match calc {
        Calc::Multiply | Calc::Divide => {
            if by_above && (left.sign.is_some() || left_not_below) {
                let of = left.sign.as_ref().map(Term::again);
                proof! { lemma_kept_sign(*left, *right, literals@, of, true); }
                return of;
            }
            if matches!(calc, Calc::Multiply)
                && above_by
                && (right.sign.is_some() || right_not_below)
            {
                let of = right.sign.as_ref().map(Term::again);
                proof! { lemma_kept_sign(*left, *right, literals@, of, false); }
                return of;
            }
            Some(product_sign(left, right, literals))
        }
        Calc::Modulo => {
            let of = left.signs(&literals[0]);
            proof! {
                assert forall|w: World, at: Scope, a: Value, b: Value, under_a: bool, under_b: bool|
                    #![trigger sides(w, at, *left, *right, literals@, a, b, under_a, under_b)]
                    sides(w, at, *left, *right, literals@, a, b, under_a, under_b) implies worth(w, of, at, sign_value(under_a)) by {
                        }
            }
            Some(of)
        }
        // Two minus zeros make one, and so does one without a zero.
        Calc::Add | Calc::Subtract => {
            let adds = matches!(calc, Calc::Add);
            if left.sign.is_some() && (!adds || right.sign.is_some()) {
                Some(sum_sign(val, left, right, literals, adds))
            } else {
                None
            }
        }
    }
}

/// The sign after `+`, or `-` where `adds` is not: -1 where what it comes to is
/// below 0, and where the sides are such that their zeros make a minus zero.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, a: Value, b: Value, v: Value, under_a: bool, under_b: bool|
            #![trigger sides(w, at, *left, *right, literals@, a, b, under_a, under_b), under(w, v)]
            sides(w, at, *left, *right, literals@, a, b, under_a, under_b) && worth(w, val.term, at, v)
                ==> worth(
                w,
                r,
                at,
                sign_value(under(w, v) || under_a && under_b == adds),
            ),
)]
fn sum_sign(
    val: &Val,
    left: &Number,
    right: &Number,
    literals: &[Option<Literal>; 2],
    adds: bool,
) -> Term {
    let one = left.signs(&literals[0]);
    let two = right.signs(&literals[1]);
    proof_decl! { let ghost (first, second) = (one, two); }
    let first_is = signed(one, true);
    let second_is = signed(two, adds);
    let parts = vec![first_is, second_is];
    proof_decl! { let ghost given = parts@; }
    let both = Predicate::all(parts);
    let zero = below_zero(val);
    let either = vec![zero, both];
    proof_decl! { let ghost cases = either@; }
    let holds = Predicate::some_of(either);
    proof_decl! { let ghost when = holds; }
    let r = minus_where(holds);
    proof! {
        assert forall|w: World, at: Scope, a: Value, b: Value, v: Value, under_a: bool, under_b: bool|
            #![trigger sides(w, at, *left, *right, literals@, a, b, under_a, under_b), under(w, v)]
            sides(w, at, *left, *right, literals@, a, b, under_a, under_b) && worth(w, val.term, at, v)
                implies worth(
            w,
            r,
            at,
            sign_value(under(w, v) || under_a && under_b == adds),
        ) by {
            let holds_so = under(w, v) || under_a && under_b == adds;
            assert(worth(w, first, at, sign_value(under_a)));
            assert(worth(w, second, at, sign_value(under_b)));
            assert forall|i: nat| #[trigger] true_when(w, when, at.part(i), holds_so) by {
                let here = at.part(i);
                lemma_worth_part(w, first, at, i, sign_value(under_a));
                lemma_worth_part(w, second, at, i, sign_value(under_b));
                lemma_worth_part(w, val.term, at, i, v);
                assert(true_when(w, given[0], here, under_a));
                assert(true_when(w, given[1], here, under_b == adds));
                assert(true_when(w, cases[0], here, under(w, v)));
                lemma_any_of_all(w, when, cases, given, here, under(w, v), under_a, under_b == adds);
            }
        }
    }
    r
}

verus! {

/// Any of one predicate and all of two.
proof fn lemma_any_of_all(
    w: World,
    r: Predicate,
    cases: Seq<Predicate>,
    given: Seq<Predicate>,
    at: Scope,
    zero: bool,
    a: bool,
    b: bool,
)
    requires
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> (p matches means::Predicate::Any(ps) && each_says(cases, ps)),
        cases.len() == 2,
        forall|p: means::Predicate| #[trigger]
            says(cases[1].formal(), p) ==> (p matches means::Predicate::All(ps) && each_says(
                given,
                ps,
            )),
        given.len() == 2,
        true_when(w, cases[0], at, zero),
        true_when(w, given[0], at, a),
        true_when(w, given[1], at, b),
    ensures
        true_when(w, r, at, zero || a && b),
{
    assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(
        w,
        p,
        at,
        zero || a && b,
    ) by {
        let ps = p->Any_0;
        assert(says(cases[0].formal(), ps[0]));
        assert(says(cases[1].formal(), ps[1]));
        let inner = ps[1]->All_0;
        assert(says(given[0].formal(), inner[0]));
        assert(says(given[1].formal(), inner[1]));
        let parts = seq![a, b];
        assert forall|k: int| 0 <= k < inner.len() implies tells(
            w,
            #[trigger] inner[k],
            at,
            parts[k],
        ) by {}
        lemma_all_tells(w, inner, at, parts);
        assert((forall|k: int| 0 <= k < parts.len() ==> parts[k]) == (a && b)) by {
            assert(parts[0] == a && parts[1] == b);
        }
        let either = seq![zero, a && b];
        assert forall|k: int| 0 <= k < ps.len() implies tells(
            w,
            #[trigger] ps[k],
            at,
            either[k],
        ) by {}
        lemma_any_tells(w, ps, at, either);
        assert((exists|k: int| 0 <= k < either.len() && either[k]) == (zero || a && b)) by {
            assert(either[0] == zero);
            assert(either[1] == (a && b));
        }
    }
}

} // verus!

/// `add`, `subtract` and `multiply` of two, as their rows write them.
#[verus_spec(r =>
    requires
        terms@.len() == 2,
        name@ == "add"@ || name@ == "subtract"@ || name@ == "multiply"@,
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, values: Seq<Value>|
            #![trigger worth(w, r, at, row_value(w.env, name@, values))]
            admits(w.module, w.env) && each_worth(w, terms@, at, values) ==> worth(
                w,
                r,
                at,
                row_value(w.env, name@, values),
            ),
)]
fn operator_row(name: &str, terms: Vec<Term>) -> Term {
    proof_decl! { let ghost said = terms@; }
    let r = Term::call(name, terms);
    proof! {
        lemma_operator_made(name@, said, r);
        assert forall|w: World, at: Scope, values: Seq<Value>|
            #![trigger worth(w, r, at, row_value(w.env, name@, values))]
            admits(w.module, w.env) && each_worth(w, said, at, values) implies worth(
            w,
            r,
            at,
            row_value(w.env, name@, values),
        ) by {
            assert(said =~= seq![said[0], said[1]]);
            assert(worth(w, said[0], at, values[0]));
            assert(worth(w, said[1], at, values[1]));
            lemma_operator_worth(w, r, operator(name@), said[0], said[1], at, values[0], values[1]);
        }
    }
    r
}

/// `length` of one, as its row writes it.
#[verus_spec(r =>
    requires
        terms@.len() == 1,
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, values: Seq<Value>|
            #![trigger worth(w, r, at, row_value(w.env, "length"@, values))]
            admits(w.module, w.env) && each_worth(w, terms@, at, values) ==> worth(
                w,
                r,
                at,
                row_value(w.env, "length"@, values),
            ),
)]
fn length_row(terms: Vec<Term>) -> Term {
    proof_decl! { let ghost said = terms@; }
    let mut terms = terms;
    let of = terms.remove(0);
    let r = utf16(of);
    proof! {
        assert forall|w: World, at: Scope, values: Seq<Value>|
            #![trigger worth(w, r, at, row_value(w.env, "length"@, values))]
            admits(w.module, w.env) && each_worth(w, said, at, values) implies worth(
            w,
            r,
            at,
            row_value(w.env, "length"@, values),
        ) by {
            reveal_strlit("add");
            reveal_strlit("subtract");
            reveal_strlit("multiply");
            reveal_strlit("length");
            assert(values =~= seq![values[0]]);
            assert(worth(w, said[0], at, values[0]));
            lemma_length_out(w.env, values[0]);
            lemma_call_worth(w, r, utf16_length(), seq![of], at, seq![values[0]], length_value(values[0]));
        }
    }
    r
}

/// A box of a function of these.
#[verus_spec(r =>
    requires
        !(terms@.len() == 2 && (name@ == "add"@ || name@ == "subtract"@ || name@ == "multiply"@)),
        !(terms@.len() == 1 && name@ == "length"@),
    ensures
        plainly(r.formal()),
        forall|w: World, at: Scope, values: Seq<Value>|
            #![trigger worth(w, r, at, row_value(w.env, name@, values))]
            admits(w.module, w.env) && each_worth(w, terms@, at, values) ==> worth(
                w,
                r,
                at,
                row_value(w.env, name@, values),
            ),
)]
fn box_row(name: &str, terms: Vec<Term>) -> Term {
    proof_decl! { let ghost said = terms@; }
    let r = pure(name, terms);
    proof! {
        assert forall|w: World, at: Scope, values: Seq<Value>|
            #![trigger worth(w, r, at, row_value(w.env, name@, values))]
            admits(w.module, w.env) && each_worth(w, said, at, values) implies worth(
            w,
            r,
            at,
            row_value(w.env, name@, values),
        ) by {
            assert(row_value(w.env, name@, values) == answer(w.env, name@, values));
            assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(w, x, at, answer(w.env, name@, values)) by {
                lemma_asks_worth(w, x, name@, said, at, values);
            }
        }
    }
    r
}

/// Whether a number has a sign.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, below: bool|
            #![trigger worth(w, sign, at, sign_value(below))]
            worth(w, sign, at, sign_value(below)) ==> true_when(w, r, at, below == minus),
)]
pub(super) fn signed(sign: Term, minus: bool) -> Predicate {
    proof_decl! { let ghost of = sign; }
    let value = whole(if minus { -1 } else { 1 });
    proof_decl! { let ghost given = seq![value]; }
    let r = test(sign, Op::Eq(None), vec![value]);
    proof! {
        assert forall|w: World, at: Scope, below: bool|
            #![trigger worth(w, of, at, sign_value(below))]
            worth(w, of, at, sign_value(below)) implies true_when(w, r, at, below == minus) by {
            let t: int = if minus { -1int } else { 1int };
            assert(worth(w, value, at, Value::Int(t)));
            lemma_int_meets(w, if below { -1int } else { 1int }, t);
            assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, at, below == minus) by {
                lemma_tests_tell(w, p, of, Op::Eq(None), given, at, sign_value(below), seq![Value::Int(t)]);
            }
        }
    }
    r
}

/// -1 where a predicate holds, and else 1.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, below: bool|
            (forall|i: nat| #[trigger] true_when(w, holds, at.part(i), below)) ==> #[trigger] worth(w, r, at, sign_value(below)),
)]
fn minus_where(holds: Predicate) -> Term {
    proof_decl! { let ghost when = holds; }
    let minus = whole(-1);
    let plus = whole(1);
    proof_decl! { let ghost (then, otherwise) = (minus, plus); }
    let r = Term::choose(vec![(holds, minus)], Some(plus));
    proof! {
        assert forall|w: World, at: Scope, below: bool|
            (forall|i: nat| #[trigger] true_when(w, when, at.part(i), below)) implies #[trigger] worth(w, r, at, sign_value(below)) by {
            assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(w, x, at, sign_value(below)) by {
                let cases = x->Choose_0;
                assert(true_when(w, when, at.part(0), below));
                assert(says(when.formal(), cases[0].0));
                assert(says_term(then.formal(), cases[0].1));
                assert(cases[0].1 == means::Term::Const(sign_value(true)));
                assert(says_term(otherwise.formal(), *(x->Choose_1->0)));
                lemma_minus_where(w, x, at, below);
            }
        }
    }
    r
}

/// Whether a value is below 0.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, v: Value|
            #![trigger worth(w, of.term, at, v)]
            worth(w, of.term, at, v) ==> true_when(w, r, at, under(w, v)),
)]
fn below_zero(of: &Val) -> Predicate {
    let value = whole(0);
    let term = of.term.again();
    proof_decl! { let ghost given = seq![value]; let ghost own = term; }
    let r = test(term, Op::Lt, vec![value]);
    proof! {
        assert forall|w: World, at: Scope, v: Value|
            #![trigger worth(w, of.term, at, v)]
            worth(w, of.term, at, v) implies true_when(w, r, at, under(w, v)) by {
            assert(worth(w, own, at, v));
            assert(worth(w, value, at, Value::Int(0)));
            assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, at, under(w, v)) by {
                lemma_tests_tell(w, p, own, Op::Lt, given, at, v, seq![Value::Int(0)]);
            }
        }
    }
    r
}

#[verus_verify]
impl Number {
    #[verus_spec(r => ensures r.val == val, r.sign is None)]
    const fn plain(val: Val) -> Self {
        Self { val, sign: None }
    }

    /// Its sign, whatever it is.
    #[verus_spec(r =>
        ensures
            forall|w: World, at: Scope, v: Value, below: bool|
                #![trigger worth(w, r, at, sign_value(below)), self.signed_by(w, at, *literal, v, below)]
                worth(w, self.val.term, at, v) && self.signed_by(w, at, *literal, v, below)
                    ==> worth(w, r, at, sign_value(below)),
    )]
    #[expect(clippy::ref_option, reason = "the proof names the literal itself")]
    fn signs(&self, literal: &Option<Literal>) -> Term {
        match (&self.sign, literal) {
            (Some(sign), _) => sign.again(),
            (None, Some(Literal::Int(n))) => whole(if *n < 0 { -1 } else { 1 }),
            (None, Some(Literal::Real(x, _))) => whole(if x.to_bits() > 0x8000_0000_0000_0000 {
                -1
            } else {
                1
            }),
            _ => {
                let holds = below_zero(&self.val);
                proof_decl! { let ghost when = holds; }
                let r = minus_where(holds);
                proof! {
                    assert forall|w: World, at: Scope, v: Value, below: bool|
                        #![trigger worth(w, r, at, sign_value(below)), self.signed_by(w, at, *literal, v, below)]
                        worth(w, self.val.term, at, v) && below == under(w, v) implies worth(w, r, at, sign_value(below)) by {
                        assert forall|i: nat| #[trigger] true_when(w, when, at.part(i), below) by {
                            lemma_worth_part(w, self.val.term, at, i, v);
                        }
                    }
                }
                r
            }
        }
    }
}

verus! {

// How a script grows ---------------------------------------------------------
/// Whether one of some fields has to be there.
pub(super) open spec fn some_sure(fields: Seq<(Seq<char>, bool)>) -> bool {
    exists|i: int| 0 <= i < fields.len() && !(#[trigger] fields[i]).1
}

/// The optional fields after some more are read.
pub(super) open spec fn all_optional(of: Seq<Seq<char>>, fields: Seq<(Seq<char>, bool)>) -> Seq<
    Seq<char>,
>
    decreases fields.len(),
{
    if fields.len() == 0 {
        of
    } else {
        let last = fields.last();
        with_field(all_optional(of, fields.drop_last()), last.0, last.1)
    }
}

/// The columns some fields are read from.
pub(super) open spec fn columns_of(
    renamed: Seq<(Seq<char>, Seq<char>)>,
    fields: Seq<(Seq<char>, bool)>,
) -> Seq<Seq<char>> {
    fields.map_values(|f: (Seq<char>, bool)| column_of(read_as(renamed, f.0)))
}

/// Whether a lowering has read these fields since another, and changed nothing
/// else.
pub(super) open(super) spec fn went_on(
    old: Lower,
    new: Lower,
    fields: Seq<(Seq<char>, bool)>,
) -> bool {
    &&& new.goes_on(old)
    &&& new.asking == old.asking
    &&& new.s == old.s
    &&& new.merged == old.merged
    &&& new.reads.signs == old.reads.signs
    &&& new.reads.places == old.reads.places
    &&& new.reads.sure == (old.reads.sure || some_sure(fields))
    &&& views(new.reads.optional@) == all_optional(views(old.reads.optional@), fields)
    &&& new.reads.script is Some <==> old.reads.script is Some
}

/// Whether the names of a script can be given their values: for picks that the
/// part runs for, `runs` of them, names stand for the ones before it and these.
pub(super) open(super) spec fn goes(
    old: Lower,
    before: Seq<Bound>,
    after: Seq<Bound>,
    fields: Seq<(Seq<char>, bool)>,
    runs: spec_fn(Asked, Seq<Value>) -> bool,
) -> bool {
    forall|q: Asked, w: World, at: Scope, picks: Seq<Value>, here: Scope, p: Seq<Value>|
        #![trigger old.fits(q, w, at), chain::named(w, at, before, picks, here), are_picks(q, fields, p)]
        old.fits(q, w, at) && chain::readable(after) && chain::named(w, at, before, picks, here)
            && are_picks(q, fields, p) && runs(q, p) ==> exists|there: Scope| #[trigger]
            chain::named(w, at, after, picks + p, there)
}

/// Whether what each long run has come to stays one value.
pub(super) open(super) spec fn keeps_sound(
    old: Lower,
    before: Seq<Bound>,
    after: Seq<Bound>,
) -> bool {
    forall|q: Asked, w: World, at: Scope|
        #![trigger old.fits(q, w, at), chain::sound(w, at, after)]
        old.fits(q, w, at) && chain::sound(w, at, before) ==> chain::sound(w, at, after)
}

/// Whether `fact` holds of the picks of a part wherever the names of the script
/// stand for theirs, also after more names are added.
pub(super) open(super) spec fn shows(
    old: Lower,
    after: Seq<Bound>,
    from: int,
    count: int,
    fact: spec_fn(Asked, World, Scope, Seq<Value>) -> bool,
) -> bool {
    forall|q: Asked, w: World, at: Scope, all: Seq<Bound>, picks: Seq<Value>, here: Scope|
        #![trigger old.fits(q, w, at), chain::named(w, at, all, picks, here)]
        old.fits(q, w, at) && all.len() >= after.len() && all.take(after.len() as int) == after
            && chain::readable(all) && chain::named(w, at, all, picks, here) ==> fact(
            q,
            w,
            here,
            picks.subrange(from, from + count),
        )
}

/// A part of a script: what it reads, the names it adds, and what holds of the
/// values they stand for.
pub(super) open(super) spec fn grew(
    old: Lower,
    new: Lower,
    fields: Seq<(Seq<char>, bool)>,
    runs: spec_fn(Asked, Seq<Value>) -> bool,
    fact: spec_fn(Asked, World, Scope, Seq<Value>) -> bool,
) -> bool {
    &&& went_on(old, new, fields)
    &&& old.reads.script matches Some(before) ==> (new.reads.script matches Some(after) && {
        &&& after@.len() >= before@.len()
        &&& after@.take(before@.len() as int) == before@
        &&& chain::columns(after@) == chain::columns(before@) + columns_of(
            renamed(old.renamed),
            fields,
        )
        &&& goes(old, before@, after@, fields, runs)
        &&& keeps_sound(old, before@, after@)
        &&& shows(old, after@, chain::columns(before@).len() as int, fields.len() as int, fact)
    })
}

/// What a script is taken to run for: the picks a part does not stop it for.
pub(super) open spec fn runs_of(of: Expr, place: bool) -> spec_fn(Asked, Seq<Value>) -> bool {
    |q: Asked, p: Seq<Value>| !stops(q, of, p, place)
}

/// What a term and the sign beside it are worth, of an expression.
pub(super) open spec fn comes_to(of: Expr, val: Term, sign: Option<Term>, place: bool) -> spec_fn(
    Asked,
    World,
    Scope,
    Seq<Value>,
) -> bool {
    |q: Asked, w: World, here: Scope, p: Seq<Value>|
        {
            &&& worth(w, val, here, worked(q, of, p))
            &&& sign matches Some(s) ==> worth(w, s, here, sign_value(minus(q, of, p)))
            &&& !stops(q, of, p, place)
        }
}

/// The type of what an expression comes to, and whether it carries a sign.
pub(super) open(super) spec fn typed(old: Lower, of: Expr, ty: Ty, signed: bool) -> bool {
    forall|q: Asked, w: World, at: Scope|
        #![trigger old.fits(q, w, at)]
        old.fits(q, w, at) ==> ty == type_in(q, of) && signed == (old.reads.signs && may(q, of))
}

/// The same outside a script, where a field is its column and what reads none is
/// computed where it is written.
pub(super) open(super) spec fn alone(old: Lower, of: Expr, val: Term, sign: Option<Term>) -> bool {
    old.reads.script is None ==> {
        &&& of.says matches Says::Field { name, .. } ==> forall|q: Asked, w: World, at: Scope|
            #![trigger old.fits(q, w, at)]
            old.fits(q, w, at) ==> worth(w, val, at, value_of(q, name@))
        &&& !names_a_field(of) ==> forall|q: Asked, w: World, at: Scope|
            #![trigger old.fits(q, w, at)]
            old.fits(q, w, at) ==> worth(w, val, at, worked(q, of, Seq::empty())) && (
            sign matches Some(s) ==> worth(w, s, at, sign_value(minus(q, of, Seq::empty()))))
    }
}

// How two parts add up --------------------------------------------------------
/// Fields read one after the other.
pub(super) proof fn lemma_fields_add(
    of: Seq<Seq<char>>,
    renamed: Seq<(Seq<char>, Seq<char>)>,
    a: Seq<(Seq<char>, bool)>,
    b: Seq<(Seq<char>, bool)>,
)
    ensures
        some_sure(a + b) == (some_sure(a) || some_sure(b)),
        all_optional(of, a + b) == all_optional(all_optional(of, a), b),
        columns_of(renamed, a + b) == columns_of(renamed, a) + columns_of(renamed, b),
    decreases b.len(),
{
    assert(columns_of(renamed, a + b) =~= columns_of(renamed, a) + columns_of(renamed, b));
    let all = a + b;
    if some_sure(a) {
        let i = choose|i: int| 0 <= i < a.len() && !(#[trigger] a[i]).1;
        assert(all[i] == a[i]);
    }
    if some_sure(b) {
        let i = choose|i: int| 0 <= i < b.len() && !(#[trigger] b[i]).1;
        assert(all[a.len() + i] == b[i]);
    }
    if some_sure(all) {
        let i = choose|i: int| 0 <= i < all.len() && !(#[trigger] all[i]).1;
        if i < a.len() {
            assert(all[i] == a[i]);
        } else {
            assert(all[i] == b[i - a.len()]);
        }
    }
    if b.len() == 0 {
        assert(all =~= a);
    } else {
        assert(all.drop_last() =~= a + b.drop_last());
        assert(all.last() == b.last());
        lemma_fields_add(of, renamed, a, b.drop_last());
    }
}

/// What can be read of all the names can be read of the first.
proof fn lemma_readable_prefix(bounds: Seq<Bound>, k: int)
    requires
        0 <= k <= bounds.len(),
        chain::readable(bounds),
    ensures
        chain::readable(bounds.take(k)),
{
    let less = bounds.take(k);
    assert forall|i: int| 0 <= i < less.len() implies (#[trigger] less[i] matches Bound::SoFar(run)
        ==> exists|x: means::Term| #[trigger] says_term(run.formal(), x)) by {
        assert(less[i] == bounds[i]);
    }
}

/// A part that reads no field and adds no name.
proof fn lemma_grew_none(
    old: Lower,
    new: Lower,
    runs: spec_fn(Asked, Seq<Value>) -> bool,
    fact: spec_fn(Asked, World, Scope, Seq<Value>) -> bool,
)
    requires
        new == old,
        forall|q: Asked, w: World, here: Scope|
            #![trigger old.fits(q, w, here)]
            old.fits(q, w, here) ==> fact(q, w, here, Seq::empty()),
    ensures
        grew(old, new, Seq::empty(), runs, fact),
{
    let none = Seq::<(Seq<char>, bool)>::empty();
    assert(!some_sure(none));
    assert(went_on(old, new, none));
    if let Some(script) = old.reads.script {
        let bounds = script@;
        assert(bounds.take(bounds.len() as int) =~= bounds);
        assert(chain::columns(bounds) + columns_of(renamed(old.renamed), none) =~= chain::columns(
            bounds,
        ));
        assert forall|q: Asked, w: World, at: Scope, picks: Seq<Value>, here: Scope, p: Seq<Value>|
            #![trigger old.fits(q, w, at), chain::named(w, at, bounds, picks, here), are_picks(q, none, p)]
            old.fits(q, w, at) && chain::readable(bounds) && chain::named(
                w,
                at,
                bounds,
                picks,
                here,
            ) && are_picks(q, none, p) && runs(q, p) implies exists|there: Scope| #[trigger]
            chain::named(w, at, bounds, picks + p, there) by {
            assert(picks + p =~= picks);
        }
        assert forall|
            q: Asked,
            w: World,
            at: Scope,
            all: Seq<Bound>,
            picks: Seq<Value>,
            here: Scope,
        |
            #![trigger old.fits(q, w, at), chain::named(w, at, all, picks, here)]
            old.fits(q, w, at) && all.len() >= bounds.len() && all.take(bounds.len() as int)
                == bounds && chain::readable(all) && chain::named(
                w,
                at,
                all,
                picks,
                here,
            ) implies fact(
            q,
            w,
            here,
            picks.subrange(
                chain::columns(bounds).len() as int,
                chain::columns(bounds).len() as int + 0,
            ),
        ) by {
            chain::lemma_named(w, at, all, picks, here);
            assert(old.fits(q, w, here));
            let from = chain::columns(bounds).len() as int;
            chain::lemma_columns_prefix(all, bounds.len() as int);
            assert(picks.subrange(from, from + 0) =~= Seq::<Value>::empty());
        }
    }
}

/// One part after another.
proof fn lemma_grew_more(
    a: Lower,
    b: Lower,
    c: Lower,
    first: Seq<(Seq<char>, bool)>,
    second: Seq<(Seq<char>, bool)>,
    runs_first: spec_fn(Asked, Seq<Value>) -> bool,
    fact_first: spec_fn(Asked, World, Scope, Seq<Value>) -> bool,
    runs_second: spec_fn(Asked, Seq<Value>) -> bool,
    fact_second: spec_fn(Asked, World, Scope, Seq<Value>) -> bool,
    runs: spec_fn(Asked, Seq<Value>) -> bool,
    fact: spec_fn(Asked, World, Scope, Seq<Value>) -> bool,
)
    requires
        grew(a, b, first, runs_first, fact_first),
        grew(b, c, second, runs_second, fact_second),
        forall|q: Asked, p: Seq<Value>|
            #![trigger runs(q, p)]
            p.len() == first.len() + second.len() && runs(q, p) ==> runs_first(
                q,
                p.take(first.len() as int),
            ) && runs_second(q, p.skip(first.len() as int)),
        forall|q: Asked, w: World, here: Scope, p: Seq<Value>|
            #![trigger fact(q, w, here, p)]
            a.fits(q, w, here) && p.len() == first.len() + second.len() && fact_first(
                q,
                w,
                here,
                p.take(first.len() as int),
            ) && fact_second(q, w, here, p.skip(first.len() as int)) ==> fact(q, w, here, p),
    ensures
        grew(a, c, first + second, runs, fact),
{
    let all_fields = first + second;
    lemma_fields_add(views(a.reads.optional@), renamed(a.renamed), first, second);
    assert(went_on(a, c, all_fields));
    if let Some(script) = a.reads.script {
        let one = script@;
        let two = b.reads.script->0@;
        let three = c.reads.script->0@;
        assert(b.renamed == a.renamed);
        assert(three.take(one.len() as int) =~= one) by {
            assert(three.take(two.len() as int).take(one.len() as int) =~= three.take(
                one.len() as int,
            ));
        }
        assert(chain::columns(three) =~= chain::columns(one) + columns_of(
            renamed(a.renamed),
            all_fields,
        ));
        let n = first.len() as int;
        let m = second.len() as int;
        let from = chain::columns(one).len() as int;
        assert(chain::columns(two).len() == from + n);
        assert forall|q: Asked, w: World, at: Scope, picks: Seq<Value>, here: Scope, p: Seq<Value>|
            #![trigger a.fits(q, w, at), chain::named(w, at, one, picks, here), are_picks(q, all_fields, p)]
            a.fits(q, w, at) && chain::readable(three) && chain::named(w, at, one, picks, here)
                && are_picks(q, all_fields, p) && runs(q, p) implies exists|there: Scope|
         #[trigger]
            chain::named(w, at, three, picks + p, there) by {
            let (p1, p2) = (p.take(n), p.skip(n));
            assert(are_picks(q, first, p1)) by {
                assert forall|i: int| 0 <= i < first.len() implies picked(
                    value_of(q, first[i].0),
                    #[trigger] p1[i],
                ) by {
                    assert(all_fields[i] == first[i]);
                    assert(p1[i] == p[i]);
                }
            }
            assert(are_picks(q, second, p2)) by {
                assert forall|i: int| 0 <= i < second.len() implies picked(
                    value_of(q, second[i].0),
                    #[trigger] p2[i],
                ) by {
                    assert(all_fields[n + i] == second[i]);
                    assert(p2[i] == p[n + i]);
                }
            }
            lemma_readable_prefix(three, two.len() as int);
            let middle = choose|middle: Scope| #[trigger]
                chain::named(w, at, two, picks + p1, middle);
            assert(b.fits(q, w, at));
            let there = choose|there: Scope| #[trigger]
                chain::named(w, at, three, (picks + p1) + p2, there);
            assert((picks + p1) + p2 =~= picks + p);
        }
        assert forall|
            q: Asked,
            w: World,
            at: Scope,
            all: Seq<Bound>,
            picks: Seq<Value>,
            here: Scope,
        |
            #![trigger a.fits(q, w, at), chain::named(w, at, all, picks, here)]
            a.fits(q, w, at) && all.len() >= three.len() && all.take(three.len() as int) == three
                && chain::readable(all) && chain::named(w, at, all, picks, here) implies fact(
            q,
            w,
            here,
            picks.subrange(from, from + all_fields.len()),
        ) by {
            assert(all.take(two.len() as int) =~= two) by {
                assert(all.take(three.len() as int).take(two.len() as int) =~= all.take(
                    two.len() as int,
                ));
            }
            assert(b.fits(q, w, at));
            chain::lemma_named(w, at, all, picks, here);
            assert(a.fits(q, w, here));
            chain::lemma_columns_prefix(all, three.len() as int);
            let p = picks.subrange(from, from + all_fields.len());
            assert(p.take(n) =~= picks.subrange(from, from + n));
            assert(p.skip(n) =~= picks.subrange(from + n, from + n + m));
        }
        assert forall|q: Asked, w: World, at: Scope|
            #![trigger a.fits(q, w, at), chain::sound(w, at, three)]
            a.fits(q, w, at) && chain::sound(w, at, one) implies chain::sound(w, at, three) by {
            assert(b.fits(q, w, at));
            assert(chain::sound(w, at, two));
        }
    }
}

/// What holds of a part, said another way.
proof fn lemma_grew_so(
    old: Lower,
    new: Lower,
    fields: Seq<(Seq<char>, bool)>,
    runs_first: spec_fn(Asked, Seq<Value>) -> bool,
    fact_first: spec_fn(Asked, World, Scope, Seq<Value>) -> bool,
    runs: spec_fn(Asked, Seq<Value>) -> bool,
    fact: spec_fn(Asked, World, Scope, Seq<Value>) -> bool,
)
    requires
        grew(old, new, fields, runs_first, fact_first),
        forall|q: Asked, p: Seq<Value>|
            #![trigger runs(q, p)]
            p.len() == fields.len() && runs(q, p) ==> runs_first(q, p),
        forall|q: Asked, w: World, here: Scope, p: Seq<Value>|
            #![trigger fact(q, w, here, p)]
            old.fits(q, w, here) && p.len() == fields.len() && fact_first(q, w, here, p) ==> fact(
                q,
                w,
                here,
                p,
            ),
    ensures
        grew(old, new, fields, runs, fact),
{
    if let Some(script) = old.reads.script {
        let one = script@;
        let two = new.reads.script->0@;
        let from = chain::columns(one).len() as int;
        assert forall|
            q: Asked,
            w: World,
            at: Scope,
            all: Seq<Bound>,
            picks: Seq<Value>,
            here: Scope,
        |
            #![trigger old.fits(q, w, at), chain::named(w, at, all, picks, here)]
            old.fits(q, w, at) && all.len() >= two.len() && all.take(two.len() as int) == two
                && chain::readable(all) && chain::named(w, at, all, picks, here) implies fact(
            q,
            w,
            here,
            picks.subrange(from, from + fields.len()),
        ) by {
            chain::lemma_named(w, at, all, picks, here);
            assert(old.fits(q, w, here));
            chain::lemma_columns_prefix(all, two.len() as int);
        }
    }
}

/// A name for what a run has come to, which is `val` of the picks.
proof fn lemma_grew_named(
    a: Lower,
    b: Lower,
    c: Lower,
    fields: Seq<(Seq<char>, bool)>,
    runs: spec_fn(Asked, Seq<Value>) -> bool,
    fact: spec_fn(Asked, World, Scope, Seq<Value>) -> bool,
    fact_named: spec_fn(Asked, World, Scope, Seq<Value>) -> bool,
    t: Term,
    r: Term,
    val: spec_fn(Asked, Seq<Value>) -> Value,
)
    requires
        grew(a, b, fields, runs, fact),
        went_on(b, c, Seq::empty()),
        b.reads.script matches Some(before) ==> (c.reads.script matches Some(after) && after@
            == before@.push(Bound::SoFar(t)) && (forall|x: means::Term| #[trigger]
            says_term(r.formal(), x) ==> x == means::Term::Element(
                chain::name_of(before@.len() as int),
            ))),
        forall|q: Asked, p: Seq<Value>|
            #![trigger val(q, p)]
            p.len() == fields.len() && runs(q, p) ==> !(val(q, p) is Missing),
        forall|q: Asked, w: World, here: Scope, p: Seq<Value>|
            #![trigger fact(q, w, here, p)]
            a.fits(q, w, here) && p.len() == fields.len() && fact(q, w, here, p) ==> worth(
                w,
                t,
                here,
                val(q, p),
            ),
        forall|q: Asked, w: World, here: Scope, p: Seq<Value>|
            #![trigger fact_named(q, w, here, p)]
            a.fits(q, w, here) && p.len() == fields.len() && fact(q, w, here, p) && worth(
                w,
                r,
                here,
                val(q, p),
            ) && !(val(q, p) is Missing) ==> fact_named(q, w, here, p),
    ensures
        grew(a, c, fields, runs, fact_named),
{
    reveal_with_fuel(with_field, 1);
    let none = Seq::<(Seq<char>, bool)>::empty();
    assert(fields + none =~= fields);
    assert(!some_sure(none));
    assert(all_optional(views(b.reads.optional@), none) == views(b.reads.optional@));
    assert(went_on(a, c, fields));
    if let Some(script) = a.reads.script {
        let one = script@;
        let two = b.reads.script->0@;
        let three = c.reads.script->0@;
        let k = two.len() as int;
        let n = fields.len() as int;
        let from = chain::columns(one).len() as int;
        assert(three.drop_last() =~= two);
        assert(three.take(k) =~= two);
        assert(three[k] == Bound::SoFar(t));
        assert(three.take(one.len() as int) =~= two.take(one.len() as int));
        assert(chain::columns(three) == chain::columns(two));
        assert(chain::columns(two).len() == from + n);
        assert forall|q: Asked, w: World, at: Scope, picks: Seq<Value>, here: Scope, p: Seq<Value>|
            #![trigger a.fits(q, w, at), chain::named(w, at, one, picks, here), are_picks(q, fields, p)]
            a.fits(q, w, at) && chain::readable(three) && chain::named(w, at, one, picks, here)
                && are_picks(q, fields, p) && runs(q, p) implies exists|there: Scope| #[trigger]
            chain::named(w, at, three, picks + p, there) by {
            lemma_readable_prefix(three, k);
            let middle = choose|middle: Scope| #[trigger]
                chain::named(w, at, two, picks + p, middle);
            chain::lemma_named(w, at, one, picks, here);
            chain::lemma_named(w, at, two, picks + p, middle);
            assert(two.take(k) =~= two);
            assert((picks + p).subrange(from, from + n) =~= p);
            assert(fact(q, w, middle, p));
            assert(a.fits(q, w, middle));
            let v = val(q, p);
            let there = middle.element(0, chain::name_of(k), v);
            reveal_with_fuel(chain::named, 2);
            assert(alike(there, there));
            assert(chain::named(w, at, three, picks + p, there));
        }
        assert forall|q: Asked, w: World, at: Scope|
            #![trigger a.fits(q, w, at), chain::sound(w, at, three)]
            a.fits(q, w, at) && chain::sound(w, at, one) implies chain::sound(w, at, three) by {
            assert(chain::sound(w, at, two));
            assert forall|i: int, picks: Seq<Value>, here: Scope|
                0 <= i < three.len() && chain::readable(three.take(i + 1))
                    && #[trigger] chain::named(w, at, three.take(i), picks, here) implies (
            three[i] matches Bound::SoFar(run) ==> exists|v: Value| #[trigger]
                worth(w, run, here, v)) by {
                if i < k {
                    assert(three.take(i) =~= two.take(i));
                    assert(three.take(i + 1) =~= two.take(i + 1));
                    assert(three[i] == two[i]);
                } else {
                    assert(three.take(i + 1) =~= three);
                    lemma_readable_prefix(three, k);
                    assert(two.take(k) =~= two);
                    chain::lemma_named(w, at, two, picks, here);
                    let p = picks.subrange(from, from + n);
                    assert(fact(q, w, here, p));
                    assert(a.fits(q, w, here));
                    assert(worth(w, t, here, val(q, p)));
                }
            }
        }
        assert forall|
            q: Asked,
            w: World,
            at: Scope,
            all: Seq<Bound>,
            picks: Seq<Value>,
            here: Scope,
        |
            #![trigger a.fits(q, w, at), chain::named(w, at, all, picks, here)]
            a.fits(q, w, at) && all.len() >= three.len() && all.take(three.len() as int) == three
                && chain::readable(all) && chain::named(w, at, all, picks, here) implies fact_named(
            q,
            w,
            here,
            picks.subrange(from, from + n),
        ) by {
            assert(all.take(k) =~= two) by {
                assert(all.take(three.len() as int).take(k) =~= all.take(k));
            }
            assert(all[k] == all.take(three.len() as int)[k]);
            chain::lemma_named(w, at, all, picks, here);
            let p = picks.subrange(from, from + n);
            chain::lemma_element_so_far(w, at, all, picks, here, k);
            let few = chain::columns(two).len() as int;
            let v = here.elements[chain::name_of(k)];
            let before = choose|before: Scope|
                #![trigger worth(w, t, before, v)]
                chain::named(w, at, two, picks.take(few), before) && !(v is Missing) && worth(
                    w,
                    t,
                    before,
                    v,
                );
            assert(picks.take(few).subrange(from, from + n) =~= p);
            lemma_readable_prefix(all, k);
            assert(two.take(k) =~= two);
            assert(fact(q, w, before, p));
            chain::lemma_named(w, at, two, picks.take(few), before);
            assert(a.fits(q, w, before));
            assert(worth(w, t, before, val(q, p)));
            let x = choose|x: means::Term| #[trigger] says_term(t.formal(), x);
            chain::lemma_worth_one(w, t, before, x, v, val(q, p));
            assert forall|y: means::Term| #[trigger] says_term(r.formal(), y) implies gives(
                w,
                y,
                here,
                v,
            ) by {
                lemma_plain_gives(w, y, here, v);
            }
            assert(a.fits(q, w, here));
            assert(fact(q, w, here, p));
        }
    }
}

/// What `read` does of a field, as a part of a script.
proof fn lemma_grew_read(
    a: Lower,
    b: Lower,
    name: Seq<char>,
    optional: bool,
    r: Term,
    runs: spec_fn(Asked, Seq<Value>) -> bool,
    fact: spec_fn(Asked, World, Scope, Seq<Value>) -> bool,
)
    requires
        b.goes_on(a),
        b.asking == a.asking,
        b.s == a.s,
        b.merged == a.merged,
        b.reads.signs == a.reads.signs,
        b.reads.places == a.reads.places,
        b.reads.sure == (a.reads.sure || !optional),
        views(b.reads.optional@) == with_field(views(a.reads.optional@), name, optional),
        a.reads.script is None ==> b.reads.script is None,
        a.reads.script matches Some(before) ==> (b.reads.script matches Some(after) && after@
            == before@.push(after@.last()) && chain::columns(after@) == chain::columns(
            before@,
        ).push(column_of(read_as(renamed(a.renamed), name))) && (after@.last() is OrNull
            <==> a.reads.places) && !(after@.last() is SoFar) && forall|
            w: World,
            at: Scope,
            all: Seq<Bound>,
            picks: Seq<Value>,
            here: Scope,
        |
            #![trigger chain::named(w, at, all, picks, here), worth(w, r, here, picks[chain::columns(before@).len() as int])]
            all.len() >= after@.len() && all.take(after@.len() as int) == after@ && chain::named(
                w,
                at,
                all,
                picks,
                here,
            ) ==> worth(w, r, here, picks[chain::columns(before@).len() as int])),
        forall|q: Asked, p: Seq<Value>|
            #![trigger runs(q, p)]
            p.len() == 1 && runs(q, p) ==> a.reads.places || there(value_of(q, name)),
        forall|q: Asked, w: World, here: Scope, p: Seq<Value>|
            #![trigger fact(q, w, here, p)]
            a.fits(q, w, here) && p.len() == 1 && worth(w, r, here, p[0]) && (a.reads.places
                || there(value_of(q, name))) ==> fact(q, w, here, p),
    ensures
        grew(a, b, seq![(name, optional)], runs, fact),
{
    let fields = seq![(name, optional)];
    assert(fields.drop_last() =~= Seq::<(Seq<char>, bool)>::empty());
    assert(fields.last() == (name, optional));
    reveal_with_fuel(all_optional, 2);
    assert(some_sure(fields) == !optional) by {
        assert(fields[0] == (name, optional));
    }
    assert(went_on(a, b, fields));
    if let Some(script) = a.reads.script {
        let one = script@;
        let two = b.reads.script->0@;
        let k = one.len() as int;
        let from = chain::columns(one).len() as int;
        let column = column_of(read_as(renamed(a.renamed), name));
        assert(two.take(k) =~= one);
        assert(two.drop_last() =~= one);
        assert(columns_of(renamed(a.renamed), fields) =~= seq![column]);
        assert(chain::columns(two) =~= chain::columns(one) + seq![column]);
        assert forall|q: Asked, w: World, at: Scope|
            #![trigger a.fits(q, w, at), chain::sound(w, at, two)]
            a.fits(q, w, at) && chain::sound(w, at, one) implies chain::sound(w, at, two) by {
            assert forall|i: int, picks: Seq<Value>, here: Scope|
                0 <= i < two.len() && chain::readable(two.take(i + 1)) && #[trigger] chain::named(
                    w,
                    at,
                    two.take(i),
                    picks,
                    here,
                ) implies (two[i] matches Bound::SoFar(run) ==> exists|v: Value| #[trigger]
                worth(w, run, here, v)) by {
                if i < k {
                    assert(two.take(i) =~= one.take(i));
                    assert(two.take(i + 1) =~= one.take(i + 1));
                    assert(two[i] == one[i]);
                }
            }
        }
        assert forall|q: Asked, w: World, at: Scope, picks: Seq<Value>, here: Scope, p: Seq<Value>|
            #![trigger a.fits(q, w, at), chain::named(w, at, one, picks, here), are_picks(q, fields, p)]
            a.fits(q, w, at) && chain::readable(two) && chain::named(w, at, one, picks, here)
                && are_picks(q, fields, p) && runs(q, p) implies exists|there: Scope| #[trigger]
            chain::named(w, at, two, picks + p, there) by {
            let pick = p[0];
            assert(picks + p =~= picks.push(pick));
            assert(picks.push(pick).drop_last() =~= picks);
            assert(fields[0] == (name, optional));
            assert(picked(value_of(q, name), pick));
            reveal_with_fuel(chain::named, 2);
            chain::lemma_named(w, at, one, picks, here);
            assert(chain::columns(two).last() == column);
            match two[k] {
                Bound::Value(of) => {
                    assert(of@ == column);
                    assert(chain::column_in(at, of@) == value_of(q, name));
                    let next = here.element(0, chain::name_of(k), pick);
                    assert(alike(next, next));
                    assert(chain::named(w, at, two, picks.push(pick), next));
                },
                Bound::OrNull(of) => {
                    assert(of@ == column);
                    assert(chain::column_in(at, of@) == value_of(q, name));
                    let next = here.element(
                        0,
                        chain::name_of(k),
                        chain::stood_in(chain::column_in(at, of@), pick),
                    );
                    assert(alike(next, next));
                    assert(chain::named(w, at, two, picks.push(pick), next));
                },
                Bound::SoFar(_) => {},
            }
        }
        assert forall|
            q: Asked,
            w: World,
            at: Scope,
            all: Seq<Bound>,
            picks: Seq<Value>,
            here: Scope,
        |
            #![trigger a.fits(q, w, at), chain::named(w, at, all, picks, here)]
            a.fits(q, w, at) && all.len() >= two.len() && all.take(two.len() as int) == two
                && chain::readable(all) && chain::named(w, at, all, picks, here) implies fact(
            q,
            w,
            here,
            picks.subrange(from, from + 1),
        ) by {
            chain::lemma_named(w, at, all, picks, here);
            chain::lemma_columns_prefix(all, two.len() as int);
            let p = picks.subrange(from, from + 1);
            assert(p[0] == picks[from]);
            assert(worth(w, r, here, picks[from]));
            assert(all[k] == all.take(two.len() as int)[k]);
            assert(all.take(k) =~= one) by {
                assert(all.take(two.len() as int).take(k) =~= all.take(k));
            }
            if !a.reads.places {
                chain::lemma_named_value(w, at, all, picks, here, k);
                assert(chain::columns(two).last() == column);
                match all[k] {
                    Bound::Value(of) => {
                        assert(of@ == column);
                        assert(chain::column_in(at, of@) == value_of(q, name));
                    },
                    _ => {},
                }
            }
            assert(a.fits(q, w, here));
        }
    }
}

/// A term keeps what it is worth where it is given its place.
proof fn lemma_at_worth(w: World, r: Term, of: Term, at: Scope, v: Value)
    requires
        dressed(r.formal(), of.formal()),
        worth(w, of, at, v),
    ensures
        worth(w, r, at, v),
{
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(
        w,
        x,
        at,
        v,
    ) by {
        lemma_dressed_term(r.formal(), of.formal(), x);
    }
}

// The cases of a number --------------------------------------------------------
/// A literal is itself, with its sign where it is -0.0.
proof fn lemma_number_literal(
    a: Lower,
    of: Expr,
    literal: Written,
    val: Term,
    ty: Ty,
    sign: Option<Term>,
)
    requires
        literal_in(of) == Some(literal),
        ty == type_of_written(literal),
        forall|w: World, at: Scope| #[trigger] worth(w, val, at, itself(literal)),
        sign is Some <==> a.reads.signs && itself(literal) == Value::Real(0x8000_0000_0000_0000u64),
        sign matches Some(s) ==> forall|w: World, at: Scope| #[trigger]
            worth(w, s, at, sign_value(true)),
    ensures
        grew(a, a, reads(of), runs_of(of, a.reads.places), comes_to(of, val, sign, a.reads.places)),
        typed(a, of, ty, sign is Some),
        alone(a, of, val, sign),
{
    let places = a.reads.places;
    lemma_literal_node(arbitrary(), of);
    assert forall|q: Asked, w: World, here: Scope|
        #![trigger a.fits(q, w, here)]
        a.fits(q, w, here) implies comes_to(of, val, sign, places)(q, w, here, Seq::empty()) by {
        assert(worked(q, of, Seq::empty()) == itself(literal));
        assert(!stops(q, of, Seq::empty(), places));
        assert(sign is Some ==> minus(q, of, Seq::empty()));
    }
    lemma_grew_none(a, a, runs_of(of, places), comes_to(of, val, sign, places));
    assert forall|q: Asked, w: World, at: Scope|
        #![trigger a.fits(q, w, at)]
        a.fits(q, w, at) implies ty == type_in(q, of) && (sign is Some) == (a.reads.signs && may(
        q,
        of,
    )) by {
        lemma_literal_node(q, of);
    }
    if a.reads.script is None {
        assert forall|q: Asked, w: World, at: Scope|
            #![trigger a.fits(q, w, at)]
            a.fits(q, w, at) implies worth(w, val, at, worked(q, of, Seq::empty())) && (
        sign matches Some(s) ==> worth(w, s, at, sign_value(minus(q, of, Seq::empty())))) by {
            assert(comes_to(of, val, sign, places)(q, w, at, Seq::empty()));
        }
    }
}

/// `+x` is `x`.
proof fn lemma_number_plus(a: Lower, b: Lower, of: Expr, x: Expr, val: Val, sign: Option<Term>)
    requires
        of.says matches Says::Signed { minus: turned, of: one } && !turned && *one == x,
        literal_in(of) is None,
        grew(
            a,
            b,
            reads(x),
            runs_of(x, a.reads.places),
            comes_to(x, val.term, sign, a.reads.places),
        ),
        typed(a, x, val.ty, sign is Some),
        alone(a, x, val.term, sign),
    ensures
        grew(
            a,
            b,
            reads(of),
            runs_of(of, a.reads.places),
            comes_to(of, val.term, sign, a.reads.places),
        ),
        typed(a, of, val.ty, sign is Some),
        alone(a, of, val.term, sign),
{
    let places = a.reads.places;
    assert(reads(of) == reads(x));
    assert(names_a_field(of) == names_a_field(x));
    assert forall|q: Asked, p: Seq<Value>| #[trigger]
        worked(q, of, p) == worked(q, x, p) && minus(q, of, p) == minus(q, x, p) && stops(
            q,
            of,
            p,
            places,
        ) == stops(q, x, p, places) by {}
    assert forall|q: Asked| #[trigger]
        type_in(q, of) == type_in(q, x) && may(q, of) == may(q, x) by {}
    assert forall|q: Asked, p: Seq<Value>|
        #![trigger runs_of(of, places)(q, p)]
        runs_of(of, places)(q, p) implies runs_of(x, places)(q, p) by {
        assert(worked(q, of, p) == worked(q, x, p));
    }
    assert forall|q: Asked, w: World, here: Scope, p: Seq<Value>|
        #![trigger comes_to(of, val.term, sign, places)(q, w, here, p)]
        comes_to(x, val.term, sign, places)(q, w, here, p) implies comes_to(
        of,
        val.term,
        sign,
        places,
    )(q, w, here, p) by {
        assert(worked(q, of, p) == worked(q, x, p));
    }
    lemma_grew_so(
        a,
        b,
        reads(x),
        runs_of(x, places),
        comes_to(x, val.term, sign, places),
        runs_of(of, places),
        comes_to(of, val.term, sign, places),
    );
    if a.reads.script is None {
        if !names_a_field(of) {
            assert forall|q: Asked, w: World, at: Scope|
                #![trigger a.fits(q, w, at)]
                a.fits(q, w, at) implies worth(w, val.term, at, worked(q, of, Seq::empty())) && (
            sign matches Some(s) ==> worth(w, s, at, sign_value(minus(q, of, Seq::empty())))) by {
                assert(worked(q, of, Seq::empty()) == worked(q, x, Seq::empty()));
            }
        }
    }
}

/// What the meaning says of `-x`.
proof fn lemma_turned_meaning(q: Asked, of: Expr, x: Expr, p: Seq<Value>, place: bool)
    requires
        of.says matches Says::Signed { minus: turned, of: one } && turned && *one == x,
        literal_in(of) is None,
    ensures
        worked(q, of, p) == arithmetic(Operation::Multiply, worked(q, x, p), Value::Int(-1)),
        stops(q, of, p, place) == stops(q, x, p, place),
        minus(q, of, p) == if may_be_signed(q, type_in(q, x)) {
            !minus(q, x, p)
        } else {
            under_zero(q, worked(q, of, p))
        },
        type_in(q, of) == type_in(q, x),
        may(q, of) == !is_whole(type_in(q, x)),
        reads(of) == reads(x),
        names_a_field(of) == names_a_field(x),
{
}

/// `-x` and its sign, where `x` and its sign are what they say.
proof fn lemma_turned_values(
    q: Asked,
    w: World,
    here: Scope,
    of: Expr,
    x: Expr,
    p: Seq<Value>,
    signs: bool,
    inner: Number,
    given: Seq<Term>,
    term: Term,
    both: Seq<Term>,
    raw: Term,
    made: Val,
    r: Number,
)
    requires
        admits(w.module, w.env),
        q.env == w.env,
        q.own == w.module.tokenizers,
        of.says matches Says::Signed { minus: turned, of: one } && turned && *one == x,
        literal_in(of) is None,
        inner.val.ty == type_in(q, x),
        (inner.sign is Some) == (signs && may(q, x)),
        given.len() == 2,
        given[0].formal() == inner.val.term.formal(),
        worth(w, given[1], here, Value::Int(-1)),
        made_call(term, operator("multiply"@), given),
        made.term == term,
        made.ty == inner.val.ty,
        both.len() == 2,
        forall|v: Value, below: bool|
            #![trigger inner.signed_by(w, here, None, v, below)]
            worth(w, inner.val.term, here, v) && inner.signed_by(w, here, None, v, below) ==> worth(
                w,
                both[0],
                here,
                sign_value(below),
            ),
        worth(w, both[1], here, sign_value(true)),
        made_call(raw, operator("multiply"@), both),
        r.val == made,
        r.sign is Some <==> signs && !is_whole(made.ty),
        forall|v: Value, below: bool|
            #![trigger worth(w, made.term, here, v), sign_value(below)]
            worth(w, made.term, here, v) && worth(w, raw, here, sign_value(below)) ==> (
            r.sign matches Some(s) ==> worth(
                w,
                s,
                here,
                sign_value(
                    if may_be_signed(q, made.ty) {
                        below
                    } else {
                        under_zero(q, v)
                    },
                ),
            )),
        worth(w, inner.val.term, here, worked(q, x, p)),
        inner.sign matches Some(s) ==> worth(w, s, here, sign_value(minus(q, x, p))),
    ensures
        worth(w, r.val.term, here, worked(q, of, p)),
        r.sign matches Some(s) ==> worth(w, s, here, sign_value(minus(q, of, p))),
{
    hide(worked);
    hide(minus);
    hide(may);
    hide(type_in);
    hide(under_zero);
    let v = worked(q, x, p);
    let product = arithmetic(Operation::Multiply, v, Value::Int(-1));
    lemma_turned_meaning(q, of, x, p, false);
    assert(given =~= seq![given[0], given[1]]);
    assert(both =~= seq![both[0], both[1]]);
    assert(worth(w, given[0], here, v));
    lemma_operator_worth(
        w,
        term,
        operator("multiply"@),
        given[0],
        given[1],
        here,
        v,
        Value::Int(-1),
    );
    assert(worth(w, made.term, here, product));
    if r.sign is Some {
        let below = if inner.sign is Some {
            minus(q, x, p)
        } else {
            under(w, v)
        };
        assert(inner.signed_by(w, here, None, v, below));
        assert(worth(w, both[0], here, sign_value(below)));
        lemma_operator_worth(
            w,
            raw,
            operator("multiply"@),
            both[0],
            both[1],
            here,
            sign_value(below),
            sign_value(true),
        );
        lemma_sign_product(below, true);
        assert(worth(w, raw, here, sign_value(!below)));
        if inner.sign is None {
            lemma_unsigned(q, x, p);
            lemma_under_is(q, w, v);
        }
        assert(below == minus(q, x, p));
        lemma_under_is(q, w, product);
    }
}

/// A test of the module finds below 0 what the meaning does.
proof fn lemma_under_is(q: Asked, w: World, v: Value)
    requires
        q.env == w.env,
        q.own == w.module.tokenizers,
    ensures
        under_zero(q, v) == under(w, v),
{
}

/// `-x` is `x` times -1, and its sign that of `x` turned.
proof fn lemma_number_turned(
    a: Lower,
    b: Lower,
    of: Expr,
    x: Expr,
    inner: Number,
    given: Seq<Term>,
    term: Term,
    both: Seq<Term>,
    raw: Term,
    made: Val,
    r: Number,
)
    requires
        of.says matches Says::Signed { minus: turned, of: one } && turned && *one == x,
        literal_in(of) is None,
        grew(
            a,
            b,
            reads(x),
            runs_of(x, a.reads.places),
            comes_to(x, inner.val.term, inner.sign, a.reads.places),
        ),
        typed(a, x, inner.val.ty, inner.sign is Some),
        alone(a, x, inner.val.term, inner.sign),
        given.len() == 2,
        given[0].formal() == inner.val.term.formal(),
        forall|w: World, at: Scope| #[trigger] worth(w, given[1], at, Value::Int(-1)),
        made_call(term, operator("multiply"@), given),
        made.term == term,
        made.ty == inner.val.ty,
        both.len() == 2,
        forall|w: World, at: Scope, v: Value, below: bool|
            #![trigger worth(w, both[0], at, sign_value(below)), inner.signed_by(w, at, None, v, below)]
            worth(w, inner.val.term, at, v) && inner.signed_by(w, at, None, v, below) ==> worth(
                w,
                both[0],
                at,
                sign_value(below),
            ),
        forall|w: World, at: Scope| #[trigger] worth(w, both[1], at, sign_value(true)),
        made_call(raw, operator("multiply"@), both),
        r.val == made,
        r.sign is Some <==> a.reads.signs && !is_whole(made.ty),
        forall|q: Asked, w: World, at: Scope, v: Value, below: bool|
            #![trigger worth(w, made.term, at, v), may_be_signed(q, made.ty), sign_value(below)]
            a.fits(q, w, at) && worth(w, made.term, at, v) && worth(w, raw, at, sign_value(below))
                ==> (r.sign matches Some(s) ==> worth(
                w,
                s,
                at,
                sign_value(
                    if may_be_signed(q, made.ty) {
                        below
                    } else {
                        under_zero(q, v)
                    },
                ),
            )),
    ensures
        grew(
            a,
            b,
            reads(of),
            runs_of(of, a.reads.places),
            comes_to(of, r.val.term, r.sign, a.reads.places),
        ),
        typed(a, of, r.val.ty, r.sign is Some),
        alone(a, of, r.val.term, r.sign),
{
    let places = a.reads.places;
    lemma_turned_meaning(arbitrary(), of, x, Seq::empty(), places);
    assert forall|q: Asked, w: World, here: Scope, p: Seq<Value>|
        #![trigger comes_to(x, inner.val.term, inner.sign, places)(q, w, here, p)]
        a.fits(q, w, here) && comes_to(x, inner.val.term, inner.sign, places)(
            q,
            w,
            here,
            p,
        ) implies comes_to(of, r.val.term, r.sign, places)(q, w, here, p) by {
        lemma_turned_meaning(q, of, x, p, places);
        lemma_turned_values(
            q,
            w,
            here,
            of,
            x,
            p,
            a.reads.signs,
            inner,
            given,
            term,
            both,
            raw,
            made,
            r,
        );
    }
    assert forall|q: Asked, p: Seq<Value>|
        #![trigger runs_of(of, places)(q, p)]
        runs_of(of, places)(q, p) implies runs_of(x, places)(q, p) by {
        lemma_turned_meaning(q, of, x, p, places);
    }
    lemma_grew_so(
        a,
        b,
        reads(x),
        runs_of(x, places),
        comes_to(x, inner.val.term, inner.sign, places),
        runs_of(of, places),
        comes_to(of, r.val.term, r.sign, places),
    );
    assert forall|q: Asked, w: World, at: Scope|
        #![trigger a.fits(q, w, at)]
        a.fits(q, w, at) implies r.val.ty == type_in(q, of) && (r.sign is Some) == (a.reads.signs
        && may(q, of)) by {
        lemma_turned_meaning(q, of, x, Seq::empty(), places);
    }
    if a.reads.script is None && !names_a_field(of) {
        assert forall|q: Asked, w: World, at: Scope|
            #![trigger a.fits(q, w, at)]
            a.fits(q, w, at) implies worth(w, r.val.term, at, worked(q, of, Seq::empty())) && (
        r.sign matches Some(s) ==> worth(w, s, at, sign_value(minus(q, of, Seq::empty())))) by {
            let none = Seq::<Value>::empty();
            lemma_turned_meaning(q, of, x, none, places);
            assert(worth(w, inner.val.term, at, worked(q, x, none)));
            lemma_turned_values(
                q,
                w,
                at,
                of,
                x,
                none,
                a.reads.signs,
                inner,
                given,
                term,
                both,
                raw,
                made,
                r,
            );
        }
    }
}

/// What the query does not write as a part that is read is a box.
proof fn lemma_number_unread(a: Lower, of: Expr, term: Term)
    requires
        literal_in(of) is None,
        !(of.says is Signed || of.says is Math || of.says is Call || of.says is Field) || (
        of.says matches Says::Math(_, rest) && too_long(rest@)),
        forall|q: Asked, w: World, at: Scope|
            #![trigger a.fits(q, w, at)]
            a.fits(q, w, at) ==> worth(w, term, at, unread(q, of.at)),
    ensures
        grew(
            a,
            a,
            reads(of),
            runs_of(of, a.reads.places),
            comes_to(of, term, None, a.reads.places),
        ),
        typed(a, of, Ty::Unknown, false),
        alone(a, of, term, None),
{
    let places = a.reads.places;
    assert(reads(of) == Seq::<(Seq<char>, bool)>::empty());
    assert forall|q: Asked, w: World, here: Scope|
        #![trigger a.fits(q, w, here)]
        a.fits(q, w, here) implies comes_to(of, term, None, places)(q, w, here, Seq::empty()) by {
        assert(worked(q, of, Seq::empty()) == unread(q, of.at));
        assert(!stops(q, of, Seq::empty(), places));
    }
    lemma_grew_none(a, a, runs_of(of, places), comes_to(of, term, None, places));
    assert forall|q: Asked, w: World, at: Scope|
        #![trigger a.fits(q, w, at)]
        a.fits(q, w, at) implies type_in(q, of) == Ty::Unknown && !may(q, of) by {}
    if a.reads.script is None && !names_a_field(of) {
        assert forall|q: Asked, w: World, at: Scope|
            #![trigger a.fits(q, w, at)]
            a.fits(q, w, at) implies worth(w, term, at, worked(q, of, Seq::empty())) by {
            assert(comes_to(of, term, None, places)(q, w, at, Seq::empty()));
        }
    }
}

/// A field is what `read` gives.
proof fn lemma_number_field(a: Lower, b: Lower, of: Expr, name: Seq<char>, optional: bool, val: Val)
    requires
        of.says matches Says::Field { name: n, optional: o } && n@ == name && o == optional,
        val.ty == kind(read_as(renamed(a.renamed), name), a.of_ecs()),
        b.goes_on(a),
        b.asking == a.asking,
        b.s == a.s,
        b.merged == a.merged,
        b.reads.signs == a.reads.signs,
        b.reads.places == a.reads.places,
        b.reads.sure == (a.reads.sure || !optional),
        views(b.reads.optional@) == with_field(views(a.reads.optional@), name, optional),
        a.reads.script is None ==> b.reads.script is None,
        a.reads.script is None ==> forall|q: Asked, w: World, at: Scope|
            #![trigger a.fits(q, w, at)]
            a.fits(q, w, at) ==> worth(w, val.term, at, value_of(q, name)),
        a.reads.script matches Some(before) ==> (b.reads.script matches Some(after) && after@
            == before@.push(after@.last()) && chain::columns(after@) == chain::columns(
            before@,
        ).push(column_of(read_as(renamed(a.renamed), name))) && (after@.last() is OrNull
            <==> a.reads.places) && !(after@.last() is SoFar) && forall|
            w: World,
            at: Scope,
            all: Seq<Bound>,
            picks: Seq<Value>,
            here: Scope,
        |
            #![trigger chain::named(w, at, all, picks, here), worth(w, val.term, here, picks[chain::columns(before@).len() as int])]
            all.len() >= after@.len() && all.take(after@.len() as int) == after@ && chain::named(
                w,
                at,
                all,
                picks,
                here,
            ) ==> worth(w, val.term, here, picks[chain::columns(before@).len() as int])),
    ensures
        grew(
            a,
            b,
            reads(of),
            runs_of(of, a.reads.places),
            comes_to(of, val.term, None, a.reads.places),
        ),
        typed(a, of, val.ty, false),
        alone(a, of, val.term, None),
{
    let places = a.reads.places;
    assert(reads(of) == seq![(name, optional)]);
    assert(literal_in(of) is None);
    assert forall|q: Asked, p: Seq<Value>|
        #![trigger runs_of(of, places)(q, p)]
        p.len() == 1 && runs_of(of, places)(q, p) implies places || there(value_of(q, name)) by {
        assert(stops(q, of, p, places) == (!places && !there(value_of(q, name))));
    }
    assert forall|q: Asked, w: World, here: Scope, p: Seq<Value>|
        #![trigger comes_to(of, val.term, None, places)(q, w, here, p)]
        a.fits(q, w, here) && p.len() == 1 && worth(w, val.term, here, p[0]) && (places || there(
            value_of(q, name),
        )) implies comes_to(of, val.term, None, places)(q, w, here, p) by {
        assert(worked(q, of, p) == p[0]);
        assert(stops(q, of, p, places) == (!places && !there(value_of(q, name))));
    }
    lemma_grew_read(
        a,
        b,
        name,
        optional,
        val.term,
        runs_of(of, places),
        comes_to(of, val.term, None, places),
    );
    assert forall|q: Asked, w: World, at: Scope|
        #![trigger a.fits(q, w, at)]
        a.fits(q, w, at) implies val.ty == type_in(q, of) && !may(q, of) by {}
    assert(names_a_field(of));
}

// A run of operators -----------------------------------------------------------
/// What a run has come to after `n` of its operators, given the picks of its
/// operands so far.
#[verifier::opaque]
pub(super) open spec fn run_at(
    q: Asked,
    first: Expr,
    rest: Seq<(Calc, Expr)>,
    n: nat,
    p: Seq<Value>,
) -> Value {
    let k = reads(first).len() as int;
    run_made(
        q,
        worked(q, first, p.take(k)),
        type_in(q, first),
        rest,
        worked_each(q, rest.take(n as int), p.skip(k)),
        n,
    )
}

/// The sign of it.
#[verifier::opaque]
pub(super) open spec fn sign_at(
    q: Asked,
    first: Expr,
    rest: Seq<(Calc, Expr)>,
    n: nat,
    p: Seq<Value>,
) -> bool {
    let k = reads(first).len() as int;
    run_minus(
        q,
        minus(q, first, p.take(k)),
        worked(q, first, p.take(k)),
        may(q, first),
        literal_in(first),
        type_in(q, first),
        rest,
        minus_each(q, rest.take(n as int), p.skip(k)),
        worked_each(q, rest.take(n as int), p.skip(k)),
        may_each(q, rest.take(n as int)),
        n,
    )
}

/// Whether the script runs up to the `n`-th operator: no operand stops it, and
/// what it names on the way has a value.
pub(super) open spec fn run_goes(
    q: Asked,
    first: Expr,
    rest: Seq<(Calc, Expr)>,
    n: nat,
    p: Seq<Value>,
    place: bool,
) -> bool
    decreases n,
{
    if n == 0 || n > rest.len() {
        !stops(q, first, p, place)
    } else {
        let before = (n - 1) as nat;
        let k = reads(first).len() + run_reads(rest.take(before as int)).len();
        &&& run_goes(q, first, rest, before, p.take(k as int), place)
        &&& !stops(q, rest[before as int].1, p.skip(k as int), place)
        &&& named_after(rest.len(), n) ==> !(run_at(q, first, rest, n, p) is Missing)
    }
}

/// The same before what the `n`-th operator gives is named.
pub(super) open spec fn run_before(
    q: Asked,
    first: Expr,
    rest: Seq<(Calc, Expr)>,
    n: nat,
    p: Seq<Value>,
    place: bool,
) -> bool {
    let before = (n - 1) as nat;
    let k = reads(first).len() + run_reads(rest.take(before as int)).len();
    &&& run_goes(q, first, rest, before, p.take(k as int), place)
    &&& !stops(q, rest[before as int].1, p.skip(k as int), place)
}

/// The fields of a run after `n` of its operators.
pub(super) open spec fn run_fields(first: Expr, rest: Seq<(Calc, Expr)>, n: nat) -> Seq<
    (Seq<char>, bool),
> {
    reads(first) + run_reads(rest.take(n as int))
}

pub(super) open spec fn run_runs(
    first: Expr,
    rest: Seq<(Calc, Expr)>,
    n: nat,
    place: bool,
) -> spec_fn(Asked, Seq<Value>) -> bool {
    |q: Asked, p: Seq<Value>| run_goes(q, first, rest, n, p, place)
}

/// What the term of a run and the sign beside it are worth.
pub(super) open spec fn run_comes(
    first: Expr,
    rest: Seq<(Calc, Expr)>,
    n: nat,
    val: Term,
    sign: Option<Term>,
    place: bool,
) -> spec_fn(Asked, World, Scope, Seq<Value>) -> bool {
    |q: Asked, w: World, here: Scope, p: Seq<Value>|
        {
            &&& worth(w, val, here, run_at(q, first, rest, n, p))
            &&& sign matches Some(s) ==> worth(
                w,
                s,
                here,
                sign_value(sign_at(q, first, rest, n, p)),
            )
            &&& run_goes(q, first, rest, n, p, place)
        }
}

/// The same before it is named.
pub(super) open spec fn run_came(
    first: Expr,
    rest: Seq<(Calc, Expr)>,
    n: nat,
    val: Term,
    sign: Option<Term>,
    place: bool,
) -> spec_fn(Asked, World, Scope, Seq<Value>) -> bool {
    |q: Asked, w: World, here: Scope, p: Seq<Value>|
        {
            &&& worth(w, val, here, run_at(q, first, rest, n, p))
            &&& sign matches Some(s) ==> worth(
                w,
                s,
                here,
                sign_value(sign_at(q, first, rest, n, p)),
            )
            &&& run_before(q, first, rest, n, p, place)
        }
}

/// Whether a run carries a sign after `n` of its operators.
#[verifier::opaque]
pub(super) open spec fn run_carries(
    q: Asked,
    first: Expr,
    rest: Seq<(Calc, Expr)>,
    n: nat,
) -> bool {
    run_may(
        q,
        may(q, first),
        literal_in(first),
        type_in(q, first),
        rest,
        may_each(q, rest.take(n as int)),
        n,
    )
}

/// The type of a run and whether it carries a sign, after `n` of its operators.
pub(super) open(super) spec fn run_typed(
    old: Lower,
    first: Expr,
    rest: Seq<(Calc, Expr)>,
    n: nat,
    ty: Ty,
    signed: bool,
) -> bool {
    forall|q: Asked, w: World, at: Scope|
        #![trigger old.fits(q, w, at)]
        old.fits(q, w, at) ==> ty == run_type(type_in(q, first), run_types(q, rest.take(n as int)))
            && signed == (old.reads.signs && run_carries(q, first, rest, n))
}

/// A run outside a script, after `n` of its operators.
pub(super) open(super) spec fn run_alone(
    old: Lower,
    first: Expr,
    rest: Seq<(Calc, Expr)>,
    n: nat,
    val: Term,
    sign: Option<Term>,
) -> bool {
    old.reads.script is None && !names_a_field(first) && !run_names(rest.take(n as int)) ==> forall|
        q: Asked,
        w: World,
        at: Scope,
    |
        #![trigger old.fits(q, w, at)]
        old.fits(q, w, at) ==> worth(w, val, at, run_at(q, first, rest, n, Seq::empty())) && (
        sign matches Some(s) ==> worth(
            w,
            s,
            at,
            sign_value(sign_at(q, first, rest, n, Seq::empty())),
        ))
}

/// What a test takes for below 0 beside a side of an operator that carries no
/// sign.
pub(super) open spec fn under_of(
    number: Number,
    literal: Option<Literal>,
    w: World,
    v: Value,
    carried: bool,
    signs: bool,
) -> bool {
    if signs || number.sign is Some {
        carried
    } else {
        match literal {
            Some(Literal::Int(n)) => n < 0,
            Some(Literal::Real(x, _)) => x.to_bits_spec() > 0x8000_0000_0000_0000u64,
            _ => under(w, v),
        }
    }
}

/// An expression that names no field reads none.
pub(super) proof fn lemma_no_reads(of: Expr)
    requires
        !names_a_field(of),
    ensures
        reads(of) == Seq::<(Seq<char>, bool)>::empty(),
    decreases of,
{
    match of.says {
        Says::Signed { of: x, .. } => lemma_no_reads(*x),
        Says::Math(first, rest) => {
            lemma_no_reads(*first);
            lemma_no_run_reads(rest@);
            assert(reads(*first) + run_reads(rest@) =~= Seq::<(Seq<char>, bool)>::empty());
        },
        Says::Call { args, .. } => lemma_no_all_reads(args@),
        _ => {},
    }
}

pub(super) proof fn lemma_no_run_reads(of: Seq<(Calc, Expr)>)
    requires
        !run_names(of),
    ensures
        run_reads(of) == Seq::<(Seq<char>, bool)>::empty(),
    decreases of,
{
    if of.len() > 0 {
        lemma_no_run_reads(of.drop_last());
        lemma_no_reads(of.last().1);
        assert(run_reads(of.drop_last()) + reads(of.last().1) =~= Seq::<
            (Seq<char>, bool),
        >::empty());
    }
}

pub(super) proof fn lemma_no_all_reads(of: Seq<Expr>)
    requires
        !some_names(of),
    ensures
        all_reads(of) == Seq::<(Seq<char>, bool)>::empty(),
    decreases of,
{
    if of.len() > 0 {
        lemma_no_all_reads(of.drop_last());
        lemma_no_reads(of.last());
        assert(all_reads(of.drop_last()) + reads(of.last()) =~= Seq::<(Seq<char>, bool)>::empty());
    }
}

/// Before its first operator a run is its first operand.
proof fn lemma_run_zero(q: Asked, first: Expr, rest: Seq<(Calc, Expr)>, p: Seq<Value>)
    ensures
        run_at(q, first, rest, 0, p) == worked(q, first, p.take(reads(first).len() as int)),
        sign_at(q, first, rest, 0, p) == minus(q, first, p.take(reads(first).len() as int)),
        run_carries(q, first, rest, 0) == may(q, first),
{
    reveal(run_at);
    reveal(sign_at);
    reveal(run_carries);
}

/// What one operand more adds to the lists of a run.
proof fn lemma_each_more(q: Asked, rest: Seq<(Calc, Expr)>, n: int, p: Seq<Value>)
    requires
        0 <= n < rest.len(),
    ensures
        ({
            let k = run_reads(rest.take(n)).len() as int;
            let next = rest[n].1;
            &&& run_reads(rest.take(n + 1)) == run_reads(rest.take(n)) + reads(next)
            &&& worked_each(q, rest.take(n + 1), p) == worked_each(q, rest.take(n), p.take(k)).push(
                worked(q, next, p.skip(k)),
            )
            &&& minus_each(q, rest.take(n + 1), p) == minus_each(q, rest.take(n), p.take(k)).push(
                minus(q, next, p.skip(k)),
            )
            &&& may_each(q, rest.take(n + 1)) == may_each(q, rest.take(n)).push(may(q, next))
            &&& run_types(q, rest.take(n + 1)) == run_types(q, rest.take(n)).push(type_in(q, next))
            &&& run_names(rest.take(n + 1)) == (run_names(rest.take(n)) || names_a_field(next))
            &&& forall|place: bool| #[trigger]
                some_operand_stops(q, rest.take(n + 1), p, place) == (some_operand_stops(
                    q,
                    rest.take(n),
                    p.take(k),
                    place,
                ) || stops(q, next, p.skip(k), place))
        }),
{
    assert(rest.take(n + 1).drop_last() =~= rest.take(n));
    assert(rest.take(n + 1).last() == rest[n]);
}

/// The lists of a run are as long as it.
proof fn lemma_run_lens(q: Asked, of: Seq<(Calc, Expr)>, p: Seq<Value>)
    ensures
        worked_each(q, of, p).len() == of.len(),
        minus_each(q, of, p).len() == of.len(),
        may_each(q, of).len() == of.len(),
        run_types(q, of).len() == of.len(),
    decreases of.len(),
{
    if of.len() > 0 {
        let k = run_reads(of.drop_last()).len() as int;
        lemma_run_lens(q, of.drop_last(), p.take(k));
        lemma_run_lens(q, of.drop_last(), p);
    }
}

/// What a run carries does not hang on the operands after it.
proof fn lemma_may_prefix(
    q: Asked,
    first: bool,
    literal: Option<Written>,
    ty: Ty,
    rest: Seq<(Calc, Expr)>,
    each: Seq<bool>,
    more: bool,
    n: nat,
)
    requires
        n <= each.len(),
    ensures
        run_may(q, first, literal, ty, rest, each.push(more), n) == run_may(
            q,
            first,
            literal,
            ty,
            rest,
            each,
            n,
        ),
    decreases n,
{
    if n > 0 && n <= rest.len() {
        lemma_may_prefix(q, first, literal, ty, rest, each, more, (n - 1) as nat);
        assert(each.push(more)[n - 1] == each[n - 1]);
    }
}

/// Nor does its sign.
proof fn lemma_minus_prefix(
    q: Asked,
    first: bool,
    value: Value,
    carried: bool,
    literal: Option<Written>,
    ty: Ty,
    rest: Seq<(Calc, Expr)>,
    signs: Seq<bool>,
    values: Seq<Value>,
    carries: Seq<bool>,
    sign: bool,
    more: Value,
    one_more: bool,
    n: nat,
)
    requires
        n <= signs.len(),
        n <= values.len(),
        n <= carries.len(),
    ensures
        run_minus(
            q,
            first,
            value,
            carried,
            literal,
            ty,
            rest,
            signs.push(sign),
            values.push(more),
            carries.push(one_more),
            n,
        ) == run_minus(q, first, value, carried, literal, ty, rest, signs, values, carries, n),
    decreases n,
{
    if n > 0 && n <= rest.len() {
        let before = (n - 1) as nat;
        lemma_minus_prefix(
            q,
            first,
            value,
            carried,
            literal,
            ty,
            rest,
            signs,
            values,
            carries,
            sign,
            more,
            one_more,
            before,
        );
        assert(signs.push(sign)[before as int] == signs[before as int]);
        assert(carries.push(one_more)[before as int] == carries[before as int]);
        lemma_may_prefix(q, carried, literal, ty, rest, carries, one_more, before);
        assert(values.push(more).take(values.len() as int) =~= values);
        lemma_run_prefix(q, value, ty, rest, values, values.push(more), n);
    }
}

/// What one operand more adds to the lists of a run, from the picks of them all.
proof fn lemma_run_picks_more(q: Asked, first: Expr, rest: Seq<(Calc, Expr)>, n: nat, p: Seq<Value>)
    requires
        n < rest.len(),
        p.len() == run_fields(first, rest, n).len() + reads(rest[n as int].1).len(),
    ensures
        ({
            let k = reads(first).len() as int;
            let fields = run_fields(first, rest, n).len() as int;
            let (one, two) = (p.take(fields), p.skip(fields));
            let next = rest[n as int].1;
            let all = rest.take(n + 1 as int);
            let so_far = rest.take(n as int);
            &&& p.take(k) == one.take(k)
            &&& worked_each(q, all, p.skip(k)) == worked_each(q, so_far, one.skip(k)).push(
                worked(q, next, two),
            )
            &&& minus_each(q, all, p.skip(k)) == minus_each(q, so_far, one.skip(k)).push(
                minus(q, next, two),
            )
            &&& may_each(q, all) == may_each(q, so_far).push(may(q, next))
            &&& worked_each(q, so_far, one.skip(k)).len() == n
            &&& minus_each(q, so_far, one.skip(k)).len() == n
            &&& may_each(q, so_far).len() == n
        }),
{
    hide(run_reads);
    let k = reads(first).len() as int;
    let kn = run_reads(rest.take(n as int)).len() as int;
    let fields = run_fields(first, rest, n).len() as int;
    assert(fields == k + kn);
    let (one, two) = (p.take(fields), p.skip(fields));
    let inner = p.skip(k);
    assert(one.take(k) =~= p.take(k));
    assert(one.skip(k) =~= inner.take(kn));
    assert(two =~= inner.skip(kn));
    lemma_each_more(q, rest, n as int, inner);
    lemma_run_lens(q, rest.take(n as int), inner.take(kn));
}

/// What a run has come to one operator later.
proof fn lemma_run_made_more(q: Asked, first: Expr, rest: Seq<(Calc, Expr)>, n: nat, p: Seq<Value>)
    requires
        n < rest.len(),
        p.len() == run_fields(first, rest, n).len() + reads(rest[n as int].1).len(),
    ensures
        ({
            let fields = run_fields(first, rest, n).len() as int;
            let next = rest[n as int].1;
            run_at(q, first, rest, n + 1, p) == combined(
                q,
                rest[n as int].0,
                run_at(q, first, rest, n, p.take(fields)),
                worked(q, next, p.skip(fields)),
                run_type(type_in(q, first), run_types(q, rest.take(n as int))),
                type_in(q, next),
                next,
            )
        }),
{
    reveal(run_at);
    let k = reads(first).len() as int;
    let fields = run_fields(first, rest, n).len() as int;
    let (one, two) = (p.take(fields), p.skip(fields));
    lemma_run_picks_more(q, first, rest, n, p);
    let start = worked(q, first, p.take(k));
    let ty = type_in(q, first);
    let values = worked_each(q, rest.take(n as int), one.skip(k));
    let more = values.push(worked(q, rest[n as int].1, two));
    assert(more.take(values.len() as int) =~= values);
    lemma_run_prefix(q, start, ty, rest, values, more, n);
    assert(more[n as int] == worked(q, rest[n as int].1, two));
}

/// The sign of a run one operator later.
proof fn lemma_run_sign_more(q: Asked, first: Expr, rest: Seq<(Calc, Expr)>, n: nat, p: Seq<Value>)
    requires
        n < rest.len(),
        p.len() == run_fields(first, rest, n).len() + reads(rest[n as int].1).len(),
    ensures
        ({
            let fields = run_fields(first, rest, n).len() as int;
            let next = rest[n as int].1;
            let op = rest[n as int].0;
            sign_at(q, first, rest, n + 1, p) == minus_after(
                q,
                op,
                sign_at(q, first, rest, n, p.take(fields)),
                minus(q, next, p.skip(fields)),
                may_write(
                    op,
                    run_carries(q, first, rest, n),
                    may(q, next),
                    if n == 0 {
                        literal_in(first)
                    } else {
                        None
                    },
                    literal_in(next),
                ),
                run_type(type_in(q, first), run_types(q, rest.take(n + 1 as int))),
                run_at(q, first, rest, n + 1, p),
            )
        }),
{
    reveal(run_at);
    reveal(sign_at);
    reveal(run_carries);
    let k = reads(first).len() as int;
    let fields = run_fields(first, rest, n).len() as int;
    let (one, two) = (p.take(fields), p.skip(fields));
    let next = rest[n as int].1;
    lemma_run_picks_more(q, first, rest, n, p);
    let start = worked(q, first, p.take(k));
    let ty = type_in(q, first);
    let values = worked_each(q, rest.take(n as int), one.skip(k));
    let signs = minus_each(q, rest.take(n as int), one.skip(k));
    let carries = may_each(q, rest.take(n as int));
    lemma_may_prefix(q, may(q, first), literal_in(first), ty, rest, carries, may(q, next), n);
    lemma_minus_prefix(
        q,
        minus(q, first, p.take(k)),
        start,
        may(q, first),
        literal_in(first),
        ty,
        rest,
        signs,
        values,
        carries,
        minus(q, next, two),
        worked(q, next, two),
        may(q, next),
        n,
    );
    assert(signs.push(minus(q, next, two))[n as int] == minus(q, next, two));
    assert(carries.push(may(q, next))[n as int] == may(q, next));
}

/// One operator more, as the meaning has it.
proof fn lemma_run_one_more(q: Asked, first: Expr, rest: Seq<(Calc, Expr)>, n: nat, p: Seq<Value>)
    requires
        n < rest.len(),
        p.len() == run_fields(first, rest, n).len() + reads(rest[n as int].1).len(),
    ensures
        ({
            let fields = run_fields(first, rest, n).len() as int;
            let (one, two) = (p.take(fields), p.skip(fields));
            let next = rest[n as int].1;
            let op = rest[n as int].0;
            let ty = run_type(type_in(q, first), run_types(q, rest.take(n + 1 as int)));
            &&& run_at(q, first, rest, n + 1, p) == combined(
                q,
                op,
                run_at(q, first, rest, n, one),
                worked(q, next, two),
                run_type(type_in(q, first), run_types(q, rest.take(n as int))),
                type_in(q, next),
                next,
            )
            &&& sign_at(q, first, rest, n + 1, p) == minus_after(
                q,
                op,
                sign_at(q, first, rest, n, one),
                minus(q, next, two),
                may_write(
                    op,
                    run_carries(q, first, rest, n),
                    may(q, next),
                    if n == 0 {
                        literal_in(first)
                    } else {
                        None
                    },
                    literal_in(next),
                ),
                ty,
                run_at(q, first, rest, n + 1, p),
            )
            &&& run_carries(q, first, rest, n + 1) == may_after(
                op,
                run_carries(q, first, rest, n),
                may(q, next),
                if n == 0 {
                    literal_in(first)
                } else {
                    None
                },
                literal_in(next),
                ty,
            )
            &&& ty == numeric(
                run_type(type_in(q, first), run_types(q, rest.take(n as int))),
                type_in(q, next),
            )
        }),
{
    lemma_run_typed_more(q, first, rest, n);
    lemma_run_made_more(q, first, rest, n, p);
    lemma_run_sign_more(q, first, rest, n, p);
}

/// The type of a run and whether it carries a sign, one operator later.
proof fn lemma_run_typed_more(q: Asked, first: Expr, rest: Seq<(Calc, Expr)>, n: nat)
    requires
        n < rest.len(),
    ensures
        ({
            let next = rest[n as int].1;
            let ty = run_type(type_in(q, first), run_types(q, rest.take(n + 1 as int)));
            &&& run_carries(q, first, rest, n + 1) == may_after(
                rest[n as int].0,
                run_carries(q, first, rest, n),
                may(q, next),
                if n == 0 {
                    literal_in(first)
                } else {
                    None
                },
                literal_in(next),
                ty,
            )
            &&& ty == numeric(
                run_type(type_in(q, first), run_types(q, rest.take(n as int))),
                type_in(q, next),
            )
        }),
{
    reveal(run_carries);
    let next = rest[n as int].1;
    let ty = type_in(q, first);
    let carries = may_each(q, rest.take(n as int));
    lemma_each_more(q, rest, n as int, Seq::empty());
    lemma_run_lens(q, rest.take(n as int), Seq::empty());
    lemma_may_prefix(q, may(q, first), literal_in(first), ty, rest, carries, may(q, next), n);
    assert(carries.push(may(q, next))[n as int] == may(q, next));
    assert(run_types(q, rest.take(n + 1 as int)).drop_last() =~= run_types(q, rest.take(n as int)));
}

/// Whether everything a run names on the way has a value.
#[verifier::opaque]
spec fn run_named(
    q: Asked,
    start: Value,
    ty: Ty,
    rest: Seq<(Calc, Expr)>,
    values: Seq<Value>,
    n: nat,
) -> bool {
    forall|m: nat|
        0 < m <= n && named_after(rest.len(), m) ==> !(#[trigger] run_made(
            q,
            start,
            ty,
            rest,
            values,
            m,
        ) is Missing)
}

/// One operator more names what it gives.
proof fn lemma_named_more(
    q: Asked,
    start: Value,
    ty: Ty,
    rest: Seq<(Calc, Expr)>,
    values: Seq<Value>,
    last: Value,
    n: nat,
)
    requires
        0 < n <= rest.len(),
        values.len() == n - 1,
    ensures
        run_named(q, start, ty, rest, values.push(last), n) == (run_named(
            q,
            start,
            ty,
            rest,
            values,
            (n - 1) as nat,
        ) && (named_after(rest.len(), n) ==> !(run_made(
            q,
            start,
            ty,
            rest,
            values.push(last),
            n,
        ) is Missing))),
{
    hide(combined);
    hide(type_in);
    hide(run_types);
    reveal(run_named);
    let more = values.push(last);
    let before = (n - 1) as nat;
    assert(more.take(values.len() as int) =~= values);
    assert forall|m: nat| m <= before implies #[trigger] run_made(q, start, ty, rest, more, m)
        == run_made(q, start, ty, rest, values, m) by {
        lemma_run_prefix(q, start, ty, rest, values, more, m);
    }
    if run_named(q, start, ty, rest, more, n) {
        assert forall|m: nat| 0 < m <= before && named_after(rest.len(), m) implies !(
        #[trigger] run_made(q, start, ty, rest, values, m) is Missing) by {
            assert(run_made(q, start, ty, rest, more, m) == run_made(
                q,
                start,
                ty,
                rest,
                values,
                m,
            ));
        }
    }
    if run_named(q, start, ty, rest, values, before) && (named_after(rest.len(), n) ==> !(run_made(
        q,
        start,
        ty,
        rest,
        more,
        n,
    ) is Missing)) {
        assert forall|m: nat| 0 < m <= n && named_after(rest.len(), m) implies !(
        #[trigger] run_made(q, start, ty, rest, more, m) is Missing) by {
            if m <= before {
                assert(run_made(q, start, ty, rest, more, m) == run_made(
                    q,
                    start,
                    ty,
                    rest,
                    values,
                    m,
                ));
            }
        }
    }
}

/// What is named, said of each.
proof fn lemma_goes_so_is(
    q: Asked,
    first: Expr,
    rest: Seq<(Calc, Expr)>,
    n: nat,
    p: Seq<Value>,
    place: bool,
)
    ensures
        ({
            let k = reads(first).len() as int;
            goes_so(q, first, rest, n, p, place) == (!stops(q, first, p.take(k), place)
                && !some_operand_stops(q, rest.take(n as int), p.skip(k), place) && forall|m: nat|
                0 < m <= n && named_after(rest.len(), m) ==> !(#[trigger] run_made(
                    q,
                    worked(q, first, p.take(k)),
                    type_in(q, first),
                    rest,
                    worked_each(q, rest.take(n as int), p.skip(k)),
                    m,
                ) is Missing))
        }),
{
    reveal(run_named);
}

/// A run runs where no operand stops it and what it names has a value.
proof fn lemma_run_goes(
    q: Asked,
    first: Expr,
    rest: Seq<(Calc, Expr)>,
    n: nat,
    p: Seq<Value>,
    place: bool,
)
    requires
        n <= rest.len(),
        p.len() == run_fields(first, rest, n).len(),
    ensures
        ({
            let k = reads(first).len() as int;
            let values = worked_each(q, rest.take(n as int), p.skip(k));
            run_goes(q, first, rest, n, p, place) == (!stops(q, first, p.take(k), place)
                && !some_operand_stops(q, rest.take(n as int), p.skip(k), place) && forall|m: nat|
                0 < m <= n && named_after(rest.len(), m) ==> !(#[trigger] run_made(
                    q,
                    worked(q, first, p.take(k)),
                    type_in(q, first),
                    rest,
                    values,
                    m,
                ) is Missing))
        }),
{
    hide(run_goes);
    hide(goes_so);
    lemma_run_goes_named(q, first, rest, n, p, place);
    lemma_goes_so_is(q, first, rest, n, p, place);
}

/// What a run has come to is what its operators make of the values so far.
proof fn lemma_run_at_made(q: Asked, first: Expr, rest: Seq<(Calc, Expr)>, n: nat, p: Seq<Value>)
    ensures
        ({
            let k = reads(first).len() as int;
            run_at(q, first, rest, n, p) == run_made(
                q,
                worked(q, first, p.take(k)),
                type_in(q, first),
                rest,
                worked_each(q, rest.take(n as int), p.skip(k)),
                n,
            )
        }),
{
    reveal(run_at);
}

/// Whether a run goes, what is named said in one word.
spec fn goes_so(
    q: Asked,
    first: Expr,
    rest: Seq<(Calc, Expr)>,
    n: nat,
    p: Seq<Value>,
    place: bool,
) -> bool {
    let k = reads(first).len() as int;
    &&& !stops(q, first, p.take(k), place)
    &&& !some_operand_stops(q, rest.take(n as int), p.skip(k), place)
    &&& run_named(
        q,
        worked(q, first, p.take(k)),
        type_in(q, first),
        rest,
        worked_each(q, rest.take(n as int), p.skip(k)),
        n,
    )
}

/// A run before its first operator goes where its first operand does.
proof fn lemma_goes_zero(q: Asked, first: Expr, rest: Seq<(Calc, Expr)>, p: Seq<Value>, place: bool)
    requires
        p.len() == run_fields(first, rest, 0).len(),
    ensures
        run_goes(q, first, rest, 0, p, place) == goes_so(q, first, rest, 0, p, place),
{
    hide(worked);
    hide(stops);
    hide(type_in);
    hide(reads);
    let k = reads(first).len() as int;
    assert(rest.take(0) =~= Seq::<(Calc, Expr)>::empty());
    assert(run_reads(rest.take(0)).len() == 0);
    assert(p.take(k) =~= p);
    assert(!some_operand_stops(q, rest.take(0), p.skip(k), place));
    assert(run_named(
        q,
        worked(q, first, p),
        type_in(q, first),
        rest,
        worked_each(q, rest.take(0), p.skip(k)),
        0,
    )) by {
        reveal(run_named);
    }
}

/// The picks of a run one operator later are those so far and then those of
/// the next operand.
proof fn lemma_picks_split(first: Expr, rest: Seq<(Calc, Expr)>, before: nat, p: Seq<Value>)
    requires
        before < rest.len(),
        p.len() == run_fields(first, rest, before + 1).len(),
    ensures
        ({
            let k = reads(first).len() as int;
            let kn = run_reads(rest.take(before as int)).len() as int;
            let fields = run_fields(first, rest, before).len() as int;
            let one = p.take(fields);
            &&& fields == k + kn
            &&& 0 <= k <= fields <= p.len()
            &&& one.take(k) == p.take(k)
            &&& one.skip(k) == p.skip(k).take(kn)
            &&& p.skip(fields) == p.skip(k).skip(kn)
        }),
{
    let k = reads(first).len() as int;
    let kn = run_reads(rest.take(before as int)).len() as int;
    assert(rest.take(before + 1 as int).drop_last() =~= rest.take(before as int));
    assert(rest.take(before + 1 as int).last() == rest[before as int]);
    let one = p.take(k + kn);
    assert(one.take(k) =~= p.take(k));
    assert(one.skip(k) =~= p.skip(k).take(kn));
    assert(p.skip(k + kn) =~= p.skip(k).skip(kn));
}

/// The operands of a run one operator later stop it where those so far do, or
/// the next one does.
proof fn lemma_goes_stops(
    q: Asked,
    first: Expr,
    rest: Seq<(Calc, Expr)>,
    before: nat,
    p: Seq<Value>,
    place: bool,
)
    requires
        before < rest.len(),
        p.len() == run_fields(first, rest, before + 1).len(),
    ensures
        ({
            let k = reads(first).len() as int;
            let fields = run_fields(first, rest, before).len() as int;
            let one = p.take(fields);
            &&& one.take(k) == p.take(k)
            &&& some_operand_stops(q, rest.take(before + 1 as int), p.skip(k), place) == (
            some_operand_stops(q, rest.take(before as int), one.skip(k), place) || stops(
                q,
                rest[before as int].1,
                p.skip(fields),
                place,
            ))
        }),
{
    lemma_picks_split(first, rest, before, p);
    lemma_each_more(q, rest, before as int, p.skip(reads(first).len() as int));
}

/// And they name what those so far do, and what the next operator gives.
proof fn lemma_goes_names(
    q: Asked,
    first: Expr,
    rest: Seq<(Calc, Expr)>,
    before: nat,
    p: Seq<Value>,
)
    requires
        before < rest.len(),
        p.len() == run_fields(first, rest, before + 1).len(),
    ensures
        ({
            let k = reads(first).len() as int;
            let one = p.take(run_fields(first, rest, before).len() as int);
            run_named(
                q,
                worked(q, first, p.take(k)),
                type_in(q, first),
                rest,
                worked_each(q, rest.take(before + 1 as int), p.skip(k)),
                before + 1,
            ) == (run_named(
                q,
                worked(q, first, p.take(k)),
                type_in(q, first),
                rest,
                worked_each(q, rest.take(before as int), one.skip(k)),
                before,
            ) && (named_after(rest.len(), before + 1) ==> !(run_at(
                q,
                first,
                rest,
                before + 1,
                p,
            ) is Missing)))
        }),
{
    let n = before + 1;
    let k = reads(first).len() as int;
    let kn = run_reads(rest.take(before as int)).len() as int;
    let inner = p.skip(k);
    lemma_picks_split(first, rest, before, p);
    lemma_each_more(q, rest, before as int, inner);
    lemma_run_lens(q, rest.take(before as int), inner.take(kn));
    let start = worked(q, first, p.take(k));
    let ty = type_in(q, first);
    let values = worked_each(q, rest.take(before as int), inner.take(kn));
    let last = worked(q, rest[before as int].1, inner.skip(kn));
    lemma_named_more(q, start, ty, rest, values, last, n);
    lemma_run_at_made(q, first, rest, n, p);
}

/// And one operator later.
proof fn lemma_goes_step(
    q: Asked,
    first: Expr,
    rest: Seq<(Calc, Expr)>,
    before: nat,
    p: Seq<Value>,
    place: bool,
)
    requires
        before < rest.len(),
        p.len() == run_fields(first, rest, before + 1).len(),
        ({
            let one = p.take(run_fields(first, rest, before).len() as int);
            run_goes(q, first, rest, before, one, place) == goes_so(
                q,
                first,
                rest,
                before,
                one,
                place,
            )
        }),
    ensures
        run_goes(q, first, rest, before + 1, p, place) == goes_so(
            q,
            first,
            rest,
            before + 1,
            p,
            place,
        ),
{
    lemma_goes_stops(q, first, rest, before, p, place);
    lemma_goes_names(q, first, rest, before, p);
}

/// The same after any number of operators.
proof fn lemma_run_goes_named(
    q: Asked,
    first: Expr,
    rest: Seq<(Calc, Expr)>,
    n: nat,
    p: Seq<Value>,
    place: bool,
)
    requires
        n <= rest.len(),
        p.len() == run_fields(first, rest, n).len(),
    ensures
        run_goes(q, first, rest, n, p, place) == goes_so(q, first, rest, n, p, place),
    decreases n,
{
    hide(run_goes);
    hide(goes_so);
    if n == 0 {
        lemma_goes_zero(q, first, rest, p, place);
    } else {
        let before = (n - 1) as nat;
        let one = p.take(run_fields(first, rest, before).len() as int);
        assert(run_fields(first, rest, before).len() <= p.len()) by {
            lemma_each_more(q, rest, before as int, p);
        }
        lemma_run_goes_named(q, first, rest, before, one, place);
        lemma_goes_step(q, first, rest, before, p, place);
    }
}

/// What the meaning says of a run that is read.
proof fn lemma_run_meaning(
    q: Asked,
    of: Expr,
    first: Expr,
    rest: Seq<(Calc, Expr)>,
    p: Seq<Value>,
    place: bool,
)
    requires
        of.says matches Says::Math(one, all) && *one == first && all@ == rest,
        !too_long(rest),
        literal_in(of) is None,
    ensures
        reads(of) == run_fields(first, rest, rest.len()),
        names_a_field(of) == (names_a_field(first) || run_names(rest)),
        type_in(q, of) == run_type(type_in(q, first), run_types(q, rest.take(rest.len() as int))),
        may(q, of) == run_carries(q, first, rest, rest.len()),
        p.len() == reads(of).len() ==> {
            &&& worked(q, of, p) == run_at(q, first, rest, rest.len(), p)
            &&& minus(q, of, p) == sign_at(q, first, rest, rest.len(), p)
            &&& stops(q, of, p, place) == !run_goes(q, first, rest, rest.len(), p, place)
        },
{
    reveal(run_at);
    reveal(sign_at);
    reveal(run_carries);
    assert(rest.take(rest.len() as int) =~= rest);
    if p.len() == reads(of).len() {
        lemma_run_goes(q, first, rest, rest.len(), p, place);
    }
}

/// One side of an operator is what `sides` asks of it.
proof fn lemma_side(
    q: Asked,
    w: World,
    at: Scope,
    number: Number,
    literal: Option<Literal>,
    of: Expr,
    v: Value,
    carried: bool,
    signs: bool,
    carries: bool,
)
    requires
        q.env == w.env,
        q.own == w.module.tokenizers,
        plainly(number.val.term.formal()),
        worth(w, number.val.term, at, v),
        (number.sign is Some) == (signs && carries),
        number.sign matches Some(s) ==> worth(w, s, at, sign_value(carried)),
        literal matches Some(l) ==> v == itself(l.means()) && carries == (v == Value::Real(
            0x8000_0000_0000_0000u64,
        )),
        signs && !carries ==> carried == under_zero(q, v),
    ensures
        number.side(w, at, literal, v, under_of(number, literal, w, v, carried, signs)),
        signs ==> under_of(number, literal, w, v, carried, signs) == carried,
{
    let below = under_of(number, literal, w, v, carried, signs);
    if number.sign is None {
        lemma_under_is(q, w, v);
        if let Some(l) = literal {
            match l {
                Literal::Int(n) => {
                    assert(v == Value::Int(n as int));
                    lemma_under_number(q, v);
                },
                Literal::Real(x, _) => {
                    let bits = x.to_bits_spec();
                    assert(v == Value::Real(bits));
                    if bits != 0x8000_0000_0000_0000u64 {
                        lemma_under_number(q, v);
                    }
                },
                _ => {},
            }
        }
    }
}

/// An operator that writes no sign leaves it to the value.
proof fn lemma_after_unsigned(
    q: Asked,
    op: Calc,
    a: bool,
    b: bool,
    one: bool,
    two: bool,
    left: Option<Written>,
    right: Option<Written>,
    ty: Ty,
    value: Value,
)
    requires
        !may_after(op, one, two, left, right, ty),
    ensures
        minus_after(q, op, a, b, may_write(op, one, two, left, right), ty, value) == under_zero(
            q,
            value,
        ),
{
    hide(may_write);
    hide(under_zero);
}

/// Where a run carries no sign, its value says whether it is below 0.
proof fn lemma_run_unsigned(q: Asked, first: Expr, rest: Seq<(Calc, Expr)>, n: nat, p: Seq<Value>)
    requires
        n <= rest.len(),
        !run_carries(q, first, rest, n),
        p.len() == run_fields(first, rest, n).len(),
    ensures
        sign_at(q, first, rest, n, p) == under_zero(q, run_at(q, first, rest, n, p)),
{
    if n == 0 {
        lemma_run_unsigned_first(q, first, rest, p);
    } else {
        lemma_run_unsigned_later(q, first, rest, n, p);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_run_unsigned_later(
    q: Asked,
    first: Expr,
    rest: Seq<(Calc, Expr)>,
    n: nat,
    p: Seq<Value>,
)
    requires
        0 < n <= rest.len(),
        !run_carries(q, first, rest, n),
        p.len() == run_fields(first, rest, n).len(),
    ensures
        sign_at(q, first, rest, n, p) == under_zero(q, run_at(q, first, rest, n, p)),
{
    let before = (n - 1) as nat;
    lemma_each_more(q, rest, before as int, Seq::empty());
    assert(run_fields(first, rest, n) =~= run_fields(first, rest, before) + reads(
        rest[before as int].1,
    ));
    lemma_run_typed_more(q, first, rest, before);
    lemma_run_sign_more(q, first, rest, before, p);
    let fields = run_fields(first, rest, before).len() as int;
    lemma_after_unsigned(
        q,
        rest[before as int].0,
        sign_at(q, first, rest, before, p.take(fields)),
        minus(q, rest[before as int].1, p.skip(fields)),
        run_carries(q, first, rest, before),
        may(q, rest[before as int].1),
        if before == 0 {
            literal_in(first)
        } else {
            None
        },
        literal_in(rest[before as int].1),
        run_type(type_in(q, first), run_types(q, rest.take(n as int))),
        run_at(q, first, rest, n, p),
    );
}

proof fn lemma_run_unsigned_first(q: Asked, first: Expr, rest: Seq<(Calc, Expr)>, p: Seq<Value>)
    requires
        !run_carries(q, first, rest, 0),
        p.len() == run_fields(first, rest, 0).len(),
    ensures
        sign_at(q, first, rest, 0, p) == under_zero(q, run_at(q, first, rest, 0, p)),
{
    let k = reads(first).len() as int;
    assert(run_reads(rest.take(0)).len() == 0) by {
        reveal(run_reads);
    }
    assert(p.take(k) =~= p);
    lemma_run_zero(q, first, rest, p);
    lemma_unsigned(q, first, p);
}

/// What holds of an operand where it is read holds of it where the run began.
proof fn lemma_said_before(a: Lower, b: Lower, of: Expr, val: Term, sign: Option<Term>, ty: Ty)
    requires
        b.goes_on(a),
        b.reads.signs == a.reads.signs,
        b.reads.script is None <==> a.reads.script is None,
        typed(b, of, ty, sign is Some),
        alone(b, of, val, sign),
    ensures
        typed(a, of, ty, sign is Some),
        alone(a, of, val, sign),
{
    assert forall|q: Asked, w: World, at: Scope|
        #![trigger a.fits(q, w, at)]
        a.fits(q, w, at) implies ty == type_in(q, of) && (sign is Some) == (a.reads.signs && may(
        q,
        of,
    )) by {
        assert(b.fits(q, w, at));
    }
    if a.reads.script is None {
        if !names_a_field(of) {
            assert forall|q: Asked, w: World, at: Scope|
                #![trigger a.fits(q, w, at)]
                a.fits(q, w, at) implies worth(w, val, at, worked(q, of, Seq::empty())) && (
            sign matches Some(s) ==> worth(w, s, at, sign_value(minus(q, of, Seq::empty())))) by {
                assert(b.fits(q, w, at));
            }
        }
        if let Says::Field { name, .. } = of.says {
            assert forall|q: Asked, w: World, at: Scope|
                #![trigger a.fits(q, w, at)]
                a.fits(q, w, at) implies worth(w, val, at, value_of(q, name@)) by {
                assert(b.fits(q, w, at));
            }
        }
    }
}

/// The type of a run and whether it carries a sign, with one operator more.
proof fn lemma_run_step_typed(
    a: Lower,
    first: Expr,
    rest: Seq<(Calc, Expr)>,
    n: nat,
    left: Number,
    right: Number,
    literals: Seq<Option<Literal>>,
    r: Number,
)
    requires
        n < rest.len(),
        run_typed(a, first, rest, n, left.val.ty, left.sign is Some),
        typed(a, rest[n as int].1, right.val.ty, right.sign is Some),
        literals.len() == 2,
        literals[0] matches Some(l) ==> n == 0 && literal_in(first) == Some(l.means()),
        literals[0] is None ==> n > 0 || literal_in(first) is None,
        written(literals[1]) == literal_in(rest[n as int].1),
        r.val.ty == numeric(left.val.ty, right.val.ty),
        r.sign is Some <==> a.reads.signs && may_after(
            rest[n as int].0,
            left.sign is Some,
            right.sign is Some,
            written(literals[0]),
            written(literals[1]),
            r.val.ty,
        ),
    ensures
        run_typed(a, first, rest, n + 1, r.val.ty, r.sign is Some),
{
    assert forall|q: Asked, w: World, at: Scope|
        #![trigger a.fits(q, w, at)]
        a.fits(q, w, at) implies r.val.ty == run_type(
        type_in(q, first),
        run_types(q, rest.take(n + 1 as int)),
    ) && (r.sign is Some) == (a.reads.signs && run_carries(q, first, rest, (n + 1) as nat)) by {
        lemma_run_typed_more(q, first, rest, n);
    }
}

/// Outside a script, what a run comes to with one operator more.
proof fn lemma_run_step_alone(
    a: Lower,
    first: Expr,
    rest: Seq<(Calc, Expr)>,
    n: nat,
    left: Number,
    right: Number,
    literals: Seq<Option<Literal>>,
    r: Number,
)
    requires
        n < rest.len(),
        plainly(left.val.term.formal()),
        plainly(right.val.term.formal()),
        run_typed(a, first, rest, n, left.val.ty, left.sign is Some),
        typed(a, rest[n as int].1, right.val.ty, right.sign is Some),
        literals.len() == 2,
        literals[0] matches Some(l) ==> n == 0 && literal_in(first) == Some(l.means()),
        literals[0] is None ==> n > 0 || literal_in(first) is None,
        written(literals[1]) == literal_in(rest[n as int].1),
        r.val.ty == numeric(left.val.ty, right.val.ty),
        r.sign is Some <==> a.reads.signs && may_after(
            rest[n as int].0,
            left.sign is Some,
            right.sign is Some,
            written(literals[0]),
            written(literals[1]),
            r.val.ty,
        ),
        operates(a, rest[n as int].0, left, right, literals, r),
        run_alone(a, first, rest, n, left.val.term, left.sign),
        alone(a, rest[n as int].1, right.val.term, right.sign),
    ensures
        run_alone(a, first, rest, n + 1, r.val.term, r.sign),
{
    let next = rest[n as int].1;
    if a.reads.script is None && !names_a_field(first) && !run_names(rest.take(n + 1 as int)) {
        assert forall|q: Asked, w: World, at: Scope|
            #![trigger a.fits(q, w, at)]
            a.fits(q, w, at) implies worth(
            w,
            r.val.term,
            at,
            run_at(q, first, rest, (n + 1) as nat, Seq::empty()),
        ) && (r.sign matches Some(s) ==> worth(
            w,
            s,
            at,
            sign_value(sign_at(q, first, rest, (n + 1) as nat, Seq::empty())),
        )) by {
            let none = Seq::<Value>::empty();
            lemma_each_more(q, rest, n as int, none);
            lemma_no_reads(first);
            lemma_no_reads(next);
            lemma_no_run_reads(rest.take(n as int));
            assert(none.take(0) =~= none);
            assert(none.skip(0) =~= none);
            assert(run_fields(first, rest, n) =~= Seq::<(Seq<char>, bool)>::empty());
            assert(worth(w, left.val.term, at, run_at(q, first, rest, n, none)));
            assert(worth(w, right.val.term, at, worked(q, next, none)));
            lemma_run_step_values(a, first, rest, n, left, right, literals, r, q, w, at, none);
        }
    }
}

/// One operator more of a run, before what it gives is named.
proof fn lemma_run_step(
    a: Lower,
    b: Lower,
    c: Lower,
    first: Expr,
    rest: Seq<(Calc, Expr)>,
    n: nat,
    left: Number,
    right: Number,
    literals: Seq<Option<Literal>>,
    r: Number,
)
    requires
        n < rest.len(),
        grew(
            a,
            b,
            run_fields(first, rest, n),
            run_runs(first, rest, n, a.reads.places),
            run_comes(first, rest, n, left.val.term, left.sign, a.reads.places),
        ),
        grew(
            b,
            c,
            reads(rest[n as int].1),
            runs_of(rest[n as int].1, b.reads.places),
            comes_to(rest[n as int].1, right.val.term, right.sign, b.reads.places),
        ),
        plainly(left.val.term.formal()),
        plainly(right.val.term.formal()),
        run_typed(a, first, rest, n, left.val.ty, left.sign is Some),
        typed(b, rest[n as int].1, right.val.ty, right.sign is Some),
        literals.len() == 2,
        literals[0] matches Some(l) ==> n == 0 && literal_in(first) == Some(l.means()),
        literals[0] is None ==> n > 0 || literal_in(first) is None,
        written(literals[1]) == literal_in(rest[n as int].1),
        r.val.ty == numeric(left.val.ty, right.val.ty),
        r.sign is Some <==> a.reads.signs && may_after(
            rest[n as int].0,
            left.sign is Some,
            right.sign is Some,
            written(literals[0]),
            written(literals[1]),
            r.val.ty,
        ),
        operates(a, rest[n as int].0, left, right, literals, r),
        run_alone(a, first, rest, n, left.val.term, left.sign),
        alone(b, rest[n as int].1, right.val.term, right.sign),
    ensures
        grew(
            a,
            c,
            run_fields(first, rest, n + 1),
            run_runs(first, rest, n + 1, a.reads.places),
            run_came(first, rest, n + 1, r.val.term, r.sign, a.reads.places),
        ),
        run_typed(a, first, rest, n + 1, r.val.ty, r.sign is Some),
        run_alone(a, first, rest, n + 1, r.val.term, r.sign),
{
    let places = a.reads.places;
    let next = rest[n as int].1;
    let fields = run_fields(first, rest, n);
    assert(b.goes_on(a) && b.reads.places == places && b.reads.signs == a.reads.signs && (
    b.reads.script is None <==> a.reads.script is None));
    lemma_said_before(a, b, next, right.val.term, right.sign, right.val.ty);
    lemma_each_more(arbitrary(), rest, n as int, Seq::empty());
    assert(run_fields(first, rest, n + 1) =~= fields + reads(next));
    let runs = run_runs(first, rest, n + 1, places);
    let fact = run_came(first, rest, n + 1, r.val.term, r.sign, places);
    assert forall|q: Asked, p: Seq<Value>|
        #![trigger runs(q, p)]
        p.len() == fields.len() + reads(next).len() && runs(q, p) implies run_runs(
        first,
        rest,
        n,
        places,
    )(q, p.take(fields.len() as int)) && runs_of(next, places)(q, p.skip(fields.len() as int)) by {
        assert(run_goes(q, first, rest, (n + 1) as nat, p, places));
    }
    assert forall|q: Asked, w: World, here: Scope, p: Seq<Value>|
        #![trigger fact(q, w, here, p)]
        a.fits(q, w, here) && p.len() == fields.len() + reads(next).len() && run_comes(
            first,
            rest,
            n,
            left.val.term,
            left.sign,
            places,
        )(q, w, here, p.take(fields.len() as int)) && comes_to(
            next,
            right.val.term,
            right.sign,
            places,
        )(q, w, here, p.skip(fields.len() as int)) implies fact(q, w, here, p) by {
        let one = p.take(fields.len() as int);
        let two = p.skip(fields.len() as int);
        lemma_run_step_at(a, first, rest, n, left, right, literals, r, q, w, here, p);
    }
    lemma_grew_more(
        a,
        b,
        c,
        fields,
        reads(next),
        run_runs(first, rest, n, places),
        run_comes(first, rest, n, left.val.term, left.sign, places),
        runs_of(next, places),
        comes_to(next, right.val.term, right.sign, places),
        runs,
        fact,
    );
    lemma_run_step_typed(a, first, rest, n, left, right, literals, r);
    lemma_run_step_alone(a, first, rest, n, left, right, literals, r);
}

/// What `arithmetic` says of the operator it gives.
pub(super) open(super) spec fn operates(
    a: Lower,
    calc: Calc,
    left: Number,
    right: Number,
    literals: Seq<Option<Literal>>,
    r: Number,
) -> bool {
    forall|q: Asked, w: World, at: Scope, x: Value, y: Value, under_a: bool, under_b: bool, d: Expr|

        #![trigger sides(w, at, left, right, literals, x, y, under_a, under_b), combined(q, calc, x, y, left.val.ty, right.val.ty, d)]
        a.fits(q, w, at) && sides(w, at, left, right, literals, x, y, under_a, under_b)
            && literal_in(d) == written(literals[1]) ==> worth(
            w,
            r.val.term,
            at,
            combined(q, calc, x, y, left.val.ty, right.val.ty, d),
        ) && (r.sign matches Some(s) ==> worth(
            w,
            s,
            at,
            sign_value(
                minus_after(
                    q,
                    calc,
                    under_a,
                    under_b,
                    may_write(
                        calc,
                        left.sign is Some,
                        right.sign is Some,
                        written(literals[0]),
                        written(literals[1]),
                    ),
                    r.val.ty,
                    combined(q, calc, x, y, left.val.ty, right.val.ty, d),
                ),
            ),
        ))
}

/// The term of one operator more, where the two sides are what they say.
proof fn lemma_run_step_values(
    a: Lower,
    first: Expr,
    rest: Seq<(Calc, Expr)>,
    n: nat,
    left: Number,
    right: Number,
    literals: Seq<Option<Literal>>,
    r: Number,
    q: Asked,
    w: World,
    here: Scope,
    p: Seq<Value>,
)
    requires
        n < rest.len(),
        a.fits(q, w, here),
        p.len() == run_fields(first, rest, n).len() + reads(rest[n as int].1).len(),
        worth(
            w,
            left.val.term,
            here,
            run_at(q, first, rest, n, p.take(run_fields(first, rest, n).len() as int)),
        ),
        left.sign matches Some(s) ==> worth(
            w,
            s,
            here,
            sign_value(sign_at(q, first, rest, n, p.take(run_fields(first, rest, n).len() as int))),
        ),
        worth(
            w,
            right.val.term,
            here,
            worked(q, rest[n as int].1, p.skip(run_fields(first, rest, n).len() as int)),
        ),
        right.sign matches Some(s) ==> worth(
            w,
            s,
            here,
            sign_value(minus(q, rest[n as int].1, p.skip(run_fields(first, rest, n).len() as int))),
        ),
        plainly(left.val.term.formal()),
        plainly(right.val.term.formal()),
        run_typed(a, first, rest, n, left.val.ty, left.sign is Some),
        typed(a, rest[n as int].1, right.val.ty, right.sign is Some),
        literals.len() == 2,
        literals[0] matches Some(l) ==> n == 0 && literal_in(first) == Some(l.means()),
        literals[0] is None ==> n > 0 || literal_in(first) is None,
        written(literals[1]) == literal_in(rest[n as int].1),
        r.val.ty == numeric(left.val.ty, right.val.ty),
        r.sign is Some <==> a.reads.signs && may_after(
            rest[n as int].0,
            left.sign is Some,
            right.sign is Some,
            written(literals[0]),
            written(literals[1]),
            r.val.ty,
        ),
        operates(a, rest[n as int].0, left, right, literals, r),
    ensures
        worth(w, r.val.term, here, run_at(q, first, rest, (n + 1) as nat, p)),
        r.sign matches Some(s) ==> worth(
            w,
            s,
            here,
            sign_value(sign_at(q, first, rest, (n + 1) as nat, p)),
        ),
{
    let next = rest[n as int].1;
    let calc = rest[n as int].0;
    let fields = run_fields(first, rest, n).len() as int;
    let (one, two) = (p.take(fields), p.skip(fields));
    let x = run_at(q, first, rest, n, one);
    let y = worked(q, next, two);
    let signs = a.reads.signs;
    let k = reads(first).len() as int;
    lemma_run_one_more(q, first, rest, n, p);
    let carries_left = run_carries(q, first, rest, n);
    let carried_left = sign_at(q, first, rest, n, one);
    let carried_right = minus(q, next, two);
    assert((left.sign is Some) == (signs && carries_left));
    assert((right.sign is Some) == (signs && may(q, next)));
    if signs && !carries_left {
        lemma_run_unsigned(q, first, rest, n, one);
    }
    if signs && !may(q, next) {
        lemma_unsigned(q, next, two);
    }
    if let Some(l) = literals[0] {
        lemma_run_zero(q, first, rest, one);
        assert(x == worked(q, first, one.take(k)));
        assert(x == itself(l.means()));
        assert(may(q, first) == (x == Value::Real(0x8000_0000_0000_0000u64)));
        assert(carries_left == may(q, first));
    }
    if let Some(l) = literals[1] {
        assert(y == itself(l.means()));
        assert(may(q, next) == (y == Value::Real(0x8000_0000_0000_0000u64)));
    }
    lemma_side(q, w, here, left, literals[0], first, x, carried_left, signs, carries_left);
    lemma_side(q, w, here, right, literals[1], next, y, carried_right, signs, may(q, next));
    let under_a = under_of(left, literals[0], w, x, carried_left, signs);
    let under_b = under_of(right, literals[1], w, y, carried_right, signs);
    assert(sides(w, here, left, right, literals, x, y, under_a, under_b));
    let v = combined(q, calc, x, y, left.val.ty, right.val.ty, next);
    assert(worth(w, r.val.term, here, v));
    if r.sign is Some {
        assert(under_a == carried_left);
        assert(under_b == carried_right);
    }
}

/// The same with what the script needs to run.
proof fn lemma_run_step_at(
    a: Lower,
    first: Expr,
    rest: Seq<(Calc, Expr)>,
    n: nat,
    left: Number,
    right: Number,
    literals: Seq<Option<Literal>>,
    r: Number,
    q: Asked,
    w: World,
    here: Scope,
    p: Seq<Value>,
)
    requires
        n < rest.len(),
        a.fits(q, w, here),
        p.len() == run_fields(first, rest, n).len() + reads(rest[n as int].1).len(),
        run_comes(first, rest, n, left.val.term, left.sign, a.reads.places)(
            q,
            w,
            here,
            p.take(run_fields(first, rest, n).len() as int),
        ),
        comes_to(rest[n as int].1, right.val.term, right.sign, a.reads.places)(
            q,
            w,
            here,
            p.skip(run_fields(first, rest, n).len() as int),
        ),
        plainly(left.val.term.formal()),
        plainly(right.val.term.formal()),
        run_typed(a, first, rest, n, left.val.ty, left.sign is Some),
        typed(a, rest[n as int].1, right.val.ty, right.sign is Some),
        literals.len() == 2,
        literals[0] matches Some(l) ==> n == 0 && literal_in(first) == Some(l.means()),
        literals[0] is None ==> n > 0 || literal_in(first) is None,
        written(literals[1]) == literal_in(rest[n as int].1),
        r.val.ty == numeric(left.val.ty, right.val.ty),
        r.sign is Some <==> a.reads.signs && may_after(
            rest[n as int].0,
            left.sign is Some,
            right.sign is Some,
            written(literals[0]),
            written(literals[1]),
            r.val.ty,
        ),
        operates(a, rest[n as int].0, left, right, literals, r),
    ensures
        run_came(first, rest, (n + 1) as nat, r.val.term, r.sign, a.reads.places)(q, w, here, p),
{
    lemma_run_step_values(a, first, rest, n, left, right, literals, r, q, w, here, p);
    assert(run_before(q, first, rest, (n + 1) as nat, p, a.reads.places));
}

/// A run that is read is what it has come to after its last operator.
proof fn lemma_number_run(
    a: Lower,
    b: Lower,
    of: Expr,
    first: Expr,
    rest: Seq<(Calc, Expr)>,
    r: Number,
)
    requires
        of.says matches Says::Math(one, all) && *one == first && all@ == rest,
        !too_long(rest),
        literal_in(of) is None,
        grew(
            a,
            b,
            run_fields(first, rest, rest.len()),
            run_runs(first, rest, rest.len(), a.reads.places),
            run_comes(first, rest, rest.len(), r.val.term, r.sign, a.reads.places),
        ),
        run_typed(a, first, rest, rest.len(), r.val.ty, r.sign is Some),
        run_alone(a, first, rest, rest.len(), r.val.term, r.sign),
    ensures
        grew(
            a,
            b,
            reads(of),
            runs_of(of, a.reads.places),
            comes_to(of, r.val.term, r.sign, a.reads.places),
        ),
        typed(a, of, r.val.ty, r.sign is Some),
        alone(a, of, r.val.term, r.sign),
{
    let places = a.reads.places;
    let len = rest.len();
    lemma_run_meaning(arbitrary(), of, first, rest, Seq::empty(), places);
    assert(rest.take(len as int) =~= rest);
    let fields = run_fields(first, rest, len);
    assert forall|q: Asked, p: Seq<Value>|
        #![trigger runs_of(of, places)(q, p)]
        p.len() == fields.len() && runs_of(of, places)(q, p) implies run_runs(
        first,
        rest,
        len,
        places,
    )(q, p) by {
        lemma_run_meaning(q, of, first, rest, p, places);
    }
    assert forall|q: Asked, w: World, here: Scope, p: Seq<Value>|
        #![trigger comes_to(of, r.val.term, r.sign, places)(q, w, here, p)]
        a.fits(q, w, here) && p.len() == fields.len() && run_comes(
            first,
            rest,
            len,
            r.val.term,
            r.sign,
            places,
        )(q, w, here, p) implies comes_to(of, r.val.term, r.sign, places)(q, w, here, p) by {
        lemma_run_meaning(q, of, first, rest, p, places);
    }
    lemma_grew_so(
        a,
        b,
        fields,
        run_runs(first, rest, len, places),
        run_comes(first, rest, len, r.val.term, r.sign, places),
        runs_of(of, places),
        comes_to(of, r.val.term, r.sign, places),
    );
    assert forall|q: Asked, w: World, at: Scope|
        #![trigger a.fits(q, w, at)]
        a.fits(q, w, at) implies r.val.ty == type_in(q, of) && (r.sign is Some) == (a.reads.signs
        && may(q, of)) by {
        lemma_run_meaning(q, of, first, rest, Seq::empty(), places);
    }
    if a.reads.script is None && !names_a_field(of) {
        assert forall|q: Asked, w: World, at: Scope|
            #![trigger a.fits(q, w, at)]
            a.fits(q, w, at) implies worth(w, r.val.term, at, worked(q, of, Seq::empty())) && (
        r.sign matches Some(s) ==> worth(w, s, at, sign_value(minus(q, of, Seq::empty())))) by {
            lemma_no_reads(of);
            lemma_run_meaning(q, of, first, rest, Seq::empty(), places);
        }
    }
}

/// A run before its first operator is its first operand.
proof fn lemma_run_start(a: Lower, b: Lower, first: Expr, rest: Seq<(Calc, Expr)>, r: Number)
    requires
        grew(
            a,
            b,
            reads(first),
            runs_of(first, a.reads.places),
            comes_to(first, r.val.term, r.sign, a.reads.places),
        ),
        typed(a, first, r.val.ty, r.sign is Some),
        alone(a, first, r.val.term, r.sign),
    ensures
        grew(
            a,
            b,
            run_fields(first, rest, 0),
            run_runs(first, rest, 0, a.reads.places),
            run_comes(first, rest, 0, r.val.term, r.sign, a.reads.places),
        ),
        run_typed(a, first, rest, 0, r.val.ty, r.sign is Some),
        run_alone(a, first, rest, 0, r.val.term, r.sign),
{
    let places = a.reads.places;
    assert(rest.take(0) =~= Seq::<(Calc, Expr)>::empty());
    assert(run_fields(first, rest, 0) =~= reads(first));
    let k = reads(first).len() as int;
    assert forall|q: Asked, p: Seq<Value>|
        #![trigger run_runs(first, rest, 0, places)(q, p)]
        p.len() == k && run_runs(first, rest, 0, places)(q, p) implies runs_of(first, places)(
        q,
        p,
    ) by {}
    assert forall|q: Asked, w: World, here: Scope, p: Seq<Value>|
        #![trigger run_comes(first, rest, 0, r.val.term, r.sign, places)(q, w, here, p)]
        a.fits(q, w, here) && p.len() == k && comes_to(first, r.val.term, r.sign, places)(
            q,
            w,
            here,
            p,
        ) implies run_comes(first, rest, 0, r.val.term, r.sign, places)(q, w, here, p) by {
        assert(p.take(k) =~= p);
        lemma_run_zero(q, first, rest, p);
    }
    lemma_grew_so(
        a,
        b,
        reads(first),
        runs_of(first, places),
        comes_to(first, r.val.term, r.sign, places),
        run_runs(first, rest, 0, places),
        run_comes(first, rest, 0, r.val.term, r.sign, places),
    );
    assert forall|q: Asked, w: World, at: Scope|
        #![trigger a.fits(q, w, at)]
        a.fits(q, w, at) implies r.val.ty == run_type(type_in(q, first), run_types(q, rest.take(0)))
        && (r.sign is Some) == (a.reads.signs && run_carries(q, first, rest, 0)) by {
        lemma_run_zero(q, first, rest, Seq::empty());
    }
    if a.reads.script is None && !names_a_field(first) {
        lemma_no_reads(first);
        assert(Seq::<Value>::empty().take(0) =~= Seq::<Value>::empty());
        assert forall|q: Asked, w: World, at: Scope|
            #![trigger a.fits(q, w, at)]
            a.fits(q, w, at) implies worth(
            w,
            r.val.term,
            at,
            run_at(q, first, rest, 0, Seq::empty()),
        ) && (r.sign matches Some(s) ==> worth(
            w,
            s,
            at,
            sign_value(sign_at(q, first, rest, 0, Seq::empty())),
        )) by {
            lemma_run_zero(q, first, rest, Seq::empty());
        }
    }
}

/// Where what an operator gives is not named, the script runs as before.
proof fn lemma_run_unnamed(
    a: Lower,
    b: Lower,
    first: Expr,
    rest: Seq<(Calc, Expr)>,
    n: nat,
    r: Number,
)
    requires
        0 < n <= rest.len(),
        !named_after(rest.len(), n),
        grew(
            a,
            b,
            run_fields(first, rest, n),
            run_runs(first, rest, n, a.reads.places),
            run_came(first, rest, n, r.val.term, r.sign, a.reads.places),
        ),
    ensures
        grew(
            a,
            b,
            run_fields(first, rest, n),
            run_runs(first, rest, n, a.reads.places),
            run_comes(first, rest, n, r.val.term, r.sign, a.reads.places),
        ),
{
    let places = a.reads.places;
    assert forall|q: Asked, w: World, here: Scope, p: Seq<Value>|
        #![trigger run_comes(first, rest, n, r.val.term, r.sign, places)(q, w, here, p)]
        run_came(first, rest, n, r.val.term, r.sign, places)(q, w, here, p) implies run_comes(
        first,
        rest,
        n,
        r.val.term,
        r.sign,
        places,
    )(q, w, here, p) by {
        assert(run_goes(q, first, rest, n, p, places));
    }
    lemma_grew_so(
        a,
        b,
        run_fields(first, rest, n),
        run_runs(first, rest, n, places),
        run_came(first, rest, n, r.val.term, r.sign, places),
        run_runs(first, rest, n, places),
        run_comes(first, rest, n, r.val.term, r.sign, places),
    );
}

/// What an operator gives, by its name.
proof fn lemma_run_named(
    a: Lower,
    b: Lower,
    c: Lower,
    first: Expr,
    rest: Seq<(Calc, Expr)>,
    n: nat,
    r: Number,
    val: Val,
)
    requires
        0 < n < rest.len(),
        named_after(rest.len(), n),
        grew(
            a,
            b,
            run_fields(first, rest, n),
            run_runs(first, rest, n, a.reads.places),
            run_came(first, rest, n, r.val.term, r.sign, a.reads.places),
        ),
        went_on(b, c, Seq::empty()),
        val.ty == r.val.ty,
        b.reads.script is None ==> val == r.val,
        b.reads.script matches Some(before) ==> (c.reads.script matches Some(after) && after@
            == before@.push(Bound::SoFar(r.val.term)) && plainly(val.term.formal()) && forall|
            x: means::Term,
        | #[trigger]
            says_term(val.term.formal(), x) ==> x == means::Term::Element(
                chain::name_of(before@.len() as int),
            )),
        run_alone(a, first, rest, n, r.val.term, r.sign),
        plainly(r.val.term.formal()),
    ensures
        grew(
            a,
            c,
            run_fields(first, rest, n),
            run_runs(first, rest, n, a.reads.places),
            run_comes(first, rest, n, val.term, r.sign, a.reads.places),
        ),
        run_alone(a, first, rest, n, val.term, r.sign),
        plainly(val.term.formal()),
{
    let places = a.reads.places;
    let fields = run_fields(first, rest, n);
    let value = |q: Asked, p: Seq<Value>| run_at(q, first, rest, n, p);
    assert forall|q: Asked, p: Seq<Value>|
        #![trigger value(q, p)]
        p.len() == fields.len() && run_runs(first, rest, n, places)(q, p) implies !(value(
        q,
        p,
    ) is Missing) by {
        assert(run_goes(q, first, rest, n, p, places));
    }
    assert forall|q: Asked, w: World, here: Scope, p: Seq<Value>|
        #![trigger run_comes(first, rest, n, val.term, r.sign, places)(q, w, here, p)]
        a.fits(q, w, here) && p.len() == fields.len() && run_came(
            first,
            rest,
            n,
            r.val.term,
            r.sign,
            places,
        )(q, w, here, p) && worth(w, val.term, here, value(q, p)) && !(value(
            q,
            p,
        ) is Missing) implies run_comes(first, rest, n, val.term, r.sign, places)(
        q,
        w,
        here,
        p,
    ) by {
        assert(run_goes(q, first, rest, n, p, places));
    }
    lemma_grew_named(
        a,
        b,
        c,
        fields,
        run_runs(first, rest, n, places),
        run_came(first, rest, n, r.val.term, r.sign, places),
        run_comes(first, rest, n, val.term, r.sign, places),
        r.val.term,
        val.term,
        value,
    );
}

/// The sign of it, by a name of its own.
proof fn lemma_run_named_sign(
    a: Lower,
    b: Lower,
    c: Lower,
    first: Expr,
    rest: Seq<(Calc, Expr)>,
    n: nat,
    val: Term,
    sign: Term,
    held: Term,
)
    requires
        grew(
            a,
            b,
            run_fields(first, rest, n),
            run_runs(first, rest, n, a.reads.places),
            run_comes(first, rest, n, val, Some(sign), a.reads.places),
        ),
        went_on(b, c, Seq::empty()),
        b.reads.script is None ==> held == sign,
        b.reads.script matches Some(before) ==> (c.reads.script matches Some(after) && after@
            == before@.push(Bound::SoFar(sign)) && forall|x: means::Term| #[trigger]
            says_term(held.formal(), x) ==> x == means::Term::Element(
                chain::name_of(before@.len() as int),
            )),
        run_alone(a, first, rest, n, val, Some(sign)),
    ensures
        grew(
            a,
            c,
            run_fields(first, rest, n),
            run_runs(first, rest, n, a.reads.places),
            run_comes(first, rest, n, val, Some(held), a.reads.places),
        ),
        run_alone(a, first, rest, n, val, Some(held)),
{
    let places = a.reads.places;
    let fields = run_fields(first, rest, n);
    let value = |q: Asked, p: Seq<Value>| sign_value(sign_at(q, first, rest, n, p));
    assert forall|q: Asked, p: Seq<Value>| #![trigger value(q, p)] !(value(q, p) is Missing) by {}
    assert forall|q: Asked, w: World, here: Scope, p: Seq<Value>|
        #![trigger run_comes(first, rest, n, val, Some(held), places)(q, w, here, p)]
        run_comes(first, rest, n, val, Some(sign), places)(q, w, here, p) && worth(
            w,
            held,
            here,
            value(q, p),
        ) implies run_comes(first, rest, n, val, Some(held), places)(q, w, here, p) by {}
    lemma_grew_named(
        a,
        b,
        c,
        fields,
        run_runs(first, rest, n, places),
        run_comes(first, rest, n, val, Some(sign), places),
        run_comes(first, rest, n, val, Some(held), places),
        sign,
        held,
        value,
    );
}

} // verus!

#[verus_verify]
impl Lower<'_> {
    /// A field, or in a script the value of it that is read.
    ///
    /// In a script the name it is read by stands for the next pick, also where
    /// more names come after it.
    #[verus_spec(r =>
        ensures
            final(self).goes_on(*old(self)),
            final(self).asking == old(self).asking,
            final(self).s == old(self).s,
            final(self).merged == old(self).merged,
            r.ty == kind(read_as(renamed(old(self).renamed), name@), old(self).of_ecs()),
            plainly(r.term.formal()),
            final(self).reads.signs == old(self).reads.signs,
            final(self).reads.places == old(self).reads.places,
            final(self).reads.sure == (old(self).reads.sure || !optional),
            views(final(self).reads.optional@) == with_field(
                views(old(self).reads.optional@),
                name@,
                optional,
            ),
            old(self).reads.script is None ==> final(self).reads.script is None,
            old(self).reads.script is None ==> forall|q: Asked, w: World, at: Scope|
                #![trigger old(self).fits(q, w, at)]
                old(self).fits(q, w, at) ==> worth(w, r.term, at, value_of(q, name@)),
            old(self).reads.script matches Some(before) ==> (final(self).reads.script matches Some(
                after,
            ) && after@ == before@.push(after@.last()) && chain::columns(after@)
                == chain::columns(before@).push(
                column_of(read_as(renamed(old(self).renamed), name@)),
            ) && (after@.last() is OrNull <==> old(self).reads.places) && !(after@.last() is SoFar)
                && forall|w: World, at: Scope, all: Seq<Bound>, picks: Seq<Value>, here: Scope|
                #![trigger chain::named(w, at, all, picks, here), worth(w, r.term, here, picks[chain::columns(before@).len() as int])]
                all.len() >= after@.len() && all.take(after@.len() as int) == after@ && chain::named(
                    w,
                    at,
                    all,
                    picks,
                    here,
                ) ==> worth(w, r.term, here, picks[chain::columns(before@).len() as int])),
    )]
    fn read(&mut self, name: &str, optional: bool) -> Val {
        if !optional {
            self.reads.sure = true;
        } else if !is_among(self.reads.optional.as_slice(), name) {
            proof_decl! { let ghost before = self.reads.optional@; }
            self.reads.optional.push(name.to_owned());
            proof! { assert(views(self.reads.optional@) =~= views(before).push(name@)); }
        }
        // The type of the field that is read, which in a sequence's join can
        // be another than the one written.
        let ty = self.ty(self.stands_for(name));
        let column = self.stored(name);
        let term = match self.reads.script.take() {
            Some(mut bounds) => {
                let term = bind(&mut bounds, column, self.reads.places);
                self.reads.script = Some(bounds);
                term
            }
            None => {
                let r = Term::field(&column, None);
                proof! {
                    assert forall|q: Asked, w: World, at: Scope|
                        #![trigger old(self).fits(q, w, at)]
                        old(self).fits(q, w, at) implies worth(w, r, at, value_of(q, name@)) by {
                        assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(w, x, at, value_of(q, name@)) by {
                            lemma_plain_gives(w, x, at, value_of(q, name@));
                        }
                    }
                }
                r
            }
        };
        Val::new(term, ty)
    }
}

#[verus_verify]
impl Lower<'_> {
    /// A part that is not read, as the box where it is written.
    #[verus_spec(r =>
        ensures
            plainly(r.formal()),
            forall|q: Asked, w: World, at: Scope|
                #![trigger self.fits(q, w, at)]
                self.fits(q, w, at) ==> worth(w, r, at, unread(q, node.at)),
    )]
    fn unread_part(&self, node: &Expr) -> Term {
        self.unread_value(node)
    }

    /// An expression as a value.
    #[verus_spec(r =>
        ensures
            grew(
                *old(self),
                *final(self),
                reads(*node),
                runs_of(*node, old(self).reads.places),
                comes_to(*node, r.term, None, old(self).reads.places),
            ),
            plainly(r.term.formal()),
            forall|q: Asked, w: World, at: Scope|
                #![trigger old(self).fits(q, w, at)]
                old(self).fits(q, w, at) ==> r.ty == type_in(q, *node),
            alone(*old(self), *node, r.term, None),
        decreases node, 3nat,
    )]
    pub(super) fn value(&mut self, node: &Expr) -> Val {
        let number = self.number(node);
        proof! {
            lemma_grew_so(
                *old(self),
                *self,
                reads(*node),
                runs_of(*node, old(self).reads.places),
                comes_to(*node, number.val.term, number.sign, old(self).reads.places),
                runs_of(*node, old(self).reads.places),
                comes_to(*node, number.val.term, None, old(self).reads.places),
            );
        }
        number.val
    }

    /// The same, with the sign of a zero.
    #[verus_spec(r =>
        ensures
            grew(
                *old(self),
                *final(self),
                reads(*node),
                runs_of(*node, old(self).reads.places),
                comes_to(*node, r.val.term, r.sign, old(self).reads.places),
            ),
            plainly(r.val.term.formal()),
            typed(*old(self), *node, r.val.ty, r.sign is Some),
            alone(*old(self), *node, r.val.term, r.sign),
        decreases node, 2nat,
    )]
    pub(super) fn number(&mut self, node: &Expr) -> Number {
        let Number { val, sign } = self.number_of(node);
        proof_decl! { let ghost (made, carried) = (val.term, sign); }
        let at = self.s.place(node.at);
        let val = Val::new(val.term.at(at, self.s.via()), val.ty);
        proof! {
            let places = old(self).reads.places;
            assert forall|q: Asked, w: World, here: Scope, p: Seq<Value>|
                #![trigger comes_to(*node, val.term, carried, places)(q, w, here, p)]
                comes_to(*node, made, carried, places)(q, w, here, p) implies comes_to(
                *node,
                val.term,
                carried,
                places,
            )(q, w, here, p) by {
                lemma_at_worth(w, val.term, made, here, worked(q, *node, p));
            }
            lemma_grew_so(
                *old(self),
                *self,
                reads(*node),
                runs_of(*node, places),
                comes_to(*node, made, carried, places),
                runs_of(*node, places),
                comes_to(*node, val.term, carried, places),
            );
            if old(self).reads.script is None {
                assert forall|w: World, at: Scope, v: Value|
                    #[trigger] worth(w, made, at, v) implies worth(w, val.term, at, v) by {
                    lemma_at_worth(w, val.term, made, at, v);
                }
            }
        }
        Number { val, sign }
    }

    #[verus_spec(r =>
        ensures
            grew(
                *old(self),
                *final(self),
                reads(*node),
                runs_of(*node, old(self).reads.places),
                comes_to(*node, r.val.term, r.sign, old(self).reads.places),
            ),
            plainly(r.val.term.formal()),
            typed(*old(self), *node, r.val.ty, r.sign is Some),
            alone(*old(self), *node, r.val.term, r.sign),
        decreases node, 1nat,
    )]
    fn number_of(&mut self, node: &Expr) -> Number {
        if let Some(literal) = literal_of(node) {
            let minus = self.reads.signs && is_minus_zero(&literal);
            let sign = if minus { Some(whole(-1)) } else { None };
            let number = Number {
                val: Val::new(literal.term(), literal.ty()),
                sign,
            };
            proof! {
                lemma_number_literal(
                    *self,
                    *node,
                    literal.means(),
                    number.val.term,
                    number.val.ty,
                    number.sign,
                );
            }
            return number;
        }
        let val = match &node.says {
            Says::Signed { minus: turned, of } => {
                let inner = self.number(of);
                if !turned {
                    proof! { lemma_number_plus(*old(self), *self, *node, **of, inner.val, inner.sign); }
                    return inner;
                }
                let args = vec![inner.val.term.again(), whole(-1)];
                proof_decl! { let ghost given = args@; }
                proof! { assert(given =~= seq![given[0], given[1]]); }
                let term = Term::call("multiply", args);
                proof! { lemma_operator_made("multiply"@, given, term); }
                let val = Val::new(term, inner.val.ty);
                let turned = vec![inner.signs(&None), whole(-1)];
                proof_decl! { let ghost both = turned@; }
                proof! { assert(both =~= seq![both[0], both[1]]); }
                let sign = Term::call("multiply", turned);
                proof! { lemma_operator_made("multiply"@, both, sign); }
                proof_decl! { let ghost (made, raw) = (val, sign); }
                let number = self.with_sign(val, Some(sign));
                proof! {
                    lemma_number_turned(
                        *old(self),
                        *self,
                        *node,
                        **of,
                        inner,
                        given,
                        term,
                        both,
                        raw,
                        made,
                        number,
                    );
                }
                return number;
            }
            Says::Math(first, rest) => return self.computed(node, first, rest),
            Says::Call { name, folded, args } => return self.call(node, name, *folded, args),
            Says::Field { name, optional } => {
                let val = self.read(name, *optional);
                proof! { lemma_number_field(*old(self), *self, *node, name@, *optional, val); }
                val
            }
            _ => {
                let term = self.unread_part(node);
                proof! { lemma_number_unread(*self, *node, term); }
                Val::new(term, Ty::Unknown)
            }
        };
        Number::plain(val)
    }

    /// A computed number with the sign of its zero, which a whole number has not.
    #[verus_spec(r =>
        ensures
            r.val == val,
            r.sign is Some <==> (sign is Some && self.reads.signs && !is_whole(val.ty)),
            forall|q: Asked, w: World, at: Scope, v: Value, below: bool|
                #![trigger worth(w, val.term, at, v), may_be_signed(q, val.ty), sign_value(below)]
                self.fits(q, w, at) && worth(w, val.term, at, v) && (sign matches Some(s) && worth(
                    w,
                    s,
                    at,
                    sign_value(below),
                )) ==> (r.sign matches Some(s) ==> worth(
                    w,
                    s,
                    at,
                    sign_value(if may_be_signed(q, val.ty) {
                        below
                    } else {
                        under_zero(q, v)
                    }),
                )),
    )]
    fn with_sign(&self, val: Val, sign: Option<Term>) -> Number {
        if !self.reads.signs || matches!(val.ty, Ty::Int | Ty::Long) {
            return Number { val, sign: None };
        }
        let Some(sign) = sign else {
            return Number { val, sign: None };
        };
        if matches!(val.ty, Ty::Double) {
            return Number {
                val,
                sign: Some(sign),
            };
        }
        let why = self.unknown("whole_numbers", None);
        let holds = below_zero(&val);
        proof_decl! { let ghost when = holds; }
        let plain = minus_where(holds);
        proof_decl! { let ghost (one, two) = (plain, sign); }
        let open = Term::open(&why, plain, sign);
        proof! {
            assert forall|q: Asked, w: World, at: Scope, v: Value, below: bool|
                #![trigger worth(w, val.term, at, v), may_be_signed(q, val.ty), sign_value(below)]
                self.fits(q, w, at) && worth(w, val.term, at, v) && worth(
                    w,
                    two,
                    at,
                    sign_value(below),
                ) implies worth(
                w,
                open,
                at,
                sign_value(if may_be_signed(q, val.ty) {
                    below
                } else {
                    under_zero(q, v)
                }),
            ) by {
                assert(under_zero(q, v) == under(w, v));
                assert forall|i: nat| #[trigger] true_when(w, when, at.part(i), under(w, v)) by {
                    lemma_worth_part(w, val.term, at, i, v);
                }
                assert(worth(w, one, at, sign_value(under(w, v))));
                let taken = sign_value(if may_be_signed(q, val.ty) { below } else { under_zero(q, v) });
                assert forall|x: means::Term| #[trigger] says_term(open.formal(), x) implies gives(w, x, at, taken) by {
                    let of = x->Open_0;
                    let xs = of.candidates->0;
                    assert(says_term(one.formal(), xs[0]) && says_term(two.formal(), xs[1]));
                    lemma_open_worth(w, x, at, sign_value(under(w, v)), sign_value(below));
                }
            }
        }
        Number {
            val,
            sign: Some(open),
        }
    }

    /// A run of `+` and `-`, or of `*`, `/` and `%`, from the left.
    #[verus_spec(r =>
        requires
            node.says matches Says::Math(one, all) && *one == *first && all@ == rest@,
        ensures
            grew(
                *old(self),
                *final(self),
                reads(*node),
                runs_of(*node, old(self).reads.places),
                comes_to(*node, r.val.term, r.sign, old(self).reads.places),
            ),
            plainly(r.val.term.formal()),
            typed(*old(self), *node, r.val.ty, r.sign is Some),
            alone(*old(self), *node, r.val.term, r.sign),
        decreases node, 0nat,
    )]
    fn computed(&mut self, node: &Expr, first: &Expr, rest: &[(Calc, Expr)]) -> Number {
        if rest.len() >= LONGEST {
            let term = self.unread_part(node);
            proof! { lemma_number_unread(*self, *node, term); }
            return Number::plain(Val::new(term, Ty::Unknown));
        }
        let long = rest.len() > SHORT;
        let mut so_far = self.number(first);
        proof_decl! { let ghost start = *old(self); }
        proof! { lemma_run_start(start, *self, *first, rest@, so_far); }
        let mut by = literal_of(first);
        let mut n = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n <= rest@.len() < 32,
                long == (rest@.len() > 8),
                start == *old(self),
                node.says matches Says::Math(one, all) && *one == *first && all@ == rest@,
                grew(
                    *old(self),
                    *self,
                    run_fields(*first, rest@, n as nat),
                    run_runs(*first, rest@, n as nat, old(self).reads.places),
                    run_comes(
                        *first,
                        rest@,
                        n as nat,
                        so_far.val.term,
                        so_far.sign,
                        old(self).reads.places,
                    ),
                ),
                plainly(so_far.val.term.formal()),
                run_typed(*old(self), *first, rest@, n as nat, so_far.val.ty, so_far.sign is Some),
                run_alone(*old(self), *first, rest@, n as nat, so_far.val.term, so_far.sign),
                by matches Some(l) ==> n == 0 && literal_in(*first) == Some(l.means()),
                by is None ==> n > 0 || literal_in(*first) is None,
            decreases rest@.len() - n,
        ))]
        while n < rest.len() {
            let (calc, next) = &rest[n];
            proof! {
                assert(rest@[n as int].1 == *next);
                assert(is_smaller_than(rest@, *node));
                assert(is_smaller_than(rest@[n as int], rest@));
            }
            let name = long && n % NAMED == NAMED - 1 && n + 1 < rest.len();
            proof_with! { Ghost(start), Ghost(*first), Ghost(rest@), Ghost(n as nat) }
            let made = self.one_more(so_far, by.take(), *calc, next);
            if name {
                proof_with! { Ghost(start), Ghost(*first), Ghost(rest@), Ghost(n as nat + 1) }
                let named = self.name_step(made);
                so_far = named;
            } else {
                proof! { lemma_run_unnamed(start, *self, *first, rest@, n as nat + 1, made); }
                so_far = made;
            }
            n += 1;
        }
        proof! { lemma_number_run(*old(self), *self, *node, *first, rest@, so_far); }
        so_far
    }

    /// One operator more of a run.
    #[verus_spec(r =>
        with
            Ghost(start): Ghost<Lower<'_>>,
            Ghost(first): Ghost<Expr>,
            Ghost(rest): Ghost<Seq<(Calc, Expr)>>,
            Ghost(n): Ghost<nat>,
        requires
            n < rest.len(),
            rest[n as int] == (calc, *next),
            grew(
                start,
                *old(self),
                run_fields(first, rest, n),
                run_runs(first, rest, n, start.reads.places),
                run_comes(first, rest, n, so_far.val.term, so_far.sign, start.reads.places),
            ),
            plainly(so_far.val.term.formal()),
            run_typed(start, first, rest, n, so_far.val.ty, so_far.sign is Some),
            run_alone(start, first, rest, n, so_far.val.term, so_far.sign),
            by matches Some(l) ==> n == 0 && literal_in(first) == Some(l.means()),
            by is None ==> n > 0 || literal_in(first) is None,
        ensures
            grew(
                start,
                *final(self),
                run_fields(first, rest, n + 1),
                run_runs(first, rest, n + 1, start.reads.places),
                run_came(first, rest, n + 1, r.val.term, r.sign, start.reads.places),
            ),
            plainly(r.val.term.formal()),
            run_typed(start, first, rest, n + 1, r.val.ty, r.sign is Some),
            run_alone(start, first, rest, n + 1, r.val.term, r.sign),
        decreases next, 3nat,
    )]
    fn one_more(&mut self, so_far: Number, by: Option<Literal>, calc: Calc, next: &Expr) -> Number {
        let literals = [by, literal_of(next)];
        proof_decl! { let ghost mid = *self; }
        let right = self.number(next);
        let made = self.arithmetic(calc, &so_far, &right, &literals);
        proof! {
            lemma_run_step(
                start,
                mid,
                *self,
                first,
                rest,
                n,
                so_far,
                right,
                literals@,
                made,
            );
        }
        made
    }

    /// What a run has come to and its sign, each by a name of its own.
    #[verus_spec(r =>
        with
            Ghost(start): Ghost<Lower<'_>>,
            Ghost(first): Ghost<Expr>,
            Ghost(rest): Ghost<Seq<(Calc, Expr)>>,
            Ghost(n): Ghost<nat>,
        requires
            0 < n < rest.len(),
            named_after(rest.len(), n),
            grew(
                start,
                *old(self),
                run_fields(first, rest, n),
                run_runs(first, rest, n, start.reads.places),
                run_came(first, rest, n, made.val.term, made.sign, start.reads.places),
            ),
            plainly(made.val.term.formal()),
            run_typed(start, first, rest, n, made.val.ty, made.sign is Some),
            run_alone(start, first, rest, n, made.val.term, made.sign),
        ensures
            grew(
                start,
                *final(self),
                run_fields(first, rest, n),
                run_runs(first, rest, n, start.reads.places),
                run_comes(first, rest, n, r.val.term, r.sign, start.reads.places),
            ),
            plainly(r.val.term.formal()),
            run_typed(start, first, rest, n, r.val.ty, r.sign is Some),
            run_alone(start, first, rest, n, r.val.term, r.sign),
    )]
    fn name_step(&mut self, made: Number) -> Number {
        proof_decl! { let ghost (unnamed, given) = (*self, made); }
        let val = self.named(made.val);
        proof! { lemma_run_named(start, unnamed, *self, first, rest, n, given, val); }
        let sign = match made.sign {
            Some(sign) => {
                proof_decl! { let ghost valued = *self; }
                let held = self.named(Val::new(sign, Ty::Long));
                proof! {
                    lemma_run_named_sign(
                        start,
                        valued,
                        *self,
                        first,
                        rest,
                        n,
                        val.term,
                        sign,
                        held.term,
                    );
                }
                Some(held.term)
            }
            None => None,
        };
        Number { val, sign }
    }

    /// What a run has come to, by a name that a script gives it.
    #[verus_spec(r =>
        ensures
            went_on(*old(self), *final(self), Seq::empty()),
            r.ty == so_far.ty,
            old(self).reads.script is None ==> r == so_far,
            old(self).reads.script matches Some(before) ==> (final(self).reads.script matches Some(
                after,
            ) && after@ == before@.push(Bound::SoFar(so_far.term)) && plainly(r.term.formal())
                && forall|x: means::Term| #[trigger]
                says_term(r.term.formal(), x) ==> x == means::Term::Element(
                    chain::name_of(before@.len() as int),
                )),
    )]
    fn named(&mut self, so_far: Val) -> Val {
        let Some(mut bounds) = self.reads.script.take() else {
            return so_far;
        };
        proof_decl! { let ghost before = bounds@; }
        bounds.push(Bound::SoFar(so_far.term));
        let term = Term::element(&element(bounds.len() - 1));
        self.reads.script = Some(bounds);
        Val::new(term, so_far.ty)
    }

    /// What an operator gives of two numbers, and of the literals they are.
    #[verus_spec(r =>
        ensures
            r.val.ty == numeric(left.val.ty, right.val.ty),
            plainly(r.val.term.formal()),
            r.sign is Some <==> self.reads.signs && may_after(
                calc,
                left.sign is Some,
                right.sign is Some,
                written(literals@[0]),
                written(literals@[1]),
                r.val.ty,
            ),
            operates(*self, calc, *left, *right, literals@, r),
    )]
    fn arithmetic(
        &self,
        calc: Calc,
        left: &Number,
        right: &Number,
        literals: &[Option<Literal>; 2],
    ) -> Number {
        let val = self.result(calc, &left.val, &right.val, literals[1].as_ref());
        proof_decl! { let ghost made = val; }
        if !self.reads.signs {
            let r = Number::plain(val);
            return r;
        }
        let sign = operator_sign(calc, &val, left, right, literals);
        proof_decl! { let ghost raw = sign; }
        let r = self.with_sign(val, sign);
        proof! {
            assert forall|q: Asked, w: World, at: Scope, x: Value, y: Value, under_a: bool, under_b: bool, d: Expr|
                #![trigger sides(w, at, *left, *right, literals@, x, y, under_a, under_b), combined(q, calc, x, y, left.val.ty, right.val.ty, d)]
                self.fits(q, w, at) && sides(w, at, *left, *right, literals@, x, y, under_a, under_b)
                    && literal_in(d) == written(literals@[1]) implies worth(w, r.val.term, at, combined(q, calc, x, y, left.val.ty, right.val.ty, d)) && (
                r.sign matches Some(s) ==> worth(
                    w,
                    s,
                    at,
                    sign_value(
                        minus_after(
                            q,
                            calc,
                            under_a,
                            under_b,
                            may_write(
                                calc,
                                left.sign is Some,
                                right.sign is Some,
                                written(literals@[0]),
                                written(literals@[1]),
                            ),
                            r.val.ty,
                            combined(q, calc, x, y, left.val.ty, right.val.ty, d),
                        ),
                    ),
                )) by {
                let v = combined(q, calc, x, y, left.val.ty, right.val.ty, d);
                assert(worth(w, made.term, at, v));
                if r.sign is Some {
                    let below = written_sign(calc, under(w, v), under_a, under_b);
                    assert(under_zero(q, v) == under(w, v));
                    assert(worth(w, raw->0, at, sign_value(below)));
                    assert(may_be_signed(q, made.ty) == may_be_signed(q, made.ty));
                }
            }
        }
        r
    }

    /// What an operator gives of two values, without the sign of a zero.
    #[verus_spec(r =>
        ensures
            r.ty == numeric(left.ty, right.ty),
            plainly(r.term.formal()),
            forall|q: Asked, w: World, at: Scope, a: Value, b: Value, d: Expr|
                #![trigger worth(w, r.term, at, combined(q, calc, a, b, left.ty, right.ty, d))]
                self.fits(q, w, at) && plainly(left.term.formal()) && plainly(right.term.formal())
                    && worth(w, left.term, at, a) && worth(w, right.term, at, b) && literal_in(d)
                    == match divisor {
                    Some(l) => Some(l.means()),
                    None => None,
                } ==> worth(w, r.term, at, combined(q, calc, a, b, left.ty, right.ty, d)),
    )]
    #[expect(clippy::too_many_lines, reason = "much of it is the proof")]
    fn result(&self, calc: Calc, left: &Val, right: &Val, divisor: Option<&Literal>) -> Val {
        let name = calc_name(calc);
        let ty = match (left.ty, right.ty) {
            (Ty::Double, _) | (_, Ty::Double) => Ty::Double,
            (Ty::Int | Ty::Long, Ty::Int | Ty::Long) => Ty::Long,
            _ => Ty::Unknown,
        };
        let args = vec![left.term.again(), right.term.again()];
        proof_decl! { let ghost given = args@; }
        proof! { assert(given =~= seq![given[0], given[1]]); }
        if matches!(calc, Calc::Divide | Calc::Modulo) {
            // The query fails where it divides by zero.
            let zero = match divisor {
                Some(of) => of.is_zero(),
                None => true,
            };
            if zero {
                let term = pure(name, args);
                proof! {
                    assert forall|q: Asked, w: World, at: Scope, a: Value, b: Value, d: Expr|
                        #![trigger worth(w, term, at, combined(q, calc, a, b, left.ty, right.ty, d))]
                        self.fits(q, w, at) && plainly(left.term.formal()) && plainly(right.term.formal())
                            && worth(w, left.term, at, a) && worth(w, right.term, at, b) && literal_in(d)
                            == match divisor {
                            Some(l) => Some(l.means()),
                            None => None,
                        } implies worth(w, term, at, combined(q, calc, a, b, left.ty, right.ty, d)) by {
                        assert(!divides_by_a_literal(d));
                        assert(given[0].formal() == left.term.formal());
                        assert(given[1].formal() == right.term.formal());
                        assert forall|x: means::Term| #[trigger] says_term(term.formal(), x) implies gives(w, x, at, combined(q, calc, a, b, left.ty, right.ty, d)) by {
                            lemma_asks_worth(w, x, name@, given, at, seq![a, b]);
                        }
                    }
                }
                return Val::new(term, ty);
            }
            let over = matches!(calc, Calc::Divide);
            let to_real = over && !matches!(ty, Ty::Long);
            let other = vec![left.term.again(), right.term.again()];
            proof_decl! { let ghost exact_args = other@; }
            proof! { assert(exact_args =~= seq![exact_args[0], exact_args[1]]); }
            let term = if !to_real {
                let bare = Term::call(name, args);
                proof_decl! { let ghost first = bare; }
                let made = bare.with("result", "truncate");
                proof! { lemma_quotient_made(first, made, over, given, false); }
                made
            } else if matches!(ty, Ty::Double) {
                let bare = Term::call(name, args);
                proof_decl! { let ghost first = bare; }
                let made = bare.with("result", "real");
                proof! { lemma_quotient_made(first, made, true, given, true); }
                made
            } else {
                let why = self.unknown("whole_numbers", None);
                let bare = Term::call(name, args);
                proof_decl! { let ghost first = bare; }
                let short = bare.with("result", "truncate");
                proof! { lemma_quotient_made(first, short, true, given, false); }
                let bare = Term::call(name, other);
                proof_decl! { let ghost second_first = bare; }
                let exact = bare.with("result", "real");
                proof! { lemma_quotient_made(second_first, exact, true, exact_args, true); }
                proof_decl! { let ghost (one, two) = (short, exact); }
                let made = Term::open(&why, short, exact);
                proof! {
                    assert forall|q: Asked, w: World, at: Scope, a: Value, b: Value, d: Expr|
                        #![trigger worth(w, made, at, combined(q, calc, a, b, left.ty, right.ty, d))]
                        self.fits(q, w, at) && worth(w, left.term, at, a) && worth(w, right.term, at, b) && literal_in(d)
                            == match divisor {
                            Some(l) => Some(l.means()),
                            None => None,
                        } implies worth(w, made, at, combined(q, calc, a, b, left.ty, right.ty, d)) by {
                        assert(divides_by_a_literal(d));
                        assert(given[0].formal() == left.term.formal());
                        assert(given[1].formal() == right.term.formal());
                        assert(exact_args[0].formal() == left.term.formal());
                        assert(exact_args[1].formal() == right.term.formal());
                        let f = means::Function::Divide { result: means::Choice::Set(Quotient::Truncate) };
                        let g = means::Function::Divide { result: means::Choice::Set(Quotient::Real) };
                        lemma_operator_worth(w, one, f, given[0], given[1], at, a, b);
                        lemma_operator_worth(w, two, g, exact_args[0], exact_args[1], at, a, b);
                        assert forall|x: means::Term| #[trigger] says_term(made.formal(), x) implies gives(w, x, at, combined(q, calc, a, b, left.ty, right.ty, d)) by {
                            let of = x->Open_0;
                            let xs = of.candidates->0;
                            assert(says_term(one.formal(), xs[0]) && says_term(two.formal(), xs[1]));
                            lemma_open_worth(w, x, at, divide(a, b, Quotient::Truncate), divide(a, b, Quotient::Real));
                        }
                    }
                }
                return Val::new(made, ty);
            };
            proof! {
                assert forall|q: Asked, w: World, at: Scope, a: Value, b: Value, d: Expr|
                    #![trigger worth(w, term, at, combined(q, calc, a, b, left.ty, right.ty, d))]
                    self.fits(q, w, at) && worth(w, left.term, at, a) && worth(w, right.term, at, b) && literal_in(d)
                        == match divisor {
                        Some(l) => Some(l.means()),
                        None => None,
                    } implies worth(w, term, at, combined(q, calc, a, b, left.ty, right.ty, d)) by {
                    assert(divides_by_a_literal(d));
                    assert(given[0].formal() == left.term.formal());
                    assert(given[1].formal() == right.term.formal());
                    let f = if over {
                        means::Function::Divide { result: means::Choice::Set(if to_real { Quotient::Real } else { Quotient::Truncate }) }
                    } else {
                        means::Function::Modulo { result: means::Choice::Set(Whole::Truncate) }
                    };
                    lemma_operator_worth(w, term, f, given[0], given[1], at, a, b);
                }
            }
            return Val::new(term, ty);
        }
        proof_decl! { let ghost both = seq![left.term, right.term]; }
        let term = Term::call(name, args);
        proof! {
            lemma_operator_made(name@, given, term);
            assert forall|q: Asked, w: World, at: Scope, a: Value, b: Value, d: Expr|
                #![trigger worth(w, term, at, combined(q, calc, a, b, left.ty, right.ty, d))]
                self.fits(q, w, at) && worth(w, left.term, at, a) && worth(w, right.term, at, b)
                    implies worth(w, term, at, combined(q, calc, a, b, left.ty, right.ty, d)) by {
                assert(given[0].formal() == left.term.formal());
                assert(given[1].formal() == right.term.formal());
                lemma_operator_worth(w, term, operator(name@), given[0], given[1], at, a, b);
            }
        }
        Val::new(term, ty)
    }

    /// A function whose row is an expression, or a box. `~` makes it another
    /// function, which only a box says.
    #[verus_spec(r =>
        ensures
            r.ty == gives_of(name@),
            plainly(r.term.formal()),
            forall|w: World, at: Scope, values: Seq<Value>|
                #![trigger worth(w, r.term, at, row_value(w.env, boxed_name(name@, folded), values))]
                admits(w.module, w.env) && each_worth(w, terms_of(args@), at, values)
                    ==> worth(w, r.term, at, row_value(w.env, boxed_name(name@, folded), values)),
    )]
    fn by_row(&self, name: &str, folded: bool, args: Vec<Val>) -> Val {
        let ty = self.gives(name);
        let mut terms: Vec<Term> = Vec::new();
        proof_decl! { let ghost given = args@; }
        #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
            invariant
                iter.seq() == given,
                terms@ == terms_of(given.take(iter.index() as int)),
        ))]
        for one in args {
            proof_decl! { let ghost i = iter.index() as int; }
            terms.push(one.term);
            proof! { assert(terms@ =~= terms_of(given.take(i + 1))); }
        }
        proof! { assert(given.take(given.len() as int) =~= given); }
        let mut full = name.to_owned();
        if folded {
            full.push('~');
        }
        proof! {
            reveal_strlit("~");
            reveal_strlit("add");
            reveal_strlit("subtract");
            reveal_strlit("multiply");
            reveal_strlit("length");
            assert(full@ =~= boxed_name(name@, folded));
            if folded {
                assert(full@.last() == '~');
            }
        }
        let two = terms.len() == 2;
        let term = if !folded && two && (name == "add" || name == "subtract" || name == "multiply")
        {
            operator_row(name, terms)
        } else if !folded && terms.len() == 1 && name == "length" {
            length_row(terms)
        } else {
            box_row(&full, terms)
        };
        Val::new(term, ty)
    }

    /// A function call.
    #[verus_spec(r =>
        requires
            node.says matches Says::Call { name: of, folded: as_written, args: all } && of@ == name@
                && as_written == folded && all@ == args@,
        ensures
            grew(
                *old(self),
                *final(self),
                reads(*node),
                runs_of(*node, old(self).reads.places),
                comes_to(*node, r.val.term, r.sign, old(self).reads.places),
            ),
            plainly(r.val.term.formal()),
            typed(*old(self), *node, r.val.ty, r.sign is Some),
            alone(*old(self), *node, r.val.term, r.sign),
        decreases node, 0nat,
    )]
    #[expect(clippy::too_many_lines, reason = "much of it is the proof")]
    fn call(
        &mut self,
        #[cfg_attr(
            not(verus_keep_ghost),
            expect(unused_variables, reason = "only the proof reads it")
        )]
        node: &Expr,
        name: &str,
        folded: bool,
        args: &[Expr],
    ) -> Number {
        proof_decl! { let ghost start = *self; }
        proof! {
            assert(is_smaller_than(args@, *node));
        }
        if let (Some(calc), true) = (calculation(name), args.len() == 2) {
            proof! {
                assert(is_smaller_than(args@[0], args@));
                assert(is_smaller_than(args@[1], args@));
            }
            let literals = [literal_of(&args[0]), literal_of(&args[1])];
            let left = self.number(&args[0]);
            proof_decl! { let ghost mid = *self; }
            let right = self.number(&args[1]);
            let r = self.arithmetic(calc, &left, &right, &literals);
            proof! {
                lemma_call_calculates(start, mid, *self, *node, calc, args@, left, right, literals@, r);
            }
            return r;
        }
        let mut literals: Vec<Option<Literal>> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= args@.len(),
                literals@.len() == i,
                forall|k: int| 0 <= k < i ==> written(#[trigger] literals@[k]) == literal_in(args@[k]),
            decreases args@.len() - i,
        ))]
        while i < args.len() {
            literals.push(literal_of(&args[i]));
            i += 1;
        }
        // A place that has no value reads as a default: a script runs also where
        // a field of one has none.
        let places = if name == "substring" {
            1
        } else if name == "indexOf" {
            2
        } else {
            args.len()
        };
        proof! {
            reveal_strlit("substring");
            reveal_strlit("indexOf");
            assert(places as nat == places_from(name@, args@.len()));
        }
        let mut given: Vec<Val> = Vec::new();
        proof! { lemma_args_none(start, args@, places as nat); }
        let mut n = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n <= args@.len(),
                given@.len() == n,
                start == *old(self),
                node.says matches Says::Call { name: of, folded: as_written, args: all } && all@
                    == args@,
                args_done(start, *self, args@, given@, places as nat),
            decreases args@.len() - n,
        ))]
        while n < args.len() {
            proof! {
                assert(is_smaller_than(args@, *node));
                assert(is_smaller_than(args@[n as int], args@));
            }
            proof_decl! { let ghost before = *self; }
            let outer = self.reads.places;
            self.reads.places = outer || n >= places;
            proof_decl! { let ghost toggled = *self; }
            let val = self.value(&args[n]);
            proof_decl! { let ghost after = *self; }
            self.reads.places = outer;
            proof! {
                lemma_args_more(
                    start,
                    before,
                    toggled,
                    after,
                    *self,
                    args@,
                    given@,
                    val,
                    places as nat,
                );
            }
            given.push(val);
            n += 1;
        }
        let case = if folded { Case::Simple } else { Case::Exact };
        let val = match made(name, &given, &literals, case) {
            Some(term) => {
                let val = Val::new(term, self.gives(name));
                proof! {
                    lemma_call_made(
                        start,
                        *self,
                        *node,
                        args@,
                        given@,
                        literals@,
                        case,
                        places as nat,
                        val,
                    );
                }
                val
            }
            None => {
                proof_decl! { let ghost values = given@; }
                let val = self.by_row(name, folded, given);
                proof! {
                    lemma_call_boxed(
                        start,
                        *self,
                        *node,
                        args@,
                        values,
                        literals@,
                        case,
                        places as nat,
                        val,
                    );
                }
                val
            }
        };
        Number::plain(val)
    }

    /// The type a function gives, as its row says.
    #[verus_spec(r => ensures r == gives_of(name@))]
    #[allow(clippy::unused_self)]
    pub(super) fn gives(&self, name: &str) -> Ty {
        if name == "length"
            || name == "indexOf"
            || name == "add"
            || name == "subtract"
            || name == "multiply"
        {
            Ty::Long
        } else if name == "concat" || name == "string" || name == "substring" || name == "between" {
            Ty::Text
        } else if name == "number" {
            Ty::Double
        } else {
            Ty::Unknown
        }
    }
}

#[verus_verify]
impl Lower<'_> {
    /// Every argument of a call as a value, none of them as a place.
    #[verus_spec(r =>
        requires
            !old(self).reads.places,
        ensures
            went_on(*old(self), *final(self), all_reads(args@)),
            r@.len() == args@.len(),
            values_read(*old(self), *final(self), args@, r@),
    )]
    pub(super) fn values(&mut self, args: &[Expr]) -> Vec<Val> {
        proof_decl! { let ghost start = *self; }
        let mut given: Vec<Val> = Vec::new();
        proof! { lemma_args_none(start, args@, args@.len()); }
        let mut n = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n <= args@.len(),
                given@.len() == n,
                start == *old(self),
                !start.reads.places,
                args_done(start, *self, args@, given@, args@.len()),
            decreases args@.len() - n,
        ))]
        while n < args.len() {
            proof_decl! { let ghost before = *self; }
            let val = self.value(&args[n]);
            proof! {
                lemma_args_more(start, before, before, *self, *self, args@, given@, val, args@.len());
            }
            given.push(val);
            n += 1;
        }
        proof! { assert(args@.take(args@.len() as int) =~= args@); }
        given
    }
}

verus! {

/// Whether a script has read every argument of a call since `old`.
pub(super) closed spec fn values_read(
    old: Lower,
    new: Lower,
    args: Seq<Expr>,
    given: Seq<Val>,
) -> bool {
    given.len() == args.len() && args_done(old, new, args, given, args.len())
}

/// What has been read of the arguments is written as terms are.
pub(super) proof fn lemma_read_plainly(old: Lower, new: Lower, args: Seq<Expr>, given: Seq<Val>)
    requires
        values_read(old, new, args, given),
    ensures
        forall|i: int| 0 <= i < given.len() ==> plainly((#[trigger] given[i]).term.formal()),
{
}

/// A predicate that says `hold` of the values of the arguments says, over the
/// names of the script, what `hold` is true of.
pub(super) proof fn lemma_values_ran(
    old: Lower,
    new: Lower,
    args: Seq<Expr>,
    given: Seq<Val>,
    q: Asked,
    w: World,
    at: Scope,
    holds: Predicate,
    hold: spec_fn(Seq<Value>) -> bool,
)
    requires
        values_read(old, new, args, given),
        old.reads.script matches Some(before) && before@.len() == 0,
        !old.reads.places,
        old.fits(q, w, at),
        forall|here: Scope, picks: Seq<Value>|
            #![trigger each_worth(w, terms_of(given), here, all_worked(q, args, picks))]
            here.row == at.row && each_worth(w, terms_of(given), here, all_worked(q, args, picks))
                && !some_argument_stops(q, args, picks, false, args.len()) ==> true_when(
                w,
                holds,
                here,
                hold(picks),
            ),
        forall|picks: Seq<Value>| #[trigger]
            hold(picks) ==> !some_argument_stops(q, args, picks, false, args.len()),
    ensures
        new.reads.script matches Some(after) && chain::of_fields(q, at, after@, all_reads(args))
            && chain::answers(q, w, at, after@, all_reads(args), holds, hold),
{
    let fields = all_reads(args);
    let n = args.len() as int;
    assert(args.take(n) =~= args);
    let after = new.reads.script->0@;
    let empty = Seq::<Bound>::empty();
    assert(old.reads.script->0@ =~= empty);
    assert(after.take(0) =~= empty);
    assert(chain::columns(empty) =~= Seq::<Seq<char>>::empty());
    assert(chain::columns(after) =~= columns_of(renamed(old.renamed), fields));
    assert(chain::of_fields(q, at, after, fields));
    let runs = args_runs(args, n, false, args.len());
    let fact = args_come(args, n, terms_of(given), false, args.len());
    assert(chain::readable(after) ==> forall|picks: Seq<Value>, here: Scope| #[trigger]
        chain::named(w, at, after, picks, here) ==> true_when(w, holds, here, hold(picks))) by {
        if chain::readable(after) {
            assert forall|picks: Seq<Value>, here: Scope| #[trigger]
                chain::named(w, at, after, picks, here) implies true_when(
                w,
                holds,
                here,
                hold(picks),
            ) by {
                chain::lemma_named(w, at, after, picks, here);
                assert(after.take(after.len() as int) =~= after);
                assert(picks.subrange(0, fields.len() as int) =~= picks);
                assert(fact(q, w, here, picks));
            }
        }
    }
    assert(chain::readable(after) ==> forall|picks: Seq<Value>| #[trigger]
        are_picks(q, fields, picks) && hold(picks) ==> exists|here: Scope| #[trigger]
            chain::named(w, at, after, picks, here)) by {
        if chain::readable(after) {
            assert forall|picks: Seq<Value>| #[trigger]
                are_picks(q, fields, picks) && hold(picks) implies exists|here: Scope| #[trigger]
                chain::named(w, at, after, picks, here) by {
                assert(chain::named(w, at, empty, Seq::empty(), at));
                assert(runs(q, picks));
                assert(Seq::<Value>::empty() + picks =~= picks);
            }
        }
    }
    assert(chain::sound(w, at, empty));
}

} // verus!
verus! {

// The arguments of a call ----------------------------------------------------
/// What a script is taken to run for, of the first arguments of a call.
spec fn args_runs(args: Seq<Expr>, n: int, place: bool, from: nat) -> spec_fn(
    Asked,
    Seq<Value>,
) -> bool {
    |q: Asked, p: Seq<Value>| !some_argument_stops(q, args.take(n), p, place, from)
}

/// What their terms are worth.
spec fn args_come(args: Seq<Expr>, n: int, terms: Seq<Term>, place: bool, from: nat) -> spec_fn(
    Asked,
    World,
    Scope,
    Seq<Value>,
) -> bool {
    |q: Asked, w: World, here: Scope, p: Seq<Value>|
        {
            &&& each_worth(w, terms, here, all_worked(q, args.take(n), p))
            &&& !some_argument_stops(q, args.take(n), p, place, from)
        }
}

/// The first arguments of a call, computed: what they read, their terms and
/// their types.
spec fn args_done(old: Lower, new: Lower, args: Seq<Expr>, given: Seq<Val>, from: nat) -> bool {
    let n = given.len() as int;
    let place = old.reads.places;
    &&& n <= args.len()
    &&& grew(
        old,
        new,
        all_reads(args.take(n)),
        args_runs(args, n, place, from),
        args_come(args, n, terms_of(given), place, from),
    )
    &&& forall|i: int| 0 <= i < n ==> plainly((#[trigger] given[i]).term.formal())
    &&& forall|q: Asked, w: World, at: Scope|
        #![trigger old.fits(q, w, at)]
        old.fits(q, w, at) ==> forall|i: int|
            0 <= i < n ==> (#[trigger] given[i]).ty == type_in(q, args[i])
    &&& old.reads.script is None && !some_names(args.take(n)) ==> forall|
        q: Asked,
        w: World,
        at: Scope,
    |
        #![trigger old.fits(q, w, at)]
        old.fits(q, w, at) ==> each_worth(
            w,
            terms_of(given),
            at,
            all_worked(q, args.take(n), Seq::empty()),
        )
}

/// No argument yet.
proof fn lemma_args_none(old: Lower, args: Seq<Expr>, from: nat)
    ensures
        args_done(old, old, args, Seq::empty(), from),
{
    let place = old.reads.places;
    let given = Seq::<Val>::empty();
    let none = Seq::<Expr>::empty();
    assert(args.take(0) =~= none);
    assert(terms_of(given) =~= Seq::<Term>::empty());
    assert(all_reads(none) =~= Seq::<(Seq<char>, bool)>::empty());
    let fact = args_come(args, 0, terms_of(given), place, from);
    assert forall|q: Asked, w: World, here: Scope|
        #![trigger old.fits(q, w, here)]
        old.fits(q, w, here) implies fact(q, w, here, Seq::empty()) by {
        assert(all_worked(q, none, Seq::empty()) =~= Seq::<Value>::empty());
        assert(!some_argument_stops(q, none, Seq::empty(), place, from));
    }
    lemma_grew_none(old, old, args_runs(args, 0, place, from), fact);
    assert forall|q: Asked, w: World, at: Scope|
        #![trigger old.fits(q, w, at)]
        old.fits(q, w, at) implies each_worth(
        w,
        terms_of(given),
        at,
        all_worked(q, args.take(0), Seq::empty()),
    ) by {
        assert(all_worked(q, none, Seq::empty()) =~= Seq::<Value>::empty());
    }
}

/// A part that is read with another word on places is the same part.
proof fn lemma_grew_moved(
    old: Lower,
    new: Lower,
    before: Lower,
    after: Lower,
    fields: Seq<(Seq<char>, bool)>,
    runs: spec_fn(Asked, Seq<Value>) -> bool,
    fact: spec_fn(Asked, World, Scope, Seq<Value>) -> bool,
)
    requires
        grew(old, new, fields, runs, fact),
        old == (Lower { reads: Reads { places: old.reads.places, ..before.reads }, ..before }),
        after == (Lower { reads: Reads { places: before.reads.places, ..new.reads }, ..new }),
    ensures
        grew(before, after, fields, runs, fact),
{
    assert forall|q: Asked, w: World, at: Scope| #[trigger]
        before.fits(q, w, at) == old.fits(q, w, at) by {}
    assert(went_on(before, after, fields));
    if let Some(one) = before.reads.script {
        let two = after.reads.script->0;
        assert(goes(old, one@, two@, fields, runs));
        assert(goes(before, one@, two@, fields, runs));
        assert(keeps_sound(before, one@, two@));
        assert(shows(before, two@, chain::columns(one@).len() as int, fields.len() as int, fact));
    }
}

/// One argument more, computed with its own word on places.
proof fn lemma_args_more(
    start: Lower,
    before: Lower,
    toggled: Lower,
    after: Lower,
    new: Lower,
    args: Seq<Expr>,
    given: Seq<Val>,
    val: Val,
    from: nat,
)
    requires
        given.len() < args.len(),
        args_done(start, before, args, given, from),
        toggled == (Lower {
            reads: Reads { places: start.reads.places || given.len() >= from, ..before.reads },
            ..before
        }),
        new == (Lower { reads: Reads { places: before.reads.places, ..after.reads }, ..after }),
        grew(
            toggled,
            after,
            reads(args[given.len() as int]),
            runs_of(args[given.len() as int], toggled.reads.places),
            comes_to(args[given.len() as int], val.term, None, toggled.reads.places),
        ),
        plainly(val.term.formal()),
        forall|q: Asked, w: World, at: Scope|
            #![trigger toggled.fits(q, w, at)]
            toggled.fits(q, w, at) ==> val.ty == type_in(q, args[given.len() as int]),
        alone(toggled, args[given.len() as int], val.term, None),
    ensures
        args_done(start, new, args, given.push(val), from),
{
    let k = given.len() as int;
    let place = start.reads.places;
    let x = args[k];
    let taken = args.take(k);
    let more = args.take(k + 1);
    let longer = given.push(val);
    assert(more.drop_last() =~= taken);
    assert(more.last() == x);
    assert(all_reads(more) == all_reads(taken) + reads(x));
    assert(terms_of(longer) =~= terms_of(given).push(val.term));
    let part = runs_of(x, toggled.reads.places);
    let comes = comes_to(x, val.term, None, toggled.reads.places);
    lemma_grew_moved(toggled, after, before, new, reads(x), part, comes);
    let runs_one = args_runs(args, k, place, from);
    let fact_one = args_come(args, k, terms_of(given), place, from);
    let runs = args_runs(args, k + 1, place, from);
    let fact = args_come(args, k + 1, terms_of(longer), place, from);
    let m = all_reads(taken).len() as int;
    assert forall|q: Asked, p: Seq<Value>|
        #![trigger runs(q, p)]
        p.len() == all_reads(taken).len() + reads(x).len() && runs(q, p) implies runs_one(
        q,
        p.take(m),
    ) && part(q, p.skip(m)) by {}
    assert forall|q: Asked, w: World, here: Scope, p: Seq<Value>|
        #![trigger fact(q, w, here, p)]
        start.fits(q, w, here) && p.len() == all_reads(taken).len() + reads(x).len() && fact_one(
            q,
            w,
            here,
            p.take(m),
        ) && comes(q, w, here, p.skip(m)) implies fact(q, w, here, p) by {
        let one = all_worked(q, taken, p.take(m));
        let two = worked(q, x, p.skip(m));
        assert(all_worked(q, more, p) == one.push(two));
        assert forall|i: int| 0 <= i < terms_of(longer).len() implies plainly(
            (#[trigger] terms_of(longer)[i]).formal(),
        ) && worth(w, terms_of(longer)[i], here, one.push(two)[i]) by {
            if i < k {
                assert(terms_of(longer)[i] == terms_of(given)[i]);
            }
        }
    }
    lemma_grew_more(
        start,
        before,
        new,
        all_reads(taken),
        reads(x),
        runs_one,
        fact_one,
        part,
        comes,
        runs,
        fact,
    );
    assert(start.reads.script is None <==> before.reads.script is None);
    assert forall|q: Asked, w: World, at: Scope| #[trigger]
        start.fits(q, w, at) == toggled.fits(q, w, at) by {}
    assert forall|q: Asked, w: World, at: Scope|
        #![trigger start.fits(q, w, at)]
        start.fits(q, w, at) implies forall|i: int|
        0 <= i < k + 1 ==> (#[trigger] longer[i]).ty == type_in(q, args[i]) by {
        assert(toggled.fits(q, w, at));
        assert forall|i: int| 0 <= i < k + 1 implies (#[trigger] longer[i]).ty == type_in(
            q,
            args[i],
        ) by {
            if i < k {
                assert(longer[i] == given[i]);
            }
        }
    }
    if start.reads.script is None && !some_names(more) {
        assert(!some_names(taken) && !names_a_field(x));
        lemma_no_all_reads(taken);
        assert(toggled.reads.script is None);
        assert forall|q: Asked, w: World, at: Scope|
            #![trigger start.fits(q, w, at)]
            start.fits(q, w, at) implies each_worth(
            w,
            terms_of(longer),
            at,
            all_worked(q, more, Seq::empty()),
        ) by {
            assert(toggled.fits(q, w, at));
            let none = Seq::<Value>::empty();
            assert(none.take(0) =~= none);
            assert(none.skip(0) =~= none);
            let one = all_worked(q, taken, none);
            let two = worked(q, x, none);
            assert(all_worked(q, more, none) == one.push(two));
            assert forall|i: int| 0 <= i < terms_of(longer).len() implies plainly(
                (#[trigger] terms_of(longer)[i]).formal(),
            ) && worth(w, terms_of(longer)[i], at, one.push(two)[i]) by {
                if i < k {
                    assert(terms_of(longer)[i] == terms_of(given)[i]);
                }
            }
        }
    }
}

/// What a call that is no operator of two is, in the meaning.
proof fn lemma_call_meaning(
    q: Asked,
    of: Expr,
    name: Seq<char>,
    folded: bool,
    args: Seq<Expr>,
    p: Seq<Value>,
    place: bool,
)
    requires
        of.says matches Says::Call { name: n, folded: f, args: a } && n@ == name && f == folded
            && a@ == args,
        calc_of(name) is None || args.len() != 2,
    ensures
        literal_in(of) is None,
        reads(of) == all_reads(args),
        worked(q, of, p) == called(q, name, folded, args, all_worked(q, args, p)),
        stops(q, of, p, place) == some_argument_stops(
            q,
            args,
            p,
            place,
            places_from(name, args.len()),
        ),
        type_in(q, of) == gives_of(name),
        !may(q, of),
        names_a_field(of) == some_names(args),
{
    reveal_strlit("length");
    reveal_strlit("indexOf");
    reveal_strlit("concat");
    reveal_strlit("string");
    reveal_strlit("substring");
    reveal_strlit("between");
    reveal_strlit("number");
    reveal_strlit("add");
    reveal_strlit("subtract");
    reveal_strlit("multiply");
    assert("string"@[0] != "concat"@[0]);
    assert("string"@[0] != "number"@[0]);
    assert("string"@[0] != "length"@[0]);
    assert("concat"@[0] != "length"@[0]);
    assert("number"@[0] != "length"@[0]);
    assert("number"@[0] != "concat"@[0]);
}

/// A call that one node, or a row, says of the values of its arguments.
proof fn lemma_call_done(
    start: Lower,
    now: Lower,
    node: Expr,
    name: Seq<char>,
    folded: bool,
    args: Seq<Expr>,
    given: Seq<Val>,
    from: nat,
    val: Val,
)
    requires
        node.says matches Says::Call { name: n, folded: f, args: a } && n@ == name && f == folded
            && a@ == args,
        calc_of(name) is None || args.len() != 2,
        args_done(start, now, args, given, from),
        given.len() == args.len(),
        from == places_from(name, args.len()),
        val.ty == gives_of(name),
        forall|q: Asked, w: World, at: Scope, values: Seq<Value>|
            #![trigger each_worth(w, terms_of(given), at, values), called(q, name, folded, args, values)]
            start.fits(q, w, at) && each_worth(w, terms_of(given), at, values) ==> worth(
                w,
                val.term,
                at,
                called(q, name, folded, args, values),
            ),
    ensures
        grew(
            start,
            now,
            reads(node),
            runs_of(node, start.reads.places),
            comes_to(node, val.term, None, start.reads.places),
        ),
        typed(start, node, val.ty, false),
        alone(start, node, val.term, None),
{
    let place = start.reads.places;
    let n = args.len() as int;
    assert(args.take(n) =~= args);
    let runs = runs_of(node, place);
    let fact = comes_to(node, val.term, None, place);
    let runs_first = args_runs(args, n, place, from);
    let fact_first = args_come(args, n, terms_of(given), place, from);
    lemma_call_meaning(arbitrary(), node, name, folded, args, Seq::empty(), place);
    assert forall|q: Asked, p: Seq<Value>|
        #![trigger runs(q, p)]
        p.len() == all_reads(args).len() && runs(q, p) implies runs_first(q, p) by {
        lemma_call_meaning(q, node, name, folded, args, p, place);
    }
    assert forall|q: Asked, w: World, here: Scope, p: Seq<Value>|
        #![trigger fact(q, w, here, p)]
        start.fits(q, w, here) && p.len() == all_reads(args).len() && fact_first(
            q,
            w,
            here,
            p,
        ) implies fact(q, w, here, p) by {
        lemma_call_meaning(q, node, name, folded, args, p, place);
        let values = all_worked(q, args, p);
        assert(each_worth(w, terms_of(given), here, values));
        assert(worth(w, val.term, here, called(q, name, folded, args, values)));
    }
    lemma_grew_so(start, now, all_reads(args), runs_first, fact_first, runs, fact);
    assert forall|q: Asked, w: World, at: Scope|
        #![trigger start.fits(q, w, at)]
        start.fits(q, w, at) implies val.ty == type_in(q, node) && !(start.reads.signs && may(
        q,
        node,
    )) by {
        lemma_call_meaning(q, node, name, folded, args, Seq::empty(), place);
    }
    if start.reads.script is None && !some_names(args) {
        assert forall|q: Asked, w: World, at: Scope|
            #![trigger start.fits(q, w, at)]
            start.fits(q, w, at) implies worth(w, val.term, at, worked(q, node, Seq::empty())) by {
            lemma_call_meaning(q, node, name, folded, args, Seq::empty(), place);
            let values = all_worked(q, args, Seq::empty());
            assert(each_worth(w, terms_of(given), at, values));
            assert(worth(w, val.term, at, called(q, name, folded, args, values)));
        }
    }
}

/// What the arguments come to is what `made` is asked of.
proof fn lemma_args_asked(
    start: Lower,
    now: Lower,
    args: Seq<Expr>,
    given: Seq<Val>,
    literals: Seq<Option<Literal>>,
    from: nat,
    q: Asked,
    w: World,
    at: Scope,
)
    requires
        args_done(start, now, args, given, from),
        given.len() == args.len(),
        literals.len() == args.len(),
        forall|i: int|
            0 <= i < args.len() ==> written(#[trigger] literals[i]) == literal_in(args[i]),
        start.fits(q, w, at),
    ensures
        args_are(q, args, given, literals),
        admits(w.module, w.env),
        q.env == w.env,
        q.own == w.module.tokenizers,
{
    assert forall|i: int| 0 <= i < args.len() implies given[i].ty == type_in(q, #[trigger] args[i])
        && written(literals[i]) == literal_in(args[i]) by {
        assert(written(literals[i]) == literal_in(args[i]));
        assert(given[i].ty == type_in(q, args[i]));
    }
}

/// A call that `made` gives a node.
proof fn lemma_call_made(
    start: Lower,
    now: Lower,
    node: Expr,
    args: Seq<Expr>,
    given: Seq<Val>,
    literals: Seq<Option<Literal>>,
    case: Case,
    from: nat,
    val: Val,
)
    requires
        node.says matches Says::Call { name, folded, args: a } && a@ == args && (calc_of(
            name@,
        ) is None || args.len() != 2) && case == (if folded {
            Case::Simple
        } else {
            Case::Exact
        }) && from == places_from(name@, args.len()) && val.ty == gives_of(name@) && says_call(
            name@,
            given,
            literals,
            case,
            val.term,
        ),
        args_done(start, now, args, given, from),
        given.len() == args.len(),
        literals.len() == args.len(),
        forall|i: int|
            0 <= i < args.len() ==> written(#[trigger] literals[i]) == literal_in(args[i]),
    ensures
        grew(
            start,
            now,
            reads(node),
            runs_of(node, start.reads.places),
            comes_to(node, val.term, None, start.reads.places),
        ),
        typed(start, node, val.ty, false),
        alone(start, node, val.term, None),
{
    let (name, folded) = match node.says {
        Says::Call { name, folded, .. } => (name@, folded),
        _ => (Seq::empty(), false),
    };
    assert forall|q: Asked, w: World, at: Scope, values: Seq<Value>|
        #![trigger each_worth(w, terms_of(given), at, values), called(q, name, folded, args, values)]
        start.fits(q, w, at) && each_worth(w, terms_of(given), at, values) implies worth(
        w,
        val.term,
        at,
        called(q, name, folded, args, values),
    ) by {
        lemma_args_asked(start, now, args, given, literals, from, q, w, at);
    }
    lemma_call_done(start, now, node, name, folded, args, given, from, val);
}

/// A call that its row, or a box, says.
proof fn lemma_call_boxed(
    start: Lower,
    now: Lower,
    node: Expr,
    args: Seq<Expr>,
    given: Seq<Val>,
    literals: Seq<Option<Literal>>,
    case: Case,
    from: nat,
    val: Val,
)
    requires
        node.says matches Says::Call { name, folded, args: a } && a@ == args && (calc_of(
            name@,
        ) is None || args.len() != 2) && case == (if folded {
            Case::Simple
        } else {
            Case::Exact
        }) && from == places_from(name@, args.len()) && val.ty == gives_of(name@) && boxed_by(
            name@,
            given,
            literals,
            case,
        ) && forall|w: World, at: Scope, values: Seq<Value>|
            #![trigger worth(w, val.term, at, row_value(w.env, boxed_name(name@, folded), values))]
            admits(w.module, w.env) && each_worth(w, terms_of(given), at, values) ==> worth(
                w,
                val.term,
                at,
                row_value(w.env, boxed_name(name@, folded), values),
            ),
        args_done(start, now, args, given, from),
        given.len() == args.len(),
        literals.len() == args.len(),
        forall|i: int|
            0 <= i < args.len() ==> written(#[trigger] literals[i]) == literal_in(args[i]),
    ensures
        grew(
            start,
            now,
            reads(node),
            runs_of(node, start.reads.places),
            comes_to(node, val.term, None, start.reads.places),
        ),
        typed(start, node, val.ty, false),
        alone(start, node, val.term, None),
{
    let (name, folded) = match node.says {
        Says::Call { name, folded, .. } => (name@, folded),
        _ => (Seq::empty(), false),
    };
    assert forall|q: Asked, w: World, at: Scope, values: Seq<Value>|
        #![trigger each_worth(w, terms_of(given), at, values), called(q, name, folded, args, values)]
        start.fits(q, w, at) && each_worth(w, terms_of(given), at, values) implies worth(
        w,
        val.term,
        at,
        called(q, name, folded, args, values),
    ) by {
        lemma_args_asked(start, now, args, given, literals, from, q, w, at);
        assert(called(q, name, folded, args, values) == row_value(
            q.env,
            boxed_name(name, folded),
            values,
        ));
        assert(worth(w, val.term, at, row_value(w.env, boxed_name(name, folded), values)));
    }
    lemma_call_done(start, now, node, name, folded, args, given, from, val);
}

// A call of arithmetic -------------------------------------------------------
/// A function of arithmetic has the name of none of the others.
pub(super) proof fn lemma_calculation_name(name: Seq<char>)
    requires
        calc_of(name) is Some,
    ensures
        name != "length"@,
        name != "indexOf"@,
        name != "concat"@,
        name != "string"@,
        name != "substring"@,
        name != "between"@,
        name != "number"@,
{
    reveal_strlit("length");
    reveal_strlit("indexOf");
    reveal_strlit("concat");
    reveal_strlit("string");
    reveal_strlit("substring");
    reveal_strlit("between");
    reveal_strlit("number");
    if name == "add"@ {
        reveal_strlit("add");
        assert("add"@.len() == 3);
    } else if name == "subtract"@ {
        reveal_strlit("subtract");
        assert("subtract"@.len() == 8);
    } else if name == "multiply"@ {
        reveal_strlit("multiply");
        assert("multiply"@.len() == 8);
    } else if name == "divide"@ {
        reveal_strlit("divide");
        assert("divide"@[0] != "length"@[0] && "divide"@[0] != "concat"@[0]);
        assert("divide"@[0] != "string"@[0] && "divide"@[0] != "number"@[0]);
    } else {
        reveal_strlit("modulo");
        assert(name == "modulo"@);
        assert("modulo"@[0] != "length"@[0] && "modulo"@[0] != "concat"@[0]);
        assert("modulo"@[0] != "string"@[0] && "modulo"@[0] != "number"@[0]);
    }
}

/// The fields of two arguments, one after the other.
proof fn lemma_two_reads(args: Seq<Expr>)
    requires
        args.len() == 2,
    ensures
        all_reads(args) == reads(args[0]) + reads(args[1]),
{
    let first = args.drop_last();
    let none = Seq::<Expr>::empty();
    assert(first.drop_last() =~= none);
    assert(first.last() == args[0] && args.last() == args[1]);
    assert(all_reads(none) =~= Seq::<(Seq<char>, bool)>::empty());
    assert(all_reads(first) =~= reads(args[0]));
    assert(all_reads(args) =~= reads(args[0]) + reads(args[1]));
}

/// Whether one of two arguments names a field, and what each may carry.
proof fn lemma_two_names(q: Asked, args: Seq<Expr>)
    requires
        args.len() == 2,
    ensures
        some_names(args) == (names_a_field(args[0]) || names_a_field(args[1])),
        may_each_of(q, args) == seq![may(q, args[0]), may(q, args[1])],
{
    let first = args.drop_last();
    let none = Seq::<Expr>::empty();
    assert(first.drop_last() =~= none);
    assert(first.last() == args[0] && args.last() == args[1]);
    assert(!some_names(none));
    assert(some_names(first) == names_a_field(args[0]));
    assert(may_each_of(q, none) =~= Seq::<bool>::empty());
    assert(may_each_of(q, first) =~= seq![may(q, args[0])]);
    assert(may_each_of(q, args) =~= seq![may(q, args[0]), may(q, args[1])]);
}

/// The values of the arguments before the last, and then its own.
pub(super) proof fn lemma_all_worked_step(q: Asked, of: Seq<Expr>, p: Seq<Value>)
    requires
        of.len() > 0,
    ensures
        all_worked(q, of, p) == all_worked(
            q,
            of.drop_last(),
            p.take(all_reads(of.drop_last()).len() as int),
        ).push(worked(q, of.last(), p.skip(all_reads(of.drop_last()).len() as int))),
{
}

/// The values of two arguments, each from its own picks.
pub(super) proof fn lemma_two_values(q: Asked, args: Seq<Expr>, p: Seq<Value>)
    requires
        args.len() == 2,
    ensures
        all_worked(q, args, p) == seq![
            worked(q, args[0], p.take(reads(args[0]).len() as int)),
            worked(q, args[1], p.skip(reads(args[0]).len() as int)),
        ],
{
    hide(worked);
    let k = reads(args[0]).len() as int;
    let first = args.drop_last();
    let none = first.drop_last();
    let one = p.take(k);
    assert(first.last() == args[0] && args.last() == args[1]);
    assert(none.len() == 0);
    assert(all_reads(none) =~= Seq::<(Seq<char>, bool)>::empty());
    assert(all_reads(first) =~= reads(args[0]));
    assert(one.skip(0) =~= one);
    lemma_all_worked_step(q, args, p);
    lemma_all_worked_step(q, first, one);
    lemma_no_worked(q, none, one.take(0));
    assert(all_worked(q, first, one).len() == 1);
    assert(all_worked(q, args, p) =~= seq![worked(q, args[0], one), worked(q, args[1], p.skip(k))]);
}

/// No arguments have no values.
proof fn lemma_no_worked(q: Asked, of: Seq<Expr>, p: Seq<Value>)
    requires
        of.len() == 0,
    ensures
        all_worked(q, of, p) == Seq::<Value>::empty(),
{
}

/// The signs of the arguments before the last, and then its own.
proof fn lemma_minus_each_step(q: Asked, of: Seq<Expr>, p: Seq<Value>)
    requires
        of.len() > 0,
    ensures
        minus_each_of(q, of, p) == minus_each_of(
            q,
            of.drop_last(),
            p.take(all_reads(of.drop_last()).len() as int),
        ).push(minus(q, of.last(), p.skip(all_reads(of.drop_last()).len() as int))),
{
}

/// No arguments have no signs.
proof fn lemma_no_minus(q: Asked, of: Seq<Expr>, p: Seq<Value>)
    requires
        of.len() == 0,
    ensures
        minus_each_of(q, of, p) == Seq::<bool>::empty(),
{
}

/// The signs of two arguments.
proof fn lemma_two_signs(q: Asked, args: Seq<Expr>, p: Seq<Value>)
    requires
        args.len() == 2,
    ensures
        minus_each_of(q, args, p) == seq![
            minus(q, args[0], p.take(reads(args[0]).len() as int)),
            minus(q, args[1], p.skip(reads(args[0]).len() as int)),
        ],
{
    hide(minus);
    let k = reads(args[0]).len() as int;
    let first = args.drop_last();
    let none = first.drop_last();
    let one = p.take(k);
    assert(first.last() == args[0] && args.last() == args[1]);
    assert(none.len() == 0);
    assert(all_reads(none) =~= Seq::<(Seq<char>, bool)>::empty());
    assert(all_reads(first) =~= reads(args[0]));
    assert(one.skip(0) =~= one);
    lemma_minus_each_step(q, args, p);
    lemma_minus_each_step(q, first, one);
    lemma_no_minus(q, none, one.take(0));
    assert(minus_each_of(q, first, one).len() == 1);
    assert(minus_each_of(q, args, p) =~= seq![
        minus(q, args[0], one),
        minus(q, args[1], p.skip(k)),
    ]);
}

/// Whether one of two arguments stops the script.
proof fn lemma_two_stops(q: Asked, args: Seq<Expr>, p: Seq<Value>, place: bool)
    requires
        args.len() == 2,
    ensures
        some_argument_stops(q, args, p, place, 2) == (stops(
            q,
            args[0],
            p.take(reads(args[0]).len() as int),
            place,
        ) || stops(q, args[1], p.skip(reads(args[0]).len() as int), place)),
{
    let k = reads(args[0]).len() as int;
    let first = args.drop_last();
    let none = Seq::<Expr>::empty();
    let one = p.take(k);
    assert(first.drop_last() =~= none);
    assert(first.last() == args[0] && args.last() == args[1]);
    assert(all_reads(none) =~= Seq::<(Seq<char>, bool)>::empty());
    assert(all_reads(first) =~= reads(args[0]));
    assert(one.take(0) =~= Seq::<Value>::empty());
    assert(one.skip(0) =~= one);
    assert(!some_argument_stops(q, none, one.take(0), place, 2));
    assert(some_argument_stops(q, first, one, place, 2) == stops(q, args[0], one, place));
}

/// What a call of two numbers reads, and what type it is.
pub(super) proof fn lemma_calculation_shape(q: Asked, of: Expr, calc: Calc, args: Seq<Expr>)
    requires
        of.says matches Says::Call { name, args: a, .. } && calc_of(name@) == Some(calc) && a@
            == args,
        args.len() == 2,
    ensures
        literal_in(of) is None,
        reads(of) == reads(args[0]) + reads(args[1]),
        names_a_field(of) == (names_a_field(args[0]) || names_a_field(args[1])),
        type_in(q, of) == numeric(type_in(q, args[0]), type_in(q, args[1])),
        may(q, of) == may_after(
            calc,
            may(q, args[0]),
            may(q, args[1]),
            literal_in(args[0]),
            literal_in(args[1]),
            type_in(q, of),
        ),
{
    let name = match of.says {
        Says::Call { name, .. } => name@,
        _ => Seq::empty(),
    };
    lemma_calculation_name(name);
    lemma_two_reads(args);
    lemma_two_names(q, args);
}

/// What a call of two numbers computes.
pub(super) proof fn lemma_calculation_value(
    q: Asked,
    of: Expr,
    calc: Calc,
    args: Seq<Expr>,
    p: Seq<Value>,
)
    requires
        of.says matches Says::Call { name, args: a, .. } && calc_of(name@) == Some(calc) && a@
            == args,
        args.len() == 2,
    ensures
        worked(q, of, p) == combined(
            q,
            calc,
            worked(q, args[0], p.take(reads(args[0]).len() as int)),
            worked(q, args[1], p.skip(reads(args[0]).len() as int)),
            type_in(q, args[0]),
            type_in(q, args[1]),
            args[1],
        ),
{
    hide(called);
    hide(combined);
    hide(type_in);
    let name = match of.says {
        Says::Call { name, .. } => name@,
        _ => Seq::empty(),
    };
    lemma_calculation_name(name);
    lemma_two_values(q, args, p);
}

/// Where a call of two numbers stops the script.
pub(super) proof fn lemma_calculation_stops(
    q: Asked,
    of: Expr,
    calc: Calc,
    args: Seq<Expr>,
    p: Seq<Value>,
    place: bool,
)
    requires
        of.says matches Says::Call { name, args: a, .. } && calc_of(name@) == Some(calc) && a@
            == args,
        args.len() == 2,
    ensures
        stops(q, of, p, place) == (stops(q, args[0], p.take(reads(args[0]).len() as int), place)
            || stops(q, args[1], p.skip(reads(args[0]).len() as int), place)),
{
    let name = match of.says {
        Says::Call { name, .. } => name@,
        _ => Seq::empty(),
    };
    lemma_calculation_name(name);
    assert(places_from(name, args.len()) == 2);
    lemma_two_stops(q, args, p, place);
}

/// The sign of a call of two numbers.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_calculation_sign(
    q: Asked,
    of: Expr,
    calc: Calc,
    args: Seq<Expr>,
    p: Seq<Value>,
)
    requires
        of.says matches Says::Call { name, args: a, .. } && calc_of(name@) == Some(calc) && a@
            == args,
        args.len() == 2,
    ensures
        minus(q, of, p) == minus_after(
            q,
            calc,
            minus(q, args[0], p.take(reads(args[0]).len() as int)),
            minus(q, args[1], p.skip(reads(args[0]).len() as int)),
            may_write(
                calc,
                may(q, args[0]),
                may(q, args[1]),
                literal_in(args[0]),
                literal_in(args[1]),
            ),
            type_in(q, of),
            worked(q, of, p),
        ),
{
    lemma_two_names(q, args);
    lemma_two_signs(q, args, p);
}

/// The term and the sign of a call of two numbers, where its arguments are what
/// they say.
proof fn lemma_calculated(
    start: Lower,
    now: Lower,
    node: Expr,
    calc: Calc,
    args: Seq<Expr>,
    left: Number,
    right: Number,
    literals: Seq<Option<Literal>>,
    r: Number,
    q: Asked,
    w: World,
    here: Scope,
    p: Seq<Value>,
)
    requires
        node.says matches Says::Call { name, args: a, .. } && calc_of(name@) == Some(calc) && a@
            == args,
        args.len() == 2,
        start.fits(q, w, here),
        now.fits(q, w, here),
        now.reads.signs == start.reads.signs,
        ({
            let k = reads(args[0]).len() as int;
            let (one, two) = (p.take(k), p.skip(k));
            &&& worth(w, left.val.term, here, worked(q, args[0], one))
            &&& left.sign matches Some(s) ==> worth(w, s, here, sign_value(minus(q, args[0], one)))
            &&& worth(w, right.val.term, here, worked(q, args[1], two))
            &&& right.sign matches Some(s) ==> worth(w, s, here, sign_value(minus(q, args[1], two)))
        }),
        plainly(left.val.term.formal()),
        plainly(right.val.term.formal()),
        left.val.ty == type_in(q, args[0]),
        right.val.ty == type_in(q, args[1]),
        (left.sign is Some) == (start.reads.signs && may(q, args[0])),
        (right.sign is Some) == (start.reads.signs && may(q, args[1])),
        literals.len() == 2,
        written(literals[0]) == literal_in(args[0]),
        written(literals[1]) == literal_in(args[1]),
        r.val.ty == numeric(left.val.ty, right.val.ty),
        r.sign is Some <==> now.reads.signs && may_after(
            calc,
            left.sign is Some,
            right.sign is Some,
            written(literals[0]),
            written(literals[1]),
            r.val.ty,
        ),
        operates(now, calc, left, right, literals, r),
    ensures
        worth(w, r.val.term, here, worked(q, node, p)),
        r.sign matches Some(s) ==> worth(w, s, here, sign_value(minus(q, node, p))),
{
    let x = args[0];
    let y = args[1];
    let k = reads(x).len() as int;
    let (one, two) = (p.take(k), p.skip(k));
    let (wx, wy) = (worked(q, x, one), worked(q, y, two));
    let signs = start.reads.signs;
    lemma_calculation_shape(q, node, calc, args);
    lemma_calculation_value(q, node, calc, args, p);
    lemma_calculation_sign(q, node, calc, args, p);
    if signs && !may(q, x) {
        lemma_unsigned(q, x, one);
    }
    if signs && !may(q, y) {
        lemma_unsigned(q, y, two);
    }
    if let Some(l) = literals[0] {
        assert(literal_in(x) == Some(l.means()));
        assert(wx == itself(l.means()));
        assert(may(q, x) == (wx == Value::Real(0x8000_0000_0000_0000u64)));
    }
    if let Some(l) = literals[1] {
        assert(literal_in(y) == Some(l.means()));
        assert(wy == itself(l.means()));
        assert(may(q, y) == (wy == Value::Real(0x8000_0000_0000_0000u64)));
    }
    lemma_side(q, w, here, left, literals[0], x, wx, minus(q, x, one), signs, may(q, x));
    lemma_side(q, w, here, right, literals[1], y, wy, minus(q, y, two), signs, may(q, y));
    let under_a = under_of(left, literals[0], w, wx, minus(q, x, one), signs);
    let under_b = under_of(right, literals[1], w, wy, minus(q, y, two), signs);
    assert(sides(w, here, left, right, literals, wx, wy, under_a, under_b));
    let v = combined(q, calc, wx, wy, left.val.ty, right.val.ty, y);
    assert(worked(q, node, p) == v);
    assert(worth(w, r.val.term, here, v));
    if r.sign is Some {
        assert(under_a == minus(q, x, one) && under_b == minus(q, y, two));
    }
}

/// A call of two numbers.
proof fn lemma_call_calculates(
    start: Lower,
    mid: Lower,
    now: Lower,
    node: Expr,
    calc: Calc,
    args: Seq<Expr>,
    left: Number,
    right: Number,
    literals: Seq<Option<Literal>>,
    r: Number,
)
    requires
        node.says matches Says::Call { name, args: a, .. } && calc_of(name@) == Some(calc) && a@
            == args,
        args.len() == 2,
        grew(
            start,
            mid,
            reads(args[0]),
            runs_of(args[0], start.reads.places),
            comes_to(args[0], left.val.term, left.sign, start.reads.places),
        ),
        typed(start, args[0], left.val.ty, left.sign is Some),
        alone(start, args[0], left.val.term, left.sign),
        grew(
            mid,
            now,
            reads(args[1]),
            runs_of(args[1], mid.reads.places),
            comes_to(args[1], right.val.term, right.sign, mid.reads.places),
        ),
        typed(mid, args[1], right.val.ty, right.sign is Some),
        alone(mid, args[1], right.val.term, right.sign),
        plainly(left.val.term.formal()),
        plainly(right.val.term.formal()),
        literals.len() == 2,
        written(literals[0]) == literal_in(args[0]),
        written(literals[1]) == literal_in(args[1]),
        r.val.ty == numeric(left.val.ty, right.val.ty),
        r.sign is Some <==> now.reads.signs && may_after(
            calc,
            left.sign is Some,
            right.sign is Some,
            written(literals[0]),
            written(literals[1]),
            r.val.ty,
        ),
        operates(now, calc, left, right, literals, r),
    ensures
        grew(
            start,
            now,
            reads(node),
            runs_of(node, start.reads.places),
            comes_to(node, r.val.term, r.sign, start.reads.places),
        ),
        typed(start, node, r.val.ty, r.sign is Some),
        alone(start, node, r.val.term, r.sign),
{
    let x = args[0];
    let y = args[1];
    let k = reads(x).len() as int;
    let place = start.reads.places;
    assert(mid.reads.places == place && mid.reads.signs == start.reads.signs);
    assert(now.reads.signs == start.reads.signs);
    assert forall|q: Asked, w: World, at: Scope| #[trigger]
        mid.fits(q, w, at) == start.fits(q, w, at) by {}
    assert forall|q: Asked, w: World, at: Scope| #[trigger]
        now.fits(q, w, at) == start.fits(q, w, at) by {}
    lemma_calculation_shape(arbitrary(), node, calc, args);
    let runs = runs_of(node, place);
    let fact = comes_to(node, r.val.term, r.sign, place);
    let runs_one = runs_of(x, place);
    let fact_one = comes_to(x, left.val.term, left.sign, place);
    let runs_two = runs_of(y, mid.reads.places);
    let fact_two = comes_to(y, right.val.term, right.sign, mid.reads.places);
    assert forall|q: Asked, p: Seq<Value>|
        #![trigger runs(q, p)]
        p.len() == reads(x).len() + reads(y).len() && runs(q, p) implies runs_one(q, p.take(k))
        && runs_two(q, p.skip(k)) by {
        lemma_calculation_stops(q, node, calc, args, p, place);
    }
    assert forall|q: Asked, w: World, here: Scope, p: Seq<Value>|
        #![trigger fact(q, w, here, p)]
        start.fits(q, w, here) && p.len() == reads(x).len() + reads(y).len() && fact_one(
            q,
            w,
            here,
            p.take(k),
        ) && fact_two(q, w, here, p.skip(k)) implies fact(q, w, here, p) by {
        assert(mid.fits(q, w, here) && now.fits(q, w, here));
        lemma_calculation_stops(q, node, calc, args, p, place);
        lemma_calculated(start, now, node, calc, args, left, right, literals, r, q, w, here, p);
    }
    lemma_grew_more(
        start,
        mid,
        now,
        reads(x),
        reads(y),
        runs_one,
        fact_one,
        runs_two,
        fact_two,
        runs,
        fact,
    );
    assert forall|q: Asked, w: World, at: Scope|
        #![trigger start.fits(q, w, at)]
        start.fits(q, w, at) implies r.val.ty == type_in(q, node) && (r.sign is Some) == (
    start.reads.signs && may(q, node)) by {
        assert(mid.fits(q, w, at));
        lemma_calculation_shape(q, node, calc, args);
    }
    if start.reads.script is None && !names_a_field(node) {
        assert(mid.reads.script is None);
        lemma_no_reads(x);
        lemma_no_reads(y);
        assert forall|q: Asked, w: World, at: Scope|
            #![trigger start.fits(q, w, at)]
            start.fits(q, w, at) implies worth(w, r.val.term, at, worked(q, node, Seq::empty()))
            && (r.sign matches Some(s) ==> worth(
            w,
            s,
            at,
            sign_value(minus(q, node, Seq::empty())),
        )) by {
            assert(mid.fits(q, w, at) && now.fits(q, w, at));
            let none = Seq::<Value>::empty();
            assert(none.take(k) =~= none);
            assert(none.skip(k) =~= none);
            lemma_calculated(
                start,
                now,
                node,
                calc,
                args,
                left,
                right,
                literals,
                r,
                q,
                w,
                at,
                none,
            );
        }
    }
}

} // verus!
