//! The key test of `match()` and the filter of `!match()`.
//!
//! What is proved: for a row of the table and the value passed in, both one
//! string, the test is true exactly when the value meets the row's cell as the
//! meaning of `match()` says ([`meets_cell`]): both are there and hold one
//! text, "exact string matching" (functions-match). And a filter by what
//! `no_hit` makes keeps exactly the rows without the mark of a row found, in
//! their order ([`lemma_unmet_rows`]). The apply over the reference that sets
//! the mark is not proved.

use opentide_core::ByteSpan;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::meaning::{Asked, open_name};
#[cfg(verus_keep_ghost)]
use super::passing::{asked_for, in_case, lemma_case_taken};
#[cfg(verus_keep_ghost)]
use super::patterns::open_case;
#[cfg(verus_keep_ghost)]
use crate::form::Choice;
#[cfg(verus_keep_ghost)]
use crate::told::second;
#[cfg(verus_keep_ghost)]
use crate::words::Case;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::taken;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Scope, Stop, Table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::compare;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, column, lemma_one_is_settled, one};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::Case as Folding;

use super::Lowerer;
use super::compared::text_test;
#[cfg(verus_keep_ghost)]
use super::compared::{as_texts, lemma_one_passes, lemma_read_as};
#[cfg(verus_keep_ghost)]
use super::seen::one_string;
#[cfg(verus_keep_ghost)]
use super::stages::joins::{Mode, meets_cell, stars};
#[cfg(verus_keep_ghost)]
use crate::called::{
    calls, comes_out, lemma_arguments_give, lemma_call_gives, lemma_called, lemma_calls,
    lemma_option,
};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Op, Predicate, Term};
#[cfg(verus_keep_ghost)]
use crate::made::Reads as _;
#[cfg(verus_keep_ghost)]
use crate::made::{call_json, each, put_in};
#[cfg(verus_keep_ghost)]
use crate::made::{op_says, says, says_term};
use crate::placed;
use crate::tested::{How as Put, tested};
#[cfg(verus_keep_ghost)]
use crate::tested::{asking, lemma_made_so_tells, made_so, passes};
#[cfg(verus_keep_ghost)]
use crate::told::fields::lemma_param_gives;
#[cfg(verus_keep_ghost)]
use crate::told::kept;
#[cfg(verus_keep_ghost)]
use crate::told::lemma_text_worth;
#[cfg(verus_keep_ghost)]
use crate::told::rows::{lemma_filter_within, within};
#[cfg(verus_keep_ghost)]
#[cfg(verus_keep_ghost)]
use crate::told::{gives, lemma_plain_gives, tells, true_when, worth};
#[cfg(verus_keep_ghost)]
use crate::told::{lemma_not_tells, lemma_present_tells, there};
#[cfg(verus_keep_ghost)]
use crate::words::As;
use crate::words::Truth;
use crate::words::Wildcards as Stars;
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::get;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Fate;
#[cfg(verus_keep_ghost)]
use opentide_semantics::form;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{
    alike, call, function, group_text, some_list, some_missing, swapped,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::as_text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::table;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::pieces;
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::Wildcards;

verus! {

/// What a row of a table holds in a column.
pub open spec fn cell_of(row: opentide_semantics::value::Record, name: Text) -> Value {
    one(column(Value::Map(row), name))
}

/// Two strings compared as texts are equal exactly when the value meets the
/// cell.
proof fn lemma_exact_compare(e: Env, own: Map<Text, Text>, cell: Value, v: Value)
    requires
        one_string(cell),
        one_string(v),
    ensures
        (compare(e, own, asking(means::Op::Eq, Folding::Exact, Some(As::Str)), cell, v) is True)
            == meets_cell(Mode::Exact, Folding::Exact, v, cell),
{
    hide(opentide_semantics::text::read_number);
    lemma_one_is_settled(cell);
    lemma_one_is_settled(v);
    reveal(compare);
}

/// A test that is made so tells whether the value meets the cell.
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
proof fn lemma_key_tells(
    w: World,
    p: means::Predicate,
    s: Scope,
    of: Term,
    value: Term,
    all: Seq<Term>,
    param: Text,
    name: Text,
    v: Value,
)
    requires
        made_so(p, of, Op::Eq(None), all, as_texts(false, Truth::False)),
        all == seq![value],
        forall|x: means::Term| #[trigger]
            says_term(of.formal(), x) ==> x == means::Term::Field(name, None),
        forall|x: means::Term| #[trigger]
            says_term(value.formal(), x) ==> x == means::Term::Param(param),
        s.params.contains_pair(param, v),
        one_string(v),
        one_string(cell_of(s.row, name)),
    ensures
        tells(w, p, s, meets_cell(Mode::Exact, Folding::Exact, v, cell_of(s.row, name))),
{
    let cell = cell_of(s.row, name);
    assert forall|x: means::Term| #[trigger] says_term(of.formal(), x) implies gives(
        w,
        x,
        s,
        cell,
    ) by {
        lemma_plain_gives(w, x, s, cell);
    }
    assert(worth(w, of, s, cell));
    assert forall|x: means::Term| #[trigger] says_term(value.formal(), x) implies gives(
        w,
        x,
        s,
        v,
    ) by {
        lemma_param_gives(w, param, s, v);
    }
    assert(worth(w, value, s, v));
    let list = seq![v];
    assert forall|i: int| 0 <= i < all.len() implies worth(w, #[trigger] all[i], s, list[i]) by {}
    let t = p->Test_0;
    lemma_read_as(Op::Eq(None), t);
    lemma_made_so_tells(w, p, of, Op::Eq(None), all, as_texts(false, Truth::False), s, cell, list);
    lemma_one_passes(
        w.env,
        w.module.tokenizers,
        means::Op::Eq,
        Folding::Exact,
        as_texts(false, Truth::False),
        cell,
        v,
    );
    lemma_exact_compare(w.env, w.module.tokenizers, cell, v);
}

/// Whether the test stands where `v` is passed in as `param`.
pub open spec fn passed_to(w: World, s: Scope, param: Text, v: Value) -> bool {
    s.params.contains_pair(param, v)
}

/// How a cell is compared: the `mode` and `ignoreCase` of the call.
#[cfg(verus_keep_ghost)]
pub ghost struct How {
    pub mode: Mode,
    pub ignore: bool,
}

/// The mode that a step's two switches say: "string" without either.
pub open spec fn mode_of(cidr: bool, glob: bool) -> Mode {
    if glob {
        Mode::Glob
    } else if cidr {
        Mode::Cidr
    } else {
        Mode::Exact
    }
}

/// `match()` without either parameter.
pub open spec fn exact() -> How {
    How { mode: Mode::Exact, ignore: false }
}

/// The folding of a comparison in a run: none, or A to Z, or all of Unicode (the open
/// `cql:ignore_case`), as `ignoring_case` of the meaning has it.
pub open spec fn folding(h: How, env: Env) -> Folding {
    if !h.ignore {
        Folding::Exact
    } else if second(env, "cql:ignore_case"@) {
        Folding::Simple
    } else {
        Folding::Ascii
    }
}

/// Whether a predicate is true of a row exactly when the value passed in as
/// `param` meets the row's cell in the column `name` as `h` says, both one string.
#[verifier::opaque]
pub open spec fn keys_as(h: How, r: Predicate, param: Text, name: Text) -> bool {
    forall|w: World, s: Scope, v: Value|
        #![trigger passed_to(w, s, param, v)]
        passed_to(w, s, param, v) && one_string(v) && one_string(cell_of(s.row, name))
            ==> true_when(w, r, s, meets_cell(h.mode, folding(h, w.env), v, cell_of(s.row, name)))
}

/// [`keys_as`] of a call without `mode` and `ignoreCase`.
pub open spec fn keys_alike(r: Predicate, param: Text, name: Text) -> bool {
    keys_as(exact(), r, param, name)
}

/// [`keys_as`] of `ignoreCase=true`.
pub open spec fn keys_folded(r: Predicate, param: Text, name: Text) -> bool {
    keys_as(How { mode: Mode::Exact, ignore: true }, r, param, name)
}

/// The same of every scope, for the predicate that holds the test.
proof fn lemma_key_tested(
    r: Predicate,
    test: Predicate,
    of: Term,
    value: Term,
    all: Seq<Term>,
    param: Text,
    name: Text,
)
    requires
        forall|p: means::Predicate| #[trigger]
            says(test.formal(), p) ==> made_so(
                p,
                of,
                Op::Eq(None),
                all,
                as_texts(false, Truth::False),
            ),
        forall|p: means::Predicate| #[trigger] says(r.formal(), p) ==> says(test.formal(), p),
        all == seq![value],
        forall|x: means::Term| #[trigger]
            says_term(of.formal(), x) ==> x == means::Term::Field(name, None),
        forall|x: means::Term| #[trigger]
            says_term(value.formal(), x) ==> x == means::Term::Param(param),
    ensures
        keys_alike(r, param, name),
{
    hide(meets_cell);
    hide(made_so);
    reveal(keys_as);
    assert forall|w: World, s: Scope, v: Value|
        #![trigger passed_to(w, s, param, v)]
        passed_to(w, s, param, v) && one_string(v) && one_string(
            cell_of(s.row, name),
        ) implies true_when(
        w,
        r,
        s,
        meets_cell(Mode::Exact, Folding::Exact, v, cell_of(s.row, name)),
    ) by {
        let holds = meets_cell(Mode::Exact, Folding::Exact, v, cell_of(s.row, name));
        assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(
            w,
            p,
            s,
            holds,
        ) by {
            assert(says(test.formal(), p));
            lemma_key_tells(w, p, s, of, value, all, param, name, v);
        }
    }
}

// ---- The pattern of a cell in `mode=glob`
/// A text with each backslash written twice.
pub open spec fn doubled(p: Text) -> Text
    decreases p.len(),
{
    if p.len() == 0 {
        Seq::empty()
    } else if p[0] == '\\' {
        seq!['\\', '\\'] + doubled(p.skip(1))
    } else {
        seq![p[0]] + doubled(p.skip(1))
    }
}

/// No longer start of a text is one character.
proof fn lemma_longer_unlike(s: Text, v: Text, n: nat)
    requires
        v.len() == 1,
        n > 1,
    ensures
        alike(s, v, Folding::Exact, n) is None,
    decreases s.len() + 1 - n,
{
    reveal_with_fuel(alike, 2);
    if n <= s.len() {
        assert(s.take(n as int).len() != v.len());
        lemma_longer_unlike(s, v, n + 1);
    }
}

/// What `replace` makes of a cell has each backslash twice.
proof fn lemma_replaced_doubles(p: Text)
    ensures
        swapped(p, seq!['\\'], seq!['\\', '\\'], Folding::Exact, false) == doubled(p),
    decreases p.len(),
{
    let one_ = seq!['\\'];
    reveal_with_fuel(swapped, 2);
    reveal_with_fuel(doubled, 2);
    reveal_with_fuel(alike, 2);
    if p.len() == 0 {
        assert(p =~= doubled(p));
        return;
    }
    lemma_replaced_doubles(p.skip(1));
    if p[0] == '\\' {
        assert(p.take(1) =~= one_);
    } else {
        assert(p.take(1) != one_) by {
            assert(p.take(1)[0] == p[0]);
        }
        lemma_longer_unlike(p, one_, 2);
    }
    assert(swapped(p, one_, seq!['\\', '\\'], Folding::Exact, false) =~= doubled(p));
}

/// A glob of a plan reads such a text as the pattern that `match()` reads the cell as.
pub proof fn lemma_doubled_pieces(p: Text, case: Folding)
    ensures
        pieces(doubled(p), Wildcards::Star, case) == stars(case, p),
    decreases p.len(),
{
    reveal_with_fuel(pieces, 2);
    reveal_with_fuel(doubled, 2);
    if p.len() == 0 {
        assert(pieces(doubled(p), Wildcards::Star, case) =~= stars(case, p));
        return;
    }
    let rest = p.skip(1);
    lemma_doubled_pieces(rest, case);
    let q = doubled(p);
    if p[0] == '\\' {
        assert(q.skip(2) =~= doubled(rest));
        assert(q[0] == '\\' && q[1] == '\\');
    } else {
        assert(q.skip(1) =~= doubled(rest));
        assert(q[0] == p[0]);
    }
    assert(pieces(q, Wildcards::Star, case) =~= stars(case, p));
}

/// What the plan makes of a cell: the text of it with each backslash twice.
spec fn made_doubled(v: Value) -> Value {
    match as_text(v) {
        Some(s) => Value::Str(doubled(s)),
        None => Value::Missing,
    }
}

/// The function that the plan's `replace` is.
spec fn doubling() -> means::Function {
    means::Function::Replace {
        dialect: None,
        case: means::Choice::Set(Folding::Exact),
        first: means::Choice::Set(false),
    }
}

/// The call is read as that.
proof fn lemma_doubling_read(j: formal::Json, args: formal::Json, deep: nat, f: means::Function)
    requires
        calls(j, "replace"@, args),
        get(j, "case"@) == Some(formal::Json::Str("exact"@)),
        get(j, "dialect"@) is None,
        get(j, "flags"@) is None,
        get(j, "first"@) is None,
        form::function_form(form::readers(deep), j) == Some(f),
    ensures
        f == doubling(),
{
    letters!["lower" "upper" "length" "substring" "concat" "trim" "replace" "dialect" "case" "flags" "first" "exact"];
    reveal(form::function_form);
    reveal(form::replace_form);
    Folding::Exact.lemma_reads();
    assert(Folding::Exact.formal() == formal::Json::Str("exact"@));
}

/// It gives that.
proof fn lemma_doubling_comes(e: Env, v: Value)
    requires
        one_string(v),
    ensures
        comes_out(
            e,
            doubling(),
            seq![v, Value::Str(seq!['\\']), Value::Str(seq!['\\', '\\'])],
            made_doubled(v),
        ),
{
    let values = seq![v, Value::Str(seq!['\\']), Value::Str(seq!['\\', '\\'])];
    let to = made_doubled(v);
    if as_text(v) is Some {
        lemma_replaced_doubles(as_text(v)->0);
    }
    assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
        call(e, doubling(), values, false, inner) == Ok::<Value, Stop>(to) by {
        reveal(call);
        let args = values.map_values(|v: Value| one(v));
        assert(args =~= values);
        if v is Missing {
            assert(args[0] is Missing);
            assert(some_missing(args));
        } else {
            assert(!some_missing(args));
            assert(!some_list(args, 0));
            reveal(function);
            assert(group_text(as_text(args[1])) == seq!['\\']);
            assert(group_text(as_text(args[2])) == seq!['\\', '\\']);
        }
    }
}

/// An address of text passes the glob of a cell's doubled text exactly when it meets
/// the cell.
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
proof fn lemma_glob_passes(e: Env, own: Map<Text, Text>, case: Folding, v: Value, cell: Value)
    requires
        one_string(v),
        one_string(cell),
    ensures
        (compare(
            e,
            own,
            asking(means::Op::Glob(means::Choice::Set(Wildcards::Star)), case, Some(As::Str)),
            v,
            made_doubled(cell),
        ) is True) == meets_cell(Mode::Glob, case, v, cell),
{
    hide(opentide_semantics::text::glob);
    hide(opentide_semantics::text::pieces);
    hide(opentide_semantics::text::fold);
    lemma_one_is_settled(cell);
    lemma_one_is_settled(v);
    assert(one(v) == v && one(cell) == cell);
    if as_text(cell) is Some {
        lemma_doubled_pieces(as_text(cell)->0, case);
    }
    reveal(compare);
    reveal(opentide_semantics::test::on_texts);
}

/// The glob of a cell's doubled text tells whether the value meets the cell.
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
proof fn lemma_glob_tested(
    r: Predicate,
    test: Predicate,
    of: Term,
    value: Term,
    all: Seq<Term>,
    letters: Choice<Case>,
    ignore: bool,
    param: Text,
    name: Text,
)
    requires
        in_case(letters, ignore),
        forall|p: means::Predicate| #[trigger]
            says(test.formal(), p) ==> made_so(
                p,
                of,
                Op::Glob(letters, crate::words::Wildcards::Star),
                all,
                as_texts(false, Truth::False),
            ),
        forall|p: means::Predicate| #[trigger] says(r.formal(), p) ==> says(test.formal(), p),
        all == seq![value],
        forall|x: means::Term| #[trigger]
            says_term(of.formal(), x) ==> x == means::Term::Param(param),
        forall|w: World, s: Scope|
            one_string(cell_of(s.row, name)) ==> #[trigger] worth(
                w,
                value,
                s,
                made_doubled(cell_of(s.row, name)),
            ),
    ensures
        keys_as(How { mode: Mode::Glob, ignore }, r, param, name),
{
    hide(meets_cell);
    hide(made_doubled);
    reveal(keys_as);
    let h = How { mode: Mode::Glob, ignore };
    assert forall|w: World, s: Scope, v: Value|
        #![trigger passed_to(w, s, param, v)]
        passed_to(w, s, param, v) && one_string(v) && one_string(
            cell_of(s.row, name),
        ) implies true_when(
        w,
        r,
        s,
        meets_cell(h.mode, folding(h, w.env), v, cell_of(s.row, name)),
    ) by {
        let cell = cell_of(s.row, name);
        let holds = meets_cell(h.mode, folding(h, w.env), v, cell);
        assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(
            w,
            p,
            s,
            holds,
        ) by {
            assert(says(test.formal(), p));
            let made = made_doubled(cell);
            assert(worth(w, value, s, made));
            assert forall|x: means::Term| #[trigger] says_term(of.formal(), x) implies gives(
                w,
                x,
                s,
                v,
            ) by {
                lemma_param_gives(w, param, s, v);
            }
            assert(worth(w, of, s, v));
            let list = seq![made];
            assert forall|i: int| 0 <= i < all.len() implies worth(
                w,
                #[trigger] all[i],
                s,
                list[i],
            ) by {}
            let op = Op::Glob(letters, crate::words::Wildcards::Star);
            lemma_made_so_tells(w, p, of, op, all, as_texts(false, Truth::False), s, v, list);
            let t = p->Test_0;
            let q: Asked = Asked { env: w.env, ..arbitrary::<Asked>() };
            assert(asked_for(op, letters, true));
            lemma_case_taken(op, letters, true, ignore, t, q);
            reveal_strlit("cql:");
            reveal_strlit("ignore_case");
            reveal_strlit("cql:ignore_case");
            assert(open_name("ignore_case"@) =~= "cql:ignore_case"@);
            assert(taken(w.env, t.case) == folding(h, w.env));
            assert(one_string(made)) by {
                reveal(made_doubled);
            }
            lemma_one_passes(
                w.env,
                w.module.tokenizers,
                t.op,
                folding(h, w.env),
                as_texts(false, Truth::False),
                v,
                made,
            );
            lemma_glob_passes(w.env, w.module.tokenizers, folding(h, w.env), v, cell);
        }
    }
}

// ---- A key in `ignoreCase=true`
/// Two strings compared as texts with their case folded are equal exactly when the
/// value meets the cell.
proof fn lemma_folded_compare(e: Env, own: Map<Text, Text>, case: Folding, cell: Value, v: Value)
    requires
        one_string(cell),
        one_string(v),
    ensures
        (compare(e, own, asking(means::Op::Eq, case, Some(As::Str)), cell, v) is True)
            == meets_cell(Mode::Exact, case, v, cell),
{
    hide(opentide_semantics::text::read_number);
    hide(opentide_semantics::value::keys);
    hide(opentide_semantics::text::fold);
    lemma_one_is_settled(cell);
    lemma_one_is_settled(v);
    reveal(compare);
}

/// The test of one key that ignores the letter case tells whether the value meets the
/// cell so.
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
proof fn lemma_folded_tested(
    r: Predicate,
    test: Predicate,
    of: Term,
    value: Term,
    all: Seq<Term>,
    letters: Choice<Case>,
    param: Text,
    name: Text,
)
    requires
        open_case(open_name("ignore_case"@), letters),
        forall|p: means::Predicate| #[trigger]
            says(test.formal(), p) ==> made_so(
                p,
                of,
                Op::Eq(Some(letters)),
                all,
                as_texts(false, Truth::False),
            ),
        forall|p: means::Predicate| #[trigger] says(r.formal(), p) ==> says(test.formal(), p),
        all == seq![value],
        forall|x: means::Term| #[trigger]
            says_term(of.formal(), x) ==> x == means::Term::Field(name, None),
        forall|x: means::Term| #[trigger]
            says_term(value.formal(), x) ==> x == means::Term::Param(param),
    ensures
        keys_folded(r, param, name),
{
    hide(meets_cell);
    reveal(keys_as);
    assert forall|w: World, s: Scope, v: Value|
        #![trigger passed_to(w, s, param, v)]
        passed_to(w, s, param, v) && one_string(v) && one_string(
            cell_of(s.row, name),
        ) implies true_when(
        w,
        r,
        s,
        meets_cell(
            Mode::Exact,
            folding(How { mode: Mode::Exact, ignore: true }, w.env),
            v,
            cell_of(s.row, name),
        ),
    ) by {
        let cell = cell_of(s.row, name);
        let holds = meets_cell(
            Mode::Exact,
            folding(How { mode: Mode::Exact, ignore: true }, w.env),
            v,
            cell,
        );
        assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(
            w,
            p,
            s,
            holds,
        ) by {
            assert(says(test.formal(), p));
            assert forall|x: means::Term| #[trigger] says_term(of.formal(), x) implies gives(
                w,
                x,
                s,
                cell,
            ) by {
                lemma_plain_gives(w, x, s, cell);
            }
            assert(worth(w, of, s, cell));
            assert forall|x: means::Term| #[trigger] says_term(value.formal(), x) implies gives(
                w,
                x,
                s,
                v,
            ) by {
                lemma_param_gives(w, param, s, v);
            }
            assert(worth(w, value, s, v));
            let list = seq![v];
            assert forall|i: int| 0 <= i < all.len() implies worth(
                w,
                #[trigger] all[i],
                s,
                list[i],
            ) by {}
            let op = Op::Eq(Some(letters));
            lemma_made_so_tells(w, p, of, op, all, as_texts(false, Truth::False), s, cell, list);
            let t = p->Test_0;
            let q: Asked = Asked { env: w.env, ..arbitrary::<Asked>() };
            assert(asked_for(op, letters, false));
            assert(in_case(letters, true));
            lemma_case_taken(op, letters, false, true, t, q);
            reveal_strlit("cql:");
            reveal_strlit("ignore_case");
            reveal_strlit("cql:ignore_case");
            assert(open_name("ignore_case"@) =~= "cql:ignore_case"@);
            assert(taken(w.env, t.case) == folding(How { mode: Mode::Exact, ignore: true }, w.env));
            lemma_one_passes(
                w.env,
                w.module.tokenizers,
                means::Op::Eq,
                folding(How { mode: Mode::Exact, ignore: true }, w.env),
                as_texts(false, Truth::False),
                cell,
                v,
            );
            lemma_folded_compare(
                w.env,
                w.module.tokenizers,
                folding(How { mode: Mode::Exact, ignore: true }, w.env),
                cell,
                v,
            );
        }
    }
}

// ---- A key in `mode=cidr`
/// An address passes the test of a network exactly when it meets the cell in that mode.
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
proof fn lemma_cidr_passes(
    e: Env,
    own: Map<Text, Text>,
    case: Folding,
    how: Put,
    v: Value,
    cell: Value,
    folded: Folding,
)
    requires
        !how.all,
        how.every is None,
        how.converted is None,
        !how.negated,
        how.missing == Truth::False,
        one_string(v),
        one_string(cell),
    ensures
        passes(e, own, means::Op::Cidr, case, how, v, seq![cell]) == meets_cell(
            Mode::Cidr,
            folded,
            v,
            cell,
        ),
{
    hide(opentide_semantics::test::in_network);
    lemma_one_passes(e, own, means::Op::Cidr, case, how, v, cell);
    lemma_one_is_settled(cell);
    lemma_one_is_settled(v);
    assert(one(v) == v && one(cell) == cell);
    assert(v is Missing || cell is Missing ==> !(opentide_semantics::test::in_network(
        v,
        cell,
    ) is True)) by {
        reveal(opentide_semantics::test::in_network);
    }
}

/// An address and a network, both one string, pass the test exactly when the value meets
/// the cell.
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
proof fn lemma_cidr_tested(
    r: Predicate,
    test: Predicate,
    of: Term,
    value: Term,
    all: Seq<Term>,
    how: Put,
    param: Text,
    name: Text,
)
    requires
        !how.all,
        how.every is None,
        how.converted is None,
        !how.negated,
        how.missing == Truth::False,
        forall|p: means::Predicate| #[trigger]
            says(test.formal(), p) ==> made_so(p, of, Op::Cidr, all, how),
        forall|p: means::Predicate| #[trigger] says(r.formal(), p) ==> says(test.formal(), p),
        all == seq![value],
        forall|x: means::Term| #[trigger]
            says_term(of.formal(), x) ==> x == means::Term::Param(param),
        forall|x: means::Term| #[trigger]
            says_term(value.formal(), x) ==> x == means::Term::Field(name, None),
    ensures
        forall|ignore: bool| #[trigger] keys_as(How { mode: Mode::Cidr, ignore }, r, param, name),
{
    hide(meets_cell);
    assert forall|ignore: bool| #[trigger]
        keys_as(How { mode: Mode::Cidr, ignore }, r, param, name) by {
        reveal(keys_as);
        let h = How { mode: Mode::Cidr, ignore };
        assert forall|w: World, s: Scope, v: Value|
            #![trigger passed_to(w, s, param, v)]
            passed_to(w, s, param, v) && one_string(v) && one_string(
                cell_of(s.row, name),
            ) implies true_when(
            w,
            r,
            s,
            meets_cell(h.mode, folding(h, w.env), v, cell_of(s.row, name)),
        ) by {
            let cell = cell_of(s.row, name);
            let holds = meets_cell(h.mode, folding(h, w.env), v, cell);
            assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(
                w,
                p,
                s,
                holds,
            ) by {
                assert(says(test.formal(), p));
                assert forall|x: means::Term| #[trigger] says_term(value.formal(), x) implies gives(
                    w,
                    x,
                    s,
                    cell,
                ) by {
                    lemma_plain_gives(w, x, s, cell);
                }
                assert(worth(w, value, s, cell));
                assert forall|x: means::Term| #[trigger] says_term(of.formal(), x) implies gives(
                    w,
                    x,
                    s,
                    v,
                ) by {
                    lemma_param_gives(w, param, s, v);
                }
                assert(worth(w, of, s, v));
                let list = seq![cell];
                assert forall|i: int| 0 <= i < all.len() implies worth(
                    w,
                    #[trigger] all[i],
                    s,
                    list[i],
                ) by {}
                lemma_made_so_tells(w, p, of, Op::Cidr, all, how, s, v, list);
                let t = p->Test_0;
                assert(t.op == means::Op::Cidr) by {
                    assert(op_says(Op::Cidr, t.op));
                }
                lemma_cidr_passes(
                    w.env,
                    w.module.tokenizers,
                    taken(w.env, t.case),
                    how,
                    v,
                    cell,
                    folding(h, w.env),
                );
            }
        }
    }
}

} // verus!

#[verus_verify]
impl Lowerer<'_> {
    /// Whether the value passed in meets the pattern that the column holds.
    #[verus_spec(r =>
        ensures
            keys_as(How { mode: Mode::Glob, ignore: ignore }, r, param@, name@),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    pub(super) fn glob_key(
        &self,
        param: &str,
        name: &str,
        ignore: bool,
        at: ByteSpan,
    ) -> Predicate {
        let made = Term::param(param);
        proof_decl! { let ghost param_made = made; }
        let given = placed::term(&self.s, made, at);
        let made = Term::field(name, None);
        proof_decl! { let ghost field_made = made; }
        let held = placed::term(&self.s, made, at);
        // A glob of a plan reads `\*` as a star, and `\\` as one backslash. To
        // LogScale a `*` cannot be escaped (syntax-operators) and a backslash of a
        // cell is itself, so each one is doubled.
        let made = Term::text("\\");
        proof_decl! { let ghost one_made = made; }
        let single = placed::term(&self.s, made, at);
        let made = Term::text("\\\\");
        proof_decl! { let ghost two_made = made; }
        let twice = placed::term(&self.s, made, at);
        proof_decl! { let ghost (a, b, c) = (held, single, twice); }
        let args = vec![held, single, twice];
        proof_decl! { let ghost given_args = args@; }
        let first = Term::call("replace", args);
        proof_decl! { let ghost x = first.formal(); }
        let exact = first.with("case", "exact");
        proof_decl! { let ghost doubled_made = exact; }
        let pattern = placed::term(&self.s, exact, at);
        proof_decl! { let ghost (tested_term, value) = (given, pattern); }
        let values = vec![pattern];
        proof_decl! { let ghost all = values@; }
        let case = self.case(ignore, "ignore_case");
        proof_decl! { let ghost letters = case; }
        let test = text_test(given, Op::Glob(case, Stars::Star), values, Truth::False);
        proof_decl! { let ghost tested_so = test; }
        let r = placed::put(&self.s, test, at);
        proof! {
            assert(all =~= seq![value]);
            assert forall|y: means::Term| #[trigger] says_term(tested_term.formal(), y) implies y == means::Term::Param(param@) by {
                assert(says_term(param_made.formal(), y));
            }
            reveal_strlit("\\");
            reveal_strlit("\\\\");
            assert("\\"@ =~= seq!['\\']);
            assert("\\\\"@ =~= seq!['\\', '\\']);
            lemma_doubling_asked(x, doubled_made.formal(), each(given_args));
            assert forall|w: World, s: Scope|
                one_string(cell_of(s.row, name@)) implies #[trigger] worth(w, value, s, made_doubled(cell_of(s.row, name@))) by {
                lemma_doubling_worth(w, s, value, doubled_made, given_args, a, b, c, field_made, one_made, two_made, name@);
            }
            lemma_glob_tested(r, tested_so, tested_term, value, all, letters, ignore, param@, name@);
        }
        r
    }
}

verus! {

/// `case` written on a `replace` leaves the call as it is.
proof fn lemma_doubling_asked(first: formal::Json, exact: formal::Json, args: formal::Json)
    requires
        first == call_json("replace"@, args),
        put_in(first, "case"@, formal::Json::Str("exact"@), exact),
    ensures
        calls(exact, "replace"@, args),
        get(exact, "case"@) == Some(formal::Json::Str("exact"@)),
        get(exact, "dialect"@) is None,
        get(exact, "flags"@) is None,
        get(exact, "first"@) is None,
{
    letters!["call" "args" "lists" "field" "const" "dialect" "case" "flags" "first" "replace"];
    lemma_calls("replace"@, args);
    lemma_option(first, "replace"@, args, "case"@, formal::Json::Str("exact"@), exact);
}

/// The term of the pattern is worth the cell's text with each backslash twice.
proof fn lemma_doubling_worth(
    w: World,
    s: Scope,
    value: Term,
    of: Term,
    args: Seq<Term>,
    held: Term,
    single: Term,
    twice: Term,
    field_made: Term,
    one_made: Term,
    two_made: Term,
    name: Text,
)
    requires
        forall|x: means::Term| #[trigger] says_term(value.formal(), x) ==> says_term(of.formal(), x),
        calls(of.formal(), "replace"@, each(args)),
        get(of.formal(), "case"@) == Some(formal::Json::Str("exact"@)),
        get(of.formal(), "dialect"@) is None,
        get(of.formal(), "flags"@) is None,
        get(of.formal(), "first"@) is None,
        args == seq![held, single, twice],
        forall|x: means::Term| #[trigger] says_term(held.formal(), x) ==> says_term(field_made.formal(), x),
        forall|x: means::Term| #[trigger]
            says_term(field_made.formal(), x) ==> x == means::Term::Field(name, None),
        forall|x: means::Term| #[trigger] says_term(single.formal(), x) ==> says_term(one_made.formal(), x),
        forall|x: means::Term| #[trigger]
            says_term(one_made.formal(), x) ==> x == means::Term::Const(Value::Str(seq!['\\'])),
        forall|x: means::Term| #[trigger] says_term(twice.formal(), x) ==> says_term(two_made.formal(), x),
        forall|x: means::Term| #[trigger]
            says_term(two_made.formal(), x) ==> x == means::Term::Const(
                Value::Str(seq!['\\', '\\']),
            ),
        one_string(cell_of(s.row, name)),
    ensures
        worth(w, value, s, made_doubled(cell_of(s.row, name))),
{
    let cell = cell_of(s.row, name);
    let (what, new) = (Value::Str(seq!['\\']), Value::Str(seq!['\\', '\\']));
    let values = seq![cell, what, new];
    assert forall|x: means::Term| #[trigger] says_term(held.formal(), x) implies gives(
        w,
        x,
        s,
        cell,
    ) by {
        lemma_plain_gives(w, x, s, cell);
    }
    lemma_text_worth(w, single, s, seq!['\\']);
    lemma_text_worth(w, twice, s, seq!['\\', '\\']);
    assert forall|i: int| 0 <= i < args.len() implies worth(w, #[trigger] args[i], s, values[i]) by {}
    let to = made_doubled(cell);
    assert forall|x: means::Term| #[trigger] says_term(value.formal(), x) implies gives(
        w,
        x,
        s,
        to,
    ) by {
        assert(says_term(of.formal(), x));
        let deep = lemma_called(of.formal(), "replace"@, each(args), x);
        let f = x->Call_0;
        lemma_doubling_read(of.formal(), each(args), deep, f);
        lemma_doubling_comes(w.env, cell);
        lemma_arguments_give(w, args, x->Call_1, s, values);
        lemma_call_gives(w, f, x->Call_1, s, values, to);
    }
}

} // verus!

#[verus_verify]
impl Lowerer<'_> {
    /// Whether the value passed in is an address inside the network that the column holds.
    #[verus_spec(r =>
        ensures
            forall|ignore: bool| #[trigger] keys_as(How { mode: Mode::Cidr, ignore }, r, param@, name@),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    pub(super) fn cidr_key(&self, param: &str, name: &str, at: ByteSpan) -> Predicate {
        let made = Term::param(param);
        proof_decl! { let ghost param_made = made; }
        let given = placed::term(&self.s, made, at);
        let made = Term::field(name, None);
        proof_decl! { let ghost field_made = made; }
        let held = placed::term(&self.s, made, at);
        proof_decl! { let ghost (tested_term, value) = (given, held); }
        let values = vec![held];
        proof_decl! { let ghost all = values@; }
        let how = Put {
            all: false,
            every: None,
            converted: None,
            negated: false,
            missing: Truth::False,
        };
        let test = tested(given, Op::Cidr, values, how);
        proof_decl! { let ghost tested_so = test; }
        let r = placed::put(&self.s, test, at);
        proof! {
            assert(all =~= seq![value]);
            assert forall|x: means::Term| #[trigger] says_term(tested_term.formal(), x) implies x == means::Term::Param(param@) by {
                assert(says_term(param_made.formal(), x));
            }
            assert forall|x: means::Term| #[trigger] says_term(value.formal(), x) implies x == means::Term::Field(name@, None) by {
                assert(says_term(field_made.formal(), x));
            }
            lemma_cidr_tested(r, tested_so, tested_term, value, all, how, param@, name@);
        }
        r
    }
}

verus! {} // verus!

#[verus_verify]
impl Lowerer<'_> {
    /// Whether the column of a row holds the value passed in, in any letter case.
    #[verus_spec(r =>
        ensures
            keys_folded(r, param@, name@),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    pub(super) fn folded_key(&self, param: &str, name: &str, at: ByteSpan) -> Predicate {
        let made = Term::param(param);
        proof_decl! { let ghost param_made = made; }
        let given = placed::term(&self.s, made, at);
        let made = Term::field(name, None);
        proof_decl! { let ghost field_made = made; }
        let held = placed::term(&self.s, made, at);
        proof_decl! { let ghost (tested_term, value) = (held, given); }
        let values = vec![given];
        proof_decl! { let ghost all = values@; }
        let case = self.case(true, "ignore_case");
        proof_decl! { let ghost letters = case; }
        let test = text_test(held, Op::Eq(Some(case)), values, Truth::False);
        proof_decl! { let ghost tested_so = test; }
        let r = placed::put(&self.s, test, at);
        proof! {
            assert(all =~= seq![value]);
            assert forall|x: means::Term| #[trigger] says_term(tested_term.formal(), x) implies x == means::Term::Field(name@, None) by {
                assert(says_term(field_made.formal(), x));
            }
            assert forall|x: means::Term| #[trigger] says_term(value.formal(), x) implies x == means::Term::Param(param@) by {
                assert(says_term(param_made.formal(), x));
            }
            lemma_folded_tested(r, tested_so, tested_term, value, all, letters, param@, name@);
        }
        r
    }
}

verus! {} // verus!

#[verus_verify]
impl Lowerer<'_> {
    /// Whether the column of a row holds the value passed in.
    #[verus_spec(r =>
        ensures
            keys_alike(r, param@, name@),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    pub(super) fn exact_key(&self, param: &str, name: &str, at: ByteSpan) -> Predicate {
        let made = Term::param(param);
        proof_decl! { let ghost param_made = made; }
        let given = placed::term(&self.s, made, at);
        let made = Term::field(name, None);
        proof_decl! { let ghost field_made = made; }
        let held = placed::term(&self.s, made, at);
        proof_decl! { let ghost (tested_term, value) = (held, given); }
        let values = vec![given];
        proof_decl! { let ghost all = values@; }
        let test = text_test(held, Op::Eq(None), values, Truth::False);
        proof_decl! { let ghost tested_so = test; }
        let r = placed::put(&self.s, test, at);
        proof! {
            assert(all =~= seq![value]);
            assert forall|x: means::Term| #[trigger] says_term(tested_term.formal(), x) implies x == means::Term::Field(name@, None) by {
                assert(says_term(field_made.formal(), x));
            }
            assert forall|x: means::Term| #[trigger] says_term(value.formal(), x) implies x == means::Term::Param(param@) by {
                assert(says_term(param_made.formal(), x));
            }
            lemma_key_tested(r, tested_so, tested_term, value, all, param@, name@);
        }
        r
    }
}

verus! {

// ----- !match(): the events for which no row was found -----
/// Whether a row has no mark of a row found.
pub open spec fn unmet(row: Record) -> bool {
    !there(cell_of(row, "$hit"@))
}

/// Whether a predicate is true exactly of the rows without that mark.
#[verifier::opaque]
pub open spec fn keeps_unmet(r: Predicate) -> bool {
    forall|w: World, s: Scope|
        #![trigger true_when(w, r, s, unmet(s.row))]
        true_when(w, r, s, unmet(s.row))
}

/// A filter by such a predicate keeps, of the rows its input gives, those
/// without the mark, each once and in the input's order.
pub proof fn lemma_unmet_rows(w: World, p: means::Plan, at: Scope, r: Predicate)
    requires
        keeps_unmet(r),
        p matches means::Plan::Filter { condition, .. } && says(r.formal(), condition),
    ensures
        p matches means::Plan::Filter { input, .. } && table(w, p, at) == match table(
            w,
            *input,
            at.part(0),
        ) {
            Err(stop) => Err(stop),
            Ok(rows) => Ok::<Table, Stop>(kept(rows, |row: Record| unmet(row))),
        },
{
    let holds = |row: Record| unmet(row);
    let condition = p->Filter_condition;
    assert forall|here: Scope| within(here, at) implies #[trigger] tells(
        w,
        condition,
        here,
        holds(here.row),
    ) by {
        reveal(keeps_unmet);
        assert(true_when(w, r, here, unmet(here.row)));
    }
    lemma_filter_within(w, p, at, holds);
}

/// A predicate that is not a settled `present` of the mark keeps the unmet rows.
proof fn lemma_keeps_unmet(
    r: Predicate,
    not: Predicate,
    settled: Predicate,
    there_: Predicate,
    present: Predicate,
    hit: Term,
)
    requires
        forall|p: means::Predicate| #[trigger] says(r.formal(), p) ==> says(not.formal(), p),
        forall|p: means::Predicate| #[trigger]
            says(not.formal(), p) ==> (p matches means::Predicate::Not(q) && says(
                settled.formal(),
                *q,
            )),
        forall|p: means::Predicate| #[trigger]
            says(settled.formal(), p) ==> (p matches means::Predicate::Settle(q) && says(
                there_.formal(),
                *q,
            )),
        forall|p: means::Predicate| #[trigger]
            says(there_.formal(), p) ==> says(present.formal(), p),
        forall|p: means::Predicate| #[trigger]
            says(present.formal(), p) ==> (p matches means::Predicate::Present(x, empty)
                && says_term(hit.formal(), x) && empty == means::Choice::Set(false)),
        forall|x: means::Term| #[trigger]
            says_term(hit.formal(), x) ==> x == means::Term::Field("$hit"@, None),
    ensures
        keeps_unmet(r),
{
    reveal(keeps_unmet);
    assert forall|w: World, s: Scope|
        #![trigger true_when(w, r, s, unmet(s.row))]
        true_when(w, r, s, unmet(s.row)) by {
        assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(
            w,
            p,
            s,
            unmet(s.row),
        ) by {
            assert(says(not.formal(), p));
            let q = *p->Not_0;
            assert(says(settled.formal(), q));
            let inner = *q->Settle_0;
            assert(says(there_.formal(), inner));
            assert(says(present.formal(), inner));
            let x = inner->Present_0;
            let v = cell_of(s.row, "$hit"@);
            lemma_plain_gives(w, x, s, v);
            lemma_present_tells(w, x, s, v);
            lemma_not_tells(w, inner, s, there(v));
        }
    }
}

} // verus!

#[verus_verify]
impl Lowerer<'_> {
    /// `not` over whether a row was found: what `!match()` keeps.
    #[verus_spec(r =>
        ensures
            keeps_unmet(r),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    pub(super) fn no_hit(&self, call: ByteSpan, written: ByteSpan) -> Predicate {
        let made = Term::field("$hit", None);
        proof_decl! { let ghost field_made = made; }
        let hit = placed::term(&self.s, made, call);
        proof_decl! { let ghost hit_term = hit; }
        let present = Predicate::present(hit);
        proof_decl! { let ghost present_made = present; }
        let found = placed::put(&self.s, present, call);
        proof_decl! { let ghost found_made = found; }
        let settled = Predicate::settle(found);
        let settled = placed::put(&self.s, settled, call);
        proof_decl! { let ghost settled_made = settled; }
        let not = Predicate::not(settled);
        proof_decl! { let ghost not_made = not; }
        let r = placed::put(&self.s, not, written);
        proof! {
            assert forall|x: means::Term| #[trigger] says_term(hit_term.formal(), x) implies x == means::Term::Field("$hit"@, None) by {
                assert(says_term(field_made.formal(), x));
            }
            lemma_keeps_unmet(r, not_made, settled_made, found_made, present_made, hit_term);
        }
        r
    }
}
