//! Regular expressions that the specification does not read (`specs/mir.md`,
//! "Regular expressions"): the part that holds one becomes a box, and the rest
//! of the module stays as it is.
//!
//! It is done once, over the finished draft ([`crate::session::Session::finish_boxing`]),
//! so that no language can forget it.
//!
//! What is proved: a part becomes a box exactly when `unread_in` holds of it, and
//! the box is the one `box_of` writes out; no other part is changed, nor what a
//! constant holds. Where a part that states its dialect has no box, every pattern
//! it holds as a constant text, or open over such texts, is read
//! (`lemma_none_missed`), and two parts that ask different questions have boxes
//! that ask different questions (`lemma_boxes_differ`). Each lemma says what it
//! leaves out. Trusted: what `opentide-mir` answers of a
//! pattern is what `mir_reads` names (`ask_mir`).

#[cfg(verus_keep_ghost)]
use opentide_mir::json;
use opentide_mir::{Kind as Is, is_pattern_read};
#[cfg(verus_keep_ghost)]
use opentide_semantics::alike::lemma_word;
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::{get, member};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form::word_of as option_word;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::value_of;
#[cfg(verus_keep_ghost)]
use opentide_semantics::ordered::lemma_member;
use opentide_semantics::text::Asks;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::read_pattern;
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::Word;
use opentide_semantics::words::{Case, Dialect};
use vstd::prelude::*;

use crate::form::{Json, boolean, copy, list, object, text, under};
#[cfg(verus_keep_ghost)]
use crate::made::{lemma_json, lemma_under, listed, members_of, written};

verus! {

/// What a part that may hold a regular expression asks of the engine of its
/// dialect, and what its box is asked.
#[cfg(verus_keep_ghost)]
pub ghost struct Asking {
    /// The box's name: `regex`, `capture` or `replace`.
    pub name: Seq<char>,
    /// What is asked of the pattern: every one the part leaves possible.
    pub asks: Seq<Asks>,
    /// The patterns it holds as constants, those of an open one included.
    pub patterns: Seq<Seq<char>>,
    /// The arguments of its box, without its options.
    pub args: Seq<formal::Json>,
}

/// The text under a key.
pub open spec fn text_at(j: formal::Json, key: Seq<char>) -> Option<Seq<char>> {
    match get(j, key) {
        Some(formal::Json::Str(text)) => Some(text),
        _ => None,
    }
}

/// The list under a key, empty where there is none.
pub open spec fn list_at(j: formal::Json, key: Seq<char>) -> Seq<formal::Json> {
    match get(j, key) {
        Some(formal::Json::List(of)) => of,
        _ => Seq::empty(),
    }
}

/// `{"const": v}`.
pub open spec fn constant_of(v: formal::Json) -> formal::Json {
    formal::Json::Object(seq![("const"@, v)])
}

/// What a value holds under a key is smaller than it.
proof fn lemma_smaller(j: formal::Json, key: Seq<char>)
    ensures
        get(j, key) matches Some(v) ==> is_smaller_than(v, j),
{
    if let Some(v) = get(j, key) {
        let of = j->Object_0;
        lemma_member(of, key);
        let i = choose|i: int| 0 <= i < of.len() && (#[trigger] of[i]).0 == key && of[i].1 == v;
        assert(is_smaller_than(of[i], of));
    }
}

/// The texts a term is, where it is a constant or open over several.
pub open spec fn texts_of(term: formal::Json) -> Seq<Seq<char>>
    decreases term, 0int,
    via texts_end
{
    match text_at(term, "const"@) {
        Some(text) => seq![text],
        None => match get(term, "open"@) {
            Some(formal::Json::List(any)) => texts_among(any, any.len() as int),
            _ => Seq::empty(),
        },
    }
}

/// The same of the first `n` of some terms.
pub open spec fn texts_among(of: Seq<formal::Json>, n: int) -> Seq<Seq<char>>
    decreases of, n,
{
    if 0 < n <= of.len() {
        texts_among(of, n - 1) + texts_of(of[n - 1])
    } else {
        Seq::empty()
    }
}

#[via_fn]
proof fn texts_end(term: formal::Json) {
    lemma_smaller(term, "open"@);
}

/// What is asked of a pattern by a part whose key says whether it takes one
/// match or every one: both, where the module leaves that open.
pub open spec fn asked(j: formal::Json, key: Seq<char>, yes: Asks, no: Asks) -> Seq<Asks> {
    match get(j, key) {
        Some(formal::Json::Bool(b)) => seq![
            if b {
                yes
            } else {
                no
            },
        ],
        Some(_) => seq![yes, no],
        None => seq![no],
    }
}

/// What a part asks, where it is one that holds a regular expression: a test
/// with `op: regex`, a `capture`, or a `replace` that has a `dialect`, without
/// which its second argument is a text and no pattern.
pub open spec fn asking(j: formal::Json) -> Option<Asking> {
    if text_at(j, "op"@) == Some("regex"@) {
        let values = list_at(j, "values"@);
        Some(
            Asking {
                name: "regex"@,
                asks: match text_at(j, "span"@) {
                    Some(span) => seq![
                        if span == "whole"@ {
                            Asks::Whole
                        } else {
                            Asks::Part
                        },
                    ],
                    None => seq![Asks::Whole, Asks::Part],
                },
                patterns: texts_among(values, values.len() as int),
                args: match get(j, "test"@) {
                    Some(test) => seq![test] + values,
                    None => values,
                },
            },
        )
    } else if text_at(j, "call"@) == Some("capture"@) {
        match text_at(j, "pattern"@) {
            Some(pattern) => Some(
                Asking {
                    name: "capture"@,
                    asks: asked(j, "all"@, Asks::Groups, Asks::First),
                    patterns: seq![pattern],
                    args: list_at(j, "args"@).push(constant_of(formal::Json::Str(pattern))),
                },
            ),
            None => None,
        }
    } else if text_at(j, "call"@) == Some("replace"@) && get(j, "dialect"@) is Some && list_at(
        j,
        "args"@,
    ).len() > 1 {
        let args = list_at(j, "args"@);
        Some(
            Asking {
                name: "replace"@,
                asks: asked(j, "first"@, Asks::First, Asks::Groups),
                patterns: texts_of(args[1]),
                args,
            },
        )
    } else {
        None
    }
}

/// The dialect a part states.
pub open spec fn dialect_in(j: formal::Json) -> Option<Dialect> {
    match get(j, "dialect"@) {
        Some(word) => option_word::<Dialect>(word),
        None => None,
    }
}

/// The flags a part states, none where it states none.
pub open spec fn flags_in(j: formal::Json) -> Seq<char> {
    match text_at(j, "flags"@) {
        Some(flags) => flags,
        None => Seq::empty(),
    }
}

/// The letter cases among the first `n` of some words.
pub open spec fn cases_among(of: Seq<formal::Json>, n: int) -> Seq<Case>
    decreases n,
{
    if 0 < n <= of.len() {
        match option_word::<Case>(of[n - 1]) {
            Some(case) => cases_among(of, n - 1).push(case),
            None => cases_among(of, n - 1),
        }
    } else {
        Seq::empty()
    }
}

/// Every letter case a part may have; `exact` where it states none. One that is
/// open over `any` case is asked the three under which a pattern can be read:
/// under `full` none is.
pub open spec fn cases_of(j: formal::Json) -> Seq<Case> {
    match get(j, "case"@) {
        Some(case) => match get(case, "open"@) {
            Some(formal::Json::List(any)) => cases_among(any, any.len() as int),
            Some(_) => seq![Case::Exact, Case::Ascii, Case::Simple],
            None => seq![
                match option_word::<Case>(case) {
                    Some(case) => case,
                    None => Case::Exact,
                },
            ],
        },
        None => seq![Case::Exact],
    }
}

/// Whether `opentide-mir` says that it reads a pattern. It says no also where
/// reading it takes more steps than an evaluation has.
pub uninterp spec fn mir_reads(
    dialect: Dialect,
    pattern: Seq<char>,
    flags: Seq<char>,
    case: Case,
    asks: Asks,
) -> bool;

/// Whether the evaluator reads a pattern.
pub open spec fn is_taken(
    dialect: Dialect,
    pattern: Seq<char>,
    flags: Seq<char>,
    case: Case,
    asks: Asks,
) -> bool {
    &&& mir_reads(dialect, pattern, flags, case, asks)
    &&& read_pattern(dialect, pattern, flags, case, asks) is Some
}

/// Whether it reads one under each of some cases, for each thing asked of it.
pub open spec fn is_taken_in_all(
    dialect: Dialect,
    pattern: Seq<char>,
    flags: Seq<char>,
    cases: Seq<Case>,
    asks: Seq<Asks>,
) -> bool {
    forall|case: Case, ask: Asks|
        cases.contains(case) && asks.contains(ask) ==> #[trigger] is_taken(
            dialect,
            pattern,
            flags,
            case,
            ask,
        )
}

/// Whether a pattern is one of a part's that the evaluator does not read. In a
/// dialect that is not stated as one word, none is.
pub open spec fn is_left(j: formal::Json, pattern: Seq<char>) -> bool {
    &&& asking(j) matches Some(part)
    &&& part.patterns.contains(pattern)
    &&& dialect_in(j) matches Some(dialect)
    &&& !is_taken_in_all(dialect, pattern, flags_in(j), cases_of(j), part.asks)
}

/// Whether a part holds a pattern that is not read.
pub open spec fn unread_in(j: formal::Json) -> bool {
    exists|pattern: Seq<char>| #[trigger] is_left(j, pattern)
}

/// The members of an object.
pub open spec fn members(j: formal::Json) -> Seq<(Seq<char>, formal::Json)> {
    match j {
        formal::Json::Object(of) => of,
        _ => Seq::empty(),
    }
}

/// Whether a key says what its part is or what it reads: the box says that with
/// its name and its arguments.
pub open spec fn is_said(key: Seq<char>) -> bool {
    key == "test"@ || key == "op"@ || key == "values"@ || key == "call"@ || key == "args"@ || key
        == "pattern"@
}

/// Whether a key stays around the box: where the part stands, and for a test
/// what it gives when the box gives nothing and whether it is negated.
pub open spec fn is_around(is_test: bool, key: Seq<char>) -> bool {
    (is_test && (key == "missing"@ || key == "negated"@)) || key == "written"@ || key == "from"@
        || key == "at"@ || key == "via"@
}

/// Whether a key is an option of the part.
pub open spec fn is_option(is_test: bool, key: Seq<char>) -> bool {
    !is_around(is_test, key) && !is_said(key)
}

/// The options among some members, in their order.
pub open spec fn options_among(is_test: bool, of: Seq<(Seq<char>, formal::Json)>) -> Seq<
    (Seq<char>, formal::Json),
> {
    of.filter(|m: (Seq<char>, formal::Json)| is_option(is_test, m.0))
}

/// Those that stay around.
pub open spec fn around_among(is_test: bool, of: Seq<(Seq<char>, formal::Json)>) -> Seq<
    (Seq<char>, formal::Json),
> {
    of.filter(|m: (Seq<char>, formal::Json)| is_around(is_test, m.0))
}

/// What an option is set to, as a term: a constant. One that is open over listed
/// candidates stays open over them, each a constant; one open over `any` lists
/// none and becomes a constant that holds the object as it is.
pub open spec fn option_json(v: formal::Json) -> formal::Json {
    match (v, get(v, "open"@)) {
        (formal::Json::Object(of), Some(formal::Json::List(_))) => formal::Json::Object(
            of.map_values(|m: (Seq<char>, formal::Json)| open_member(m)),
        ),
        _ => constant_of(v),
    }
}

/// A member of an open option: each candidate is a constant.
pub open spec fn open_member(m: (Seq<char>, formal::Json)) -> (Seq<char>, formal::Json) {
    match m.1 {
        formal::Json::List(any) if m.0 == "open"@ => (
            m.0,
            formal::Json::List(any.map_values(|one: formal::Json| constant_of(one))),
        ),
        _ => m,
    }
}

/// Options as arguments of a box: `[name, term]`.
pub open spec fn named_options(of: Seq<(Seq<char>, formal::Json)>) -> Seq<formal::Json> {
    of.map_values(
        |m: (Seq<char>, formal::Json)|
            formal::Json::List(seq![formal::Json::Str(m.0), option_json(m.1)]),
    )
}

/// A box with a name and arguments. Nothing but the arguments decides its
/// answer, and a call that fails gives `missing`.
pub open spec fn call_box(name: Seq<char>, args: Seq<formal::Json>) -> Seq<
    (Seq<char>, formal::Json),
> {
    seq![
        ("box"@, formal::Json::Str(name)),
        ("args"@, formal::Json::List(args)),
        ("why"@, formal::Json::Str("unsupported"@)),
        ("reads"@, formal::Json::Str("args"@)),
        ("same_answer"@, formal::Json::Str("always"@)),
        ("on_failure"@, formal::Json::Str("missing"@)),
    ]
}

/// The box of a part with these arguments and members: its options are
/// arguments too, and a test asks whether the box is true.
pub open spec fn box_written(
    name: Seq<char>,
    args: Seq<formal::Json>,
    of: Seq<(Seq<char>, formal::Json)>,
) -> formal::Json {
    let is_test = name == "regex"@;
    let made = call_box(name, args + named_options(options_among(is_test, of)));
    let it = if is_test {
        seq![
            ("test"@, formal::Json::Object(made)),
            ("op"@, formal::Json::Str("eq"@)),
            ("values"@, formal::Json::List(seq![constant_of(formal::Json::Bool(true))])),
        ]
    } else {
        made
    };
    formal::Json::Object(it + around_among(is_test, of))
}

/// What stands for a part that holds a pattern that is not read.
pub open spec fn box_of(j: formal::Json) -> Option<formal::Json> {
    if unread_in(j) {
        let part = asking(j)->0;
        Some(box_written(part.name, part.args, members(j)))
    } else {
        None
    }
}

/// What an environment answers a box by: its name and its arguments.
pub open spec fn question_of(made: formal::Json) -> (Option<formal::Json>, Option<formal::Json>) {
    let of = match get(made, "test"@) {
        Some(test) => test,
        None => made,
    };
    (get(of, "box"@), get(of, "args"@))
}

/// Where a part has no box and states its dialect, every pattern it holds as a
/// constant text, or open over such texts ([`texts_of`]), is read, under every
/// case it may have and for everything asked of it: the evaluator never stops on
/// one of these. Left out, so it may stop there: a computed pattern, also one
/// that chooses between constants; a constant list among `values`; an open
/// dialect; and `full` where the case is open over `any` ([`cases_of`]).
pub proof fn lemma_none_missed(j: formal::Json)
    requires
        box_of(j) is None,
        asking(j) is Some,
        dialect_in(j) is Some,
    ensures
        forall|pattern: Seq<char>, case: Case, ask: Asks|
            asking(j)->0.patterns.contains(pattern) && cases_of(j).contains(case) && asking(
                j,
            )->0.asks.contains(ask) ==> (#[trigger] read_pattern(
                dialect_in(j)->0,
                pattern,
                flags_in(j),
                case,
                ask,
            )) is Some,
{
    assert forall|pattern: Seq<char>, case: Case, ask: Asks|
        asking(j)->0.patterns.contains(pattern) && cases_of(j).contains(case) && asking(
            j,
        )->0.asks.contains(ask) implies (#[trigger] read_pattern(
        dialect_in(j)->0,
        pattern,
        flags_in(j),
        case,
        ask,
    )) is Some by {
        assert(!is_left(j, pattern));
        assert(is_taken(dialect_in(j)->0, pattern, flags_in(j), case, ask));
    }
}

/// Where the question of a written box is found.
proof fn lemma_question(
    name: Seq<char>,
    args: Seq<formal::Json>,
    of: Seq<(Seq<char>, formal::Json)>,
)
    ensures
        question_of(box_written(name, args, of)) == (
            Some(formal::Json::Str(name)),
            Some(formal::Json::List(args + named_options(options_among(name == "regex"@, of)))),
        ),
{
    reveal_strlit("test");
    reveal_strlit("op");
    reveal_strlit("values");
    reveal_strlit("box");
    reveal_strlit("args");
    reveal_strlit("why");
    reveal_strlit("reads");
    reveal_strlit("same_answer");
    reveal_strlit("on_failure");
    reveal_strlit("missing");
    reveal_strlit("negated");
    reveal_strlit("written");
    reveal_strlit("from");
    reveal_strlit("at");
    reveal_strlit("via");
    // None of these is a key that stays around.
    assert("box"@[0] != "via"@[0]);
    assert("args"@[0] != "from"@[0]);
    assert("test"@[0] != "from"@[0]);
    let is_test = name == "regex"@;
    let around = around_among(is_test, of);
    assert forall|i: int| 0 <= i < around.len() implies is_around(
        is_test,
        (#[trigger] around[i]).0,
    ) by {
        of.lemma_filter_pred(|m: (Seq<char>, formal::Json)| is_around(is_test, m.0), i);
    }
    let made = call_box(name, args + named_options(options_among(is_test, of)));
    let all = box_written(name, args, of)->Object_0;
    if is_test {
        lemma_under(all, "test"@, 0);
        lemma_under(made, "box"@, 0);
        lemma_under(made, "args"@, 1);
    } else {
        assert(all =~= made + around);
        lemma_under(all, "test"@, -1);
        lemma_under(all, "box"@, 0);
        lemma_under(all, "args"@, 1);
    }
}

/// Whether an option is an open one, which is not written as a constant.
spec fn is_open(v: formal::Json) -> bool {
    v is Object && get(v, "open"@) matches Some(formal::Json::List(_))
}

/// An open option is never written as another that is not: it has a member
/// `open`.
proof fn lemma_open_differs(v: formal::Json, w: formal::Json)
    requires
        is_open(v),
        !is_open(w),
    ensures
        option_json(v) != option_json(w),
{
    reveal_strlit("const");
    reveal_strlit("open");
    let of = v->Object_0;
    lemma_member(of, "open"@);
    let found = get(v, "open"@)->0;
    assert(member(of, "open"@) == Some(found));
    let i = choose|i: int| 0 <= i < of.len() && (#[trigger] of[i]).0 == "open"@ && of[i].1 == found;
    assert(0 <= i < of.len() && of[i].0 == "open"@);
    let (open, constant) = (option_json(v)->Object_0, option_json(w)->Object_0);
    assert(open =~= of.map_values(|m: (Seq<char>, formal::Json)| open_member(m)));
    assert(open[i].0 == "open"@);
    assert(constant =~= seq![("const"@, w)]);
    assert("open"@.len() != "const"@.len());
    if open == constant {
        assert(constant[i].0 == "const"@);
    }
}

/// An option is read back from its term.
proof fn lemma_option(a: formal::Json, b: formal::Json)
    requires
        option_json(a) == option_json(b),
    ensures
        a == b,
{
    if is_open(a) && !is_open(b) {
        lemma_open_differs(a, b);
    }
    if is_open(b) && !is_open(a) {
        lemma_open_differs(b, a);
    }
    if is_open(a) && is_open(b) {
        let (x, y) = (a->Object_0, b->Object_0);
        let (left, right) = (option_json(a)->Object_0, option_json(b)->Object_0);
        assert(x.len() == left.len() && y.len() == right.len());
        assert forall|i: int| 0 <= i < x.len() implies #[trigger] x[i] == y[i] by {
            assert(left[i] == open_member(x[i]));
            assert(right[i] == open_member(y[i]));
            if x[i].0 == "open"@ && x[i].1 is List && y[i].1 is List {
                let (one, other) = (x[i].1->List_0, y[i].1->List_0);
                let of = |v: formal::Json| constant_of(v);
                assert(one.map_values(of) == other.map_values(of));
                assert forall|k: int| 0 <= k < one.len() implies #[trigger] one[k] == other[k] by {
                    assert(one.map_values(of)[k] == other.map_values(of)[k]);
                    assert(constant_of(one[k])->Object_0[0] == constant_of(other[k])->Object_0[0]);
                }
                assert(one.map_values(of).len() == other.map_values(of).len());
                assert(one =~= other);
            }
        }
        assert(x =~= y);
    } else {
        assert(!is_open(a) && !is_open(b));
        assert(constant_of(a)->Object_0[0] == constant_of(b)->Object_0[0]);
    }
}

/// What a filtered object holds under a key that the filter keeps.
proof fn lemma_kept(
    of: Seq<(Seq<char>, formal::Json)>,
    keep: spec_fn((Seq<char>, formal::Json)) -> bool,
    key: Seq<char>,
)
    requires
        forall|m: (Seq<char>, formal::Json)| m.0 == key ==> #[trigger] keep(m),
    ensures
        member(of.filter(keep), key) == member(of, key),
    decreases of.len(),
{
    reveal(Seq::filter);
    if of.len() > 0 {
        lemma_kept(of.drop_last(), keep, key);
        let less = of.drop_last().filter(keep);
        assert(less.push(of.last()).drop_last() =~= less);
    }
}

/// Two parts whose boxes ask the same question have the same name, the same
/// arguments and the same options, so two different questions never share an
/// answer. Said of parts whose arguments are no lists, as no term is: an
/// argument that looks like an option could stand for one. What it leaves out:
/// what stays around the box, which the box is not asked; and what the keys of
/// [`is_said`] hold beyond the arguments, such as `args` beside a test.
pub proof fn lemma_boxes_differ(a: formal::Json, b: formal::Json)
    requires
        box_of(a) is Some,
        box_of(b) is Some,
        question_of(box_of(a)->0) == question_of(box_of(b)->0),
        forall|i: int|
            0 <= i < asking(a)->0.args.len() ==> !(#[trigger] asking(a)->0.args[i] is List),
        forall|i: int|
            0 <= i < asking(b)->0.args.len() ==> !(#[trigger] asking(b)->0.args[i] is List),
    ensures
        asking(a)->0.name == asking(b)->0.name,
        asking(a)->0.args == asking(b)->0.args,
        options_among(asking(a)->0.name == "regex"@, members(a)) == options_among(
            asking(b)->0.name == "regex"@,
            members(b),
        ),
        forall|key: Seq<char>|
            is_option(asking(a)->0.name == "regex"@, key) ==> #[trigger] get(a, key) == get(b, key),
{
    let (one, other) = (asking(a)->0, asking(b)->0);
    let is_test = one.name == "regex"@;
    let x = options_among(is_test, members(a));
    let y = options_among(other.name == "regex"@, members(b));
    lemma_question(one.name, one.args, members(a));
    lemma_question(other.name, other.args, members(b));
    let left = one.args + named_options(x);
    let right = other.args + named_options(y);
    assert(left == right);
    // The options are the lists at the end, so both split at the same place.
    if one.args.len() < other.args.len() {
        let n = one.args.len() as int;
        assert(left[n] == named_options(x)[0]);
        assert(right[n] == other.args[n]);
    }
    if other.args.len() < one.args.len() {
        let n = other.args.len() as int;
        assert(right[n] == named_options(y)[0]);
        assert(left[n] == one.args[n]);
    }
    assert(one.args =~= left.take(one.args.len() as int));
    assert(other.args =~= right.take(other.args.len() as int));
    assert(named_options(x) =~= left.skip(one.args.len() as int));
    assert(named_options(y) =~= right.skip(other.args.len() as int));
    assert(x.len() == named_options(x).len() && y.len() == named_options(y).len());
    assert forall|i: int| 0 <= i < x.len() implies #[trigger] x[i] == y[i] by {
        let (p, q) = (named_options(x)[i]->List_0, named_options(y)[i]->List_0);
        assert(p[0] == q[0] && p[1] == q[1]);
        lemma_option(x[i].1, y[i].1);
    }
    assert(x =~= y);
    assert forall|key: Seq<char>| is_option(is_test, key) implies #[trigger] get(a, key) == get(
        b,
        key,
    ) by {
        let keep = |m: (Seq<char>, formal::Json)| is_option(is_test, m.0);
        lemma_kept(members(a), keep, key);
        lemma_kept(members(b), keep, key);
    }
}

/// Where a part is filtered, one more member at the end.
proof fn lemma_take_filter(
    of: Seq<(Seq<char>, formal::Json)>,
    keep: spec_fn((Seq<char>, formal::Json)) -> bool,
    i: int,
)
    requires
        0 <= i < of.len(),
    ensures
        of.take(i + 1).filter(keep) == if keep(of[i]) {
            of.take(i).filter(keep).push(of[i])
        } else {
            of.take(i).filter(keep)
        },
{
    reveal(Seq::filter);
    assert(of.take(i + 1).drop_last() =~= of.take(i));
}

/// The texts of some strings.
spec fn strings(of: Seq<&str>) -> Seq<Seq<char>> {
    of.map_values(|s: &str| s@)
}

/// What some values are in the formal definition.
spec fn values(of: Seq<Json>) -> Seq<formal::Json> {
    of.map_values(|j: Json| json(j))
}

/// Whether what is under this key is a value, which is no part of the module
/// whatever it looks like: a constant, an example, or what an aggregate gives
/// for no rows.
pub open spec fn is_held(key: Seq<char>) -> bool {
    key == "const"@ || key == "example"@ || key == "empty"@
}

/// A value with the parts in it that hold such a pattern as boxes, from the
/// inside out.
pub open spec fn boxed(j: formal::Json) -> formal::Json
    decreases j, 1nat,
{
    match box_of(boxed_inside(j)) {
        Some(instead) => instead,
        None => boxed_inside(j),
    }
}

/// The same of what is in it alone.
pub open spec fn boxed_inside(j: formal::Json) -> formal::Json
    decreases j, 0nat,
{
    match j {
        formal::Json::List(of) => formal::Json::List(
            Seq::new(
                of.len(),
                |i: int|
                    if 0 <= i < of.len() {
                        boxed(of[i])
                    } else {
                        formal::Json::Null
                    },
            ),
        ),
        formal::Json::Object(of) => formal::Json::Object(
            Seq::new(
                of.len(),
                |i: int|
                    if 0 <= i < of.len() {
                        (
                            of[i].0,
                            if is_held(of[i].0) {
                                of[i].1
                            } else {
                                boxed(of[i].1)
                            },
                        )
                    } else {
                        (Seq::empty(), formal::Json::Null)
                    },
            ),
        ),
        _ => j,
    }
}

/// The same of named values.
pub open spec fn boxed_all(of: Seq<(Seq<char>, formal::Json)>) -> Seq<(Seq<char>, formal::Json)> {
    Seq::new(of.len(), |i: int| (of[i].0, boxed(of[i].1)))
}

} // verus!

#[verus_spec(r => ensures r == is_held(key@))]
fn is_value(key: &str) -> bool {
    key == "const" || key == "example" || key == "empty"
}

/// A value with the parts in it that hold a pattern that is not read as boxes.
/// Adds the first such pattern of each to those found.
#[verus_spec(r =>
    ensures
        json(r) == boxed(json(of)),
        old(found)@.len() <= final(found)@.len(),
        final(found)@.len() == old(found)@.len() ==> json(r) == json(of),
    decreases json(of),
)]
pub(crate) fn boxing(of: Json, found: &mut Vec<String>) -> Json {
    proof! { lemma_json(of); }
    proof_decl! { let ghost j = json(of); }
    let at = of.at;
    let kind = match of.kind {
        Is::List(items) => {
            let mut all: Vec<Json> = Vec::with_capacity(items.len());
            #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
                invariant
                    iter.seq() == items@,
                    j == json(of),
                    j == listed(items@),
                    all@.len() == iter.index(),
                    old(found)@.len() <= found@.len(),
                    forall|k: int| 0 <= k < all@.len() ==> json(#[trigger] all@[k]) == boxed(j->List_0[k]),
                    found@.len() == old(found)@.len() ==>
                        forall|k: int| 0 <= k < all@.len() ==> json(#[trigger] all@[k]) == j->List_0[k],
            ))]
            for item in items {
                proof! { assert(j->List_0[iter.index() as int] == json(item)); }
                all.push(boxing(item, found));
            }
            Is::List(all)
        }
        Is::Object(members) => {
            let mut all: Vec<(String, Json)> = Vec::with_capacity(members.len());
            #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
                invariant
                    iter.seq() == members@,
                    j == json(of),
                    j == formal::Json::Object(members_of(members@)),
                    all@.len() == iter.index(),
                    old(found)@.len() <= found@.len(),
                    forall|k: int| 0 <= k < all@.len() ==> (#[trigger] all@[k]).0@ == j->Object_0[k].0
                        && json(all@[k].1) == if is_held(j->Object_0[k].0) { j->Object_0[k].1 } else { boxed(j->Object_0[k].1) },
                    found@.len() == old(found)@.len() ==>
                        forall|k: int| 0 <= k < all@.len() ==> json((#[trigger] all@[k]).1) == j->Object_0[k].1,
            ))]
            for (name, member) in members {
                proof! {
                    assert(j->Object_0[iter.index() as int].0 == name@);
                    assert(j->Object_0[iter.index() as int].1 == json(member));
                }
                let member = if is_value(&name) {
                    member
                } else {
                    boxing(member, found)
                };
                all.push((name, member));
            }
            Is::Object(all)
        }
        kind => kind,
    };
    let inside = Json { at, kind };
    proof! {
        lemma_json(inside);
        assert(j is List ==> json(inside)->List_0 =~= boxed_inside(j)->List_0);
        assert(j is Object ==> json(inside)->Object_0 =~= boxed_inside(j)->Object_0);
        assert(json(inside) == boxed_inside(j));
        assert(found@.len() == old(found)@.len() && j is List ==> json(inside)->List_0 =~= j->List_0);
        assert(found@.len() == old(found)@.len() && j is Object ==> json(inside)->Object_0 =~= j->Object_0);
    }
    match instead(&inside) {
        Some((pattern, instead)) => {
            found.push(pattern);
            instead
        }
        None => inside,
    }
}

/// What stands for a part that holds a pattern that is not read, with that
/// pattern: a test that asks whether the box is true, or the box itself.
#[verus_spec(r =>
    ensures
        r matches Some((pattern, it)) ==> box_of(json(*of)) == Some(json(it))
            && is_left(json(*of), pattern@),
        r is None ==> box_of(json(*of)) is None,
)]
fn instead(of: &Json) -> Option<(String, Json)> {
    proof! { lemma_json(*of); }
    proof_decl! { let ghost j = json(*of); }
    let Is::Object(members) = &of.kind else {
        return None;
    };
    let mut patterns: Vec<&str> = Vec::new();
    let mut args: Vec<Json> = Vec::new();
    let (name, asks) = if is_word(of, "op", "regex") {
        if let Some(test) = under(of, "test") {
            args.push(copy(test));
        }
        proof_decl! { let ghost first = values(args@); }
        if let Some(all) = list_under(of, "values") {
            #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
                invariant
                    iter.seq() == all@.map_values(|v: Json| &v),
                    values(args@) == first + values(all@).take(iter.index() as int),
                    strings(patterns@) == texts_among(values(all@), iter.index() as int),
            ))]
            for value in all {
                proof_decl! {
                    let ghost n = iter.index() as int;
                    let ghost before = args@;
                }
                constants(value, &mut patterns);
                args.push(copy(value));
                proof! {
                    assert(values(all@)[n] == json(*value));
                    assert(values(args@) =~= values(before).push(json(*value)));
                    assert(values(all@).take(n + 1) =~= values(all@).take(n).push(json(*value)));
                }
            }
            proof! { assert(values(all@).take(all@.len() as int) =~= values(all@)); }
        }
        let asks = asked_span(of);
        proof! {
            let part = asking(j)->0;
            assert(values(args@) =~= part.args);
            assert(strings(patterns@) =~= part.patterns);
            assert(asks@ =~= part.asks);
        }
        ("regex", asks)
    } else if is_word(of, "call", "capture") {
        let pattern = word_at(of, "pattern")?;
        patterns.push(pattern);
        if let Some(all) = list_under(of, "args") {
            copies(all, &mut args);
        }
        args.push(constant(text(pattern)));
        let asks = asked_of(of, "all", Asks::Groups, Asks::First);
        proof! {
            let part = asking(j)->0;
            assert(values(args@) =~= part.args);
            assert(strings(patterns@) =~= part.patterns);
        }
        ("capture", asks)
    } else if is_word(of, "call", "replace") && under(of, "dialect").is_some() {
        let all = list_under(of, "args")?;
        if all.len() < 2 {
            return None;
        }
        proof! { assert(values(all@)[1] == json(all@[1])); }
        constants(&all[1], &mut patterns);
        copies(all, &mut args);
        let asks = asked_of(of, "first", Asks::First, Asks::Groups);
        proof! {
            let part = asking(j)->0;
            assert(values(args@) =~= part.args);
            assert(strings(patterns@) =~= part.patterns);
        }
        ("replace", asks)
    } else {
        return None;
    };
    let unread = first_unread(of, &asks, &patterns)?;
    let made = box_for(name, args, of.at, members);
    proof! { assert(is_left(j, unread@)); }
    Some((unread.to_owned(), made))
}

/// What a test asks of its pattern, by its span.
#[verus_spec(r =>
    ensures
        r@ == match text_at(json(*of), "span"@) {
            Some(span) => seq![if span == "whole"@ { Asks::Whole } else { Asks::Part }],
            None => seq![Asks::Whole, Asks::Part],
        },
)]
fn asked_span(of: &Json) -> Vec<Asks> {
    let Some(span) = word_at(of, "span") else {
        return vec![Asks::Whole, Asks::Part];
    };
    let r = if span == "whole" {
        vec![Asks::Whole]
    } else {
        vec![Asks::Part]
    };
    proof! {
        assert(r@ =~= seq![if span@ == "whole"@ { Asks::Whole } else { Asks::Part }]);
    }
    r
}

/// The box of a part with these arguments and members, or the test that asks
/// whether it is true. An environment answers a box by its name and arguments,
/// so every option is an argument with its name: two parts that differ in one,
/// such as the group they capture, have to be two questions.
#[verus_spec(r =>
    ensures
        json(r) == box_written(name@, values(args@), members_of(members@)),
)]
fn box_for(name: &str, mut args: Vec<Json>, at: usize, members: &[(String, Json)]) -> Json {
    let is_test = name == "regex";
    proof_decl! {
        let ghost given = values(args@);
        let ghost all = members_of(members@);
    }
    let mut around = sort_members(is_test, members, &mut args);
    let args = list(args);
    let mut made = vec![
        ("box", text(name)),
        ("args", args),
        ("why", text("unsupported")),
        ("reads", text("args")),
        ("same_answer", text("always")),
        ("on_failure", text("missing")),
    ];
    proof_decl! {
        let ghost full = given + named_options(options_among(is_test, all));
    }
    proof! {
        assert(json(args)->List_0 =~= full);
        assert(written(made@) =~= call_box(name@, full));
    }
    if is_test {
        let inside = object(made);
        let yes = constant(boolean(true));
        let yes = list(vec![yes]);
        proof! {
            assert(json(yes)->List_0 =~= seq![constant_of(formal::Json::Bool(true))]);
        }
        made = vec![("test", inside), ("op", text("eq")), ("values", yes)];
    }
    proof_decl! { let ghost front = written(made@); }
    proof_decl! { let ghost kept = written(around@); }
    made.append(&mut around);
    let mut made = object(made);
    made.at = at;
    proof! { assert(json(made)->Object_0 =~= front + kept); }
    proof! {
        assert(json(made) =~= box_written(name@, given, all)) by {
            if is_test {
                assert(front =~= seq![
                    ("test"@, formal::Json::Object(call_box(name@, full))),
                    ("op"@, formal::Json::Str("eq"@)),
                    ("values"@, formal::Json::List(seq![constant_of(formal::Json::Bool(true))])),
                ]);
            }
        }
    }
    made
}

/// Adds each option of some members to the arguments of a box, with its name,
/// and gives the members that stay around it.
#[verus_spec(r =>
    ensures
        values(final(args)@) == values(old(args)@)
            + named_options(options_among(is_test, members_of(members@))),
        written(r@) == around_among(is_test, members_of(members@)),
)]
fn sort_members<'m>(
    is_test: bool,
    members: &'m [(String, Json)],
    args: &mut Vec<Json>,
) -> Vec<(&'m str, Json)> {
    let mut around: Vec<(&str, Json)> = Vec::new();
    proof_decl! {
        let ghost given = values(args@);
        let ghost all = members_of(members@);
        let ghost options = |m: (Seq<char>, formal::Json)| is_option(is_test, m.0);
        let ghost stays = |m: (Seq<char>, formal::Json)| is_around(is_test, m.0);
    }
    let mut i = 0;
    proof! {
        reveal(Seq::filter);
        assert(all.take(0) =~= Seq::empty());
        assert(values(args@) =~= given + named_options(all.take(0).filter(options)));
        assert(written(around@) =~= all.take(0).filter(stays));
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= members@.len(),
            all == members_of(members@),
            options == (|m: (Seq<char>, formal::Json)| is_option(is_test, m.0)),
            stays == (|m: (Seq<char>, formal::Json)| is_around(is_test, m.0)),
            values(args@) == given + named_options(all.take(i as int).filter(options)),
            written(around@) == all.take(i as int).filter(stays),
        decreases members@.len() - i,
    ))]
    while i < members.len() {
        let (key, of) = (members[i].0.as_str(), &members[i].1);
        proof! {
            assert(all[i as int] == (key@, json(*of)));
            lemma_take_filter(all, options, i as int);
            lemma_take_filter(all, stays, i as int);
        }
        proof_decl! {
            let ghost (before, kept) = (args@, around@);
            let ghost had = all.take(i as int).filter(options);
        }
        if stays_around(is_test, key) {
            around.push((key, copy(of)));
            proof! { assert(written(around@) =~= written(kept).push((key@, json(*of)))); }
        } else if !says_the_part(key) {
            let one = list(vec![text(key), option(of)]);
            proof! {
                assert(json(one)->List_0 =~= seq![
                    formal::Json::Str(key@),
                    option_json(json(*of)),
                ]);
            }
            args.push(one);
            proof! {
                assert(values(args@) =~= values(before).push(json(one)));
                assert(named_options(had.push(all[i as int])) =~= named_options(had).push(
                    json(one),
                ));
            }
        }
        i += 1;
    }
    proof! { assert(all.take(i as int) =~= all); }
    around
}

/// Whether a key says what its part is or reads.
#[verus_spec(r => ensures r == is_said(key@))]
fn says_the_part(key: &str) -> bool {
    key == "test"
        || key == "op"
        || key == "values"
        || key == "call"
        || key == "args"
        || key == "pattern"
}

/// Whether a key stays around the box.
#[verus_spec(r => ensures r == is_around(is_test, key@))]
fn stays_around(is_test: bool, key: &str) -> bool {
    (is_test && (key == "missing" || key == "negated"))
        || key == "written"
        || key == "from"
        || key == "at"
        || key == "via"
}

#[verus_spec(r => ensures json(r) == constant_of(json(of)))]
fn constant(of: Json) -> Json {
    proof_decl! { let ghost v = json(of); }
    let r = object(vec![("const", of)]);
    proof! { assert(json(r)->Object_0 =~= seq![("const"@, v)]); }
    r
}

/// What an option is set to, as a term. One open over listed candidates stays
/// open over them; one open over `any` becomes a constant.
#[verus_spec(r => ensures json(r) == option_json(json(*of)))]
fn option(of: &Json) -> Json {
    proof! { lemma_json(*of); }
    let open = list_under(of, "open").is_some();
    let Is::Object(members) = &of.kind else {
        return constant(copy(of));
    };
    if !open {
        return constant(copy(of));
    }
    proof_decl! { let ghost all = members_of(members@); }
    let mut each: Vec<(&str, Json)> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= members@.len(),
            all == members_of(members@),
            each@.len() == i,
            forall|k: int| 0 <= k < i ==> (#[trigger] written(each@)[k]) == open_member(all[k]),
        decreases members@.len() - i,
    ))]
    while i < members.len() {
        let (key, of) = (members[i].0.as_str(), &members[i].1);
        proof! {
            lemma_json(*of);
            assert(all[i as int] == (key@, json(*of)));
        }
        proof_decl! { let ghost before = each@; }
        let member = match &of.kind {
            Is::List(any) if key == "open" => constants_of(any),
            _ => copy(of),
        };
        each.push((key, member));
        proof! {
            assert(written(each@) =~= written(before).push((key@, json(member))));
            assert(open_member(all[i as int]) == (key@, json(member)));
        }
        i += 1;
    }
    let r = object(each);
    proof! { assert(json(r)->Object_0 =~= all.map_values(|m| open_member(m))); }
    r
}

/// Each of some values as a constant.
#[verus_spec(r =>
    ensures
        json(r) == formal::Json::List(values(any@).map_values(|one| constant_of(one))),
)]
fn constants_of(any: &[Json]) -> Json {
    let mut all: Vec<Json> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= any@.len(),
            all@.len() == i,
            forall|k: int| 0 <= k < i ==> json(#[trigger] all@[k]) == constant_of(json(any@[k])),
        decreases any@.len() - i,
    ))]
    while i < any.len() {
        all.push(constant(copy(&any[i])));
        i += 1;
    }
    let r = list(all);
    proof! { assert(json(r)->List_0 =~= values(any@).map_values(|one| constant_of(one))); }
    r
}

/// Adds a copy of each of some values.
#[verus_spec(
    ensures
        values(final(to)@) == values(old(to)@) + values(all@),
)]
fn copies(all: &[Json], to: &mut Vec<Json>) {
    let mut i = 0;
    proof! { assert(values(to@) =~= values(old(to)@) + values(all@).take(0)); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= all@.len(),
            values(to@) == values(old(to)@) + values(all@).take(i as int),
        decreases all@.len() - i,
    ))]
    while i < all.len() {
        proof_decl! { let ghost before = to@; }
        let one = copy(&all[i]);
        to.push(one);
        proof! {
            assert(values(to@) =~= values(before).push(json(one)));
            assert(values(all@).take(i + 1) =~= values(all@).take(i as int).push(json(one)));
        }
        i += 1;
    }
    proof! { assert(values(all@).take(i as int) =~= values(all@)); }
}

/// The list under a key.
#[verus_spec(r =>
    ensures
        r matches Some(all) ==> list_at(json(*of), key@) == values(all@)
            && get(json(*of), key@) matches Some(formal::Json::List(_)),
        r is None ==> list_at(json(*of), key@) == Seq::<formal::Json>::empty()
            && !(get(json(*of), key@) matches Some(formal::Json::List(_))),
)]
fn list_under<'j>(of: &'j Json, key: &str) -> Option<&'j Vec<Json>> {
    let under = under(of, key)?;
    proof! { lemma_json(*under); }
    match &under.kind {
        Is::List(all) => Some(all),
        _ => None,
    }
}

/// The text under a key.
#[verus_spec(r =>
    ensures
        r matches Some(word) ==> text_at(json(*of), key@) == Some(word@),
        r is None ==> text_at(json(*of), key@) is None,
)]
fn word_at<'j>(of: &'j Json, key: &str) -> Option<&'j str> {
    word_of(under(of, key)?)
}

/// Whether the text under a key is this one.
#[verus_spec(r => ensures r == (text_at(json(*of), key@) == Some(word@)))]
fn is_word(of: &Json, key: &str, word: &str) -> bool {
    match word_at(of, key) {
        Some(it) => it == word,
        None => false,
    }
}

/// What is asked of a pattern, by the key that says one match or every one.
#[verus_spec(r => ensures r@ == asked(json(*of), key@, yes, no))]
fn asked_of(of: &Json, key: &str, yes: Asks, no: Asks) -> Vec<Asks> {
    let r = match under(of, key) {
        Some(says) => match says.kind {
            Is::Bool(true) => vec![yes],
            Is::Bool(false) => vec![no],
            _ => vec![yes, no],
        },
        None => vec![no],
    };
    proof! { assert(r@ =~= asked(json(*of), key@, yes, no)); }
    r
}

/// Adds the texts a term is, where it is a constant or an open one of them.
#[verus_spec(
    ensures
        strings(final(to)@) == strings(old(to)@) + texts_of(json(*of)),
    decreases json(*of),
)]
fn constants<'j>(of: &'j Json, to: &mut Vec<&'j str>) {
    if let Some(text) = word_at(of, "const") {
        to.push(text);
        proof! { assert(strings(to@) =~= strings(old(to)@) + texts_of(json(*of))); }
    } else if let Some(any) = list_under(of, "open") {
        proof! {
            lemma_smaller(json(*of), "open"@);
            assert(strings(to@) =~= strings(old(to)@) + texts_among(values(any@), 0));
        }
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= any@.len(),
                is_smaller_than(values(any@), json(*of)),
                strings(to@) == strings(old(to)@) + texts_among(values(any@), i as int),
            decreases any@.len() - i,
        ))]
        while i < any.len() {
            proof! { assert(values(any@)[i as int] == json(any@[i as int])); }
            constants(&any[i], to);
            i += 1;
            proof! { assert(strings(to@) =~= strings(old(to)@) + texts_among(values(any@), i as int)); }
        }
    }
    proof! { assert(strings(to@) =~= strings(old(to)@) + texts_of(json(*of))); }
}

/// Every letter case a part may have.
#[verus_spec(r => ensures r@ == cases_of(json(*of)))]
fn cases_in(of: &Json) -> Vec<Case> {
    let Some(case) = under(of, "case") else {
        let r = vec![Case::Exact];
        proof! { assert(r@ =~= cases_of(json(*of))); }
        return r;
    };
    let r = match under(case, "open") {
        Some(open) => {
            proof! { lemma_json(*open); }
            match &open.kind {
                Is::List(any) => {
                    let mut all: Vec<Case> = Vec::new();
                    let mut i = 0;
                    #[cfg_attr(verus_keep_ghost, verus_spec(
                        invariant
                            i <= any@.len(),
                            all@ == cases_among(values(any@), i as int),
                        decreases any@.len() - i,
                    ))]
                    while i < any.len() {
                        proof! { assert(values(any@)[i as int] == json(any@[i as int])); }
                        if let Some(case) = case_of(&any[i]) {
                            all.push(case);
                        }
                        i += 1;
                    }
                    all
                }
                _ => vec![Case::Exact, Case::Ascii, Case::Simple],
            }
        }
        None => vec![match case_of(case) {
            Some(case) => case,
            None => Case::Exact,
        }],
    };
    proof! { assert(r@ =~= cases_of(json(*of))); }
    r
}

/// Whether the evaluator reads a pattern. Trusted, since
/// `opentide_mir::is_pattern_read` says only what a yes means, for it says no
/// where its budget ends: this names its answer.
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r == mir_reads(dialect, pattern@, flags@, case, asks),
        r ==> read_pattern(dialect, pattern@, flags@, case, asks) is Some,
)]
pub fn ask_mir(dialect: Dialect, pattern: &str, flags: &str, case: Case, asks: Asks) -> bool {
    is_pattern_read(dialect, pattern, flags, case, asks)
}

/// Whether it reads one under each of some cases, for each thing asked of it.
#[verus_spec(r => ensures r == is_taken_in_all(dialect, pattern@, flags@, cases@, asks@))]
fn reads_all(dialect: Dialect, pattern: &str, flags: &str, cases: &[Case], asks: &[Asks]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= cases@.len(),
            forall|c: int, a: int| 0 <= c < i && 0 <= a < asks@.len() ==> is_taken(
                dialect, pattern@, flags@, #[trigger] cases@[c], #[trigger] asks@[a]),
        decreases cases@.len() - i,
    ))]
    while i < cases.len() {
        let mut k = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i < cases@.len(),
                k <= asks@.len(),
                forall|a: int| 0 <= a < k ==> is_taken(
                    dialect, pattern@, flags@, cases@[i as int], #[trigger] asks@[a]),
            decreases asks@.len() - k,
        ))]
        while k < asks.len() {
            if !ask_mir(dialect, pattern, flags, cases[i], asks[k]) {
                proof! {
                    assert(cases@.contains(cases@[i as int]));
                    assert(asks@.contains(asks@[k as int]));
                    assert(!is_taken(dialect, pattern@, flags@, cases@[i as int], asks@[k as int]));
                }
                return false;
            }
            k += 1;
        }
        i += 1;
    }
    true
}

/// The first of some patterns that is not read, under each letter case the part
/// may have.
#[verus_spec(r =>
    ensures
        r matches Some(pattern) ==> strings(patterns@).contains(pattern@),
        r matches Some(pattern) ==> (dialect_in(json(*of)) matches Some(dialect)
            && !is_taken_in_all(dialect, pattern@, flags_in(json(*of)), cases_of(json(*of)), asks@)),
        r is None ==> (dialect_in(json(*of)) matches Some(dialect) ==> forall|i: int|
            0 <= i < patterns@.len() ==> is_taken_in_all(dialect, (#[trigger] patterns@[i])@,
                flags_in(json(*of)), cases_of(json(*of)), asks@)),
)]
fn first_unread<'j>(of: &Json, asks: &[Asks], patterns: &[&'j str]) -> Option<&'j str> {
    let dialect = dialect_of(under(of, "dialect")?)?;
    let flags = word_at(of, "flags").unwrap_or_default();
    proof! {
        reveal_strlit("");
        assert(flags@ =~= flags_in(json(*of)));
    }
    let cases = cases_in(of);
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= patterns@.len(),
            flags@ == flags_in(json(*of)),
            cases@ == cases_of(json(*of)),
            dialect_in(json(*of)) == Some(dialect),
            forall|k: int| 0 <= k < i ==> is_taken_in_all(dialect, (#[trigger] patterns@[k])@,
                flags@, cases@, asks@),
        decreases patterns@.len() - i,
    ))]
    while i < patterns.len() {
        if !reads_all(dialect, patterns[i], flags, cases.as_slice(), asks) {
            proof! { assert(strings(patterns@)[i as int] == patterns@[i as int]@); }
            return Some(patterns[i]);
        }
        i += 1;
    }
    None
}

#[verus_spec(r =>
    ensures
        r matches Some(word) ==> json(*of) == formal::Json::Str(word@),
        r is None ==> !(json(*of) is Str),
)]
fn word_of(of: &Json) -> Option<&str> {
    match &of.kind {
        Is::Str(word) => Some(word),
        _ => None,
    }
}

/// The dialect that a value states.
#[verus_spec(r => ensures r == option_word::<Dialect>(json(*of)))]
fn dialect_of(of: &Json) -> Option<Dialect> {
    proof! {
        reveal_strlit("re2");
        reveal_strlit("pcre");
        reveal_strlit("java");
        reveal_strlit("rust");
        reveal_strlit("oniguruma");
        reveal_strlit("lucene");
        reveal_strlit("kusto");
        assert("pcre"@[0] != "java"@[0] && "pcre"@[0] != "rust"@[0] && "java"@[0] != "rust"@[0]);
    }
    let found = match word_of(of) {
        Some(word) => {
            if word == "re2" {
                Some(Dialect::Re2)
            } else if word == "pcre" {
                Some(Dialect::Pcre)
            } else if word == "java" {
                Some(Dialect::Java)
            } else if word == "rust" {
                Some(Dialect::Rust)
            } else if word == "oniguruma" {
                Some(Dialect::Oniguruma)
            } else if word == "lucene" {
                Some(Dialect::Lucene)
            } else if word == "kusto" {
                Some(Dialect::Kusto)
            } else {
                None
            }
        }
        None => None,
    };
    proof! {
        match found {
            Some(it) => lemma_word(it, json(*of)),
            None => assert forall|it: Dialect| #[trigger] it.word() != value_of(json(*of)) by {},
        }
    }
    found
}

/// The letter case that a value states.
#[verus_spec(r => ensures r == option_word::<Case>(json(*of)))]
fn case_of(of: &Json) -> Option<Case> {
    proof! {
        reveal_strlit("exact");
        reveal_strlit("ascii");
        reveal_strlit("simple");
        reveal_strlit("full");
        assert("exact"@[0] != "ascii"@[0]);
    }
    let found = match word_of(of) {
        Some(word) => {
            if word == "exact" {
                Some(Case::Exact)
            } else if word == "ascii" {
                Some(Case::Ascii)
            } else if word == "simple" {
                Some(Case::Simple)
            } else if word == "full" {
                Some(Case::Full)
            } else {
                None
            }
        }
        None => None,
    };
    proof! {
        match found {
            Some(it) => lemma_word(it, json(*of)),
            None => assert forall|it: Case| #[trigger] it.word() != value_of(json(*of)) by {},
        }
    }
    found
}

#[cfg(test)]
mod tests {
    use super::{Asks, Case, Dialect, Is, Json, ask_mir, asked_of, asked_span, boxing, cases_in};
    use opentide_mir::read_text;

    fn read(part: &str) -> Json {
        read_text(part).unwrap_or_else(|wrong| panic!("{wrong:?}: {part}"))
    }

    fn same(a: &Json, b: &Json) -> bool {
        match (&a.kind, &b.kind) {
            (Is::Null, Is::Null) => true,
            (Is::Bool(a), Is::Bool(b)) => a == b,
            (Is::Int(a), Is::Int(b)) => a == b,
            (Is::Str(a), Is::Str(b)) => a == b,
            (Is::List(a), Is::List(b)) => {
                a.len() == b.len() && a.iter().zip(b).all(|(a, b)| same(a, b))
            }
            (Is::Object(a), Is::Object(b)) => {
                a.len() == b.len() && a.iter().zip(b).all(|(a, b)| a.0 == b.0 && same(&a.1, &b.1))
            }
            _ => false,
        }
    }

    /// Whether a part becomes another, and how many patterns were found in it.
    #[track_caller]
    fn becomes(part: &str, other: &str, many: usize) {
        let mut found = Vec::new();
        let of = boxing(read(part), &mut found);
        assert!(same(&of, &read(other)), "{part}");
        assert_eq!(found.len(), many, "{part}");
    }

    #[track_caller]
    fn stays(part: &str) {
        becomes(part, part, 0);
    }

    #[track_caller]
    fn is_boxed(part: &str) {
        let mut found = Vec::new();
        assert!(
            !same(&boxing(read(part), &mut found), &read(part)),
            "{part}"
        );
        assert_eq!(found.len(), 1, "{part}");
    }

    /// The one trusted function: it gives the evaluator's answer to what it is
    /// asked, each part of the question as it is.
    #[test]
    fn the_evaluator_is_asked_what_is_asked() {
        let onig = |asks| ask_mir(Dialect::Oniguruma, "a", "", Case::Exact, asks);
        assert!(onig(Asks::First));
        assert!(!onig(Asks::Groups));
        let re2 = |pattern, flags, case| ask_mir(Dialect::Re2, pattern, flags, case, Asks::Part);
        assert!(re2("a", "s", Case::Simple));
        assert!(!re2(r"\p{Greek}", "", Case::Exact));
        assert!(!re2("a", "x", Case::Exact));
        assert!(!re2("a", "", Case::Full));
    }

    #[test]
    fn what_a_test_says_beside_its_pattern_stays() {
        let of = r#"{"test":{"field":"a"},"op":"regex","values":[{"const":"b"},{"const":"\\p{Greek}"}],"case":"exact","dialect":"re2","span":"part","missing":true,"negated":true,"written":"!~","at":[1,2]}"#;
        let to = r#"{"test":{"box":"regex","args":[{"field":"a"},{"const":"b"},{"const":"\\p{Greek}"},["case",{"const":"exact"}],["dialect",{"const":"re2"}],["span",{"const":"part"}]],"why":"unsupported","reads":"args","same_answer":"always","on_failure":"missing"},"op":"eq","values":[{"const":true}],"missing":true,"negated":true,"written":"!~","at":[1,2]}"#;
        becomes(of, to, 1);
        // The same inside another part, whose own members stay.
        let around = |part: &str| format!(r#"{{"any":[{part},{part}],"at":[0,2]}}"#);
        becomes(&around(of), &around(to), 2);
    }

    #[test]
    fn a_call_keeps_its_arguments() {
        becomes(
            r#"{"call":"capture","args":[{"field":"a"}],"pattern":"\\p{Greek}","dialect":"java","case":"exact","at":[1,2]}"#,
            r#"{"box":"capture","args":[{"field":"a"},{"const":"\\p{Greek}"},["dialect",{"const":"java"}],["case",{"const":"exact"}]],"why":"unsupported","reads":"args","same_answer":"always","on_failure":"missing","at":[1,2]}"#,
            1,
        );
        becomes(
            r#"{"call":"replace","args":[{"field":"a"},{"const":"\\p{Greek}"},{"const":""}],"dialect":"java","case":"exact"}"#,
            r#"{"box":"replace","args":[{"field":"a"},{"const":"\\p{Greek}"},{"const":""},["dialect",{"const":"java"}],["case",{"const":"exact"}]],"why":"unsupported","reads":"args","same_answer":"always","on_failure":"missing"}"#,
            1,
        );
        // Without a dialect the text is no pattern.
        stays(
            r#"{"call":"replace","args":[{"field":"a"},{"const":"\\p{Greek}"},{"const":""}],"case":"exact"}"#,
        );
    }

    #[test]
    fn every_reading_of_an_open_part_is_asked() {
        let test = |values: &str, case: &str| {
            format!(
                r#"{{"test":{{"field":"a"}},"op":"regex","values":[{values}],"case":{case},"dialect":"re2","span":"part","missing":false}}"#
            )
        };
        let one = r#"{"const":"a"}"#;
        let other = r#"{"open":[{"const":"a"},{"const":"\\p{Greek}"}],"id":"x","reason":"y"}"#;
        stays(&test(one, r#""simple""#));
        stays(&test(
            one,
            r#"{"open":["exact","simple"],"id":"x","reason":"y"}"#,
        ));
        is_boxed(&test(other, r#""exact""#));
        // Under `full` no pattern is read.
        is_boxed(&test(
            one,
            r#"{"open":["exact","full"],"id":"x","reason":"y"}"#,
        ));
        // A pattern that an event holds is not known here.
        stays(&test(r#"{"field":"b"}"#, r#""exact""#));
    }

    #[test]
    fn what_is_asked_of_a_pattern_counts() {
        // More than the first match is not read in Oniguruma's dialect.
        let capture = |more: &str| {
            format!(
                r#"{{"call":"capture","args":[{{"field":"a"}}],"pattern":"a","dialect":"oniguruma","case":"exact"{more}}}"#
            )
        };
        stays(&capture(""));
        is_boxed(&capture(r#","all":true"#));
        let replace = |more: &str| {
            format!(
                r#"{{"call":"replace","args":[{{"field":"a"}},{{"const":"a"}},{{"const":""}}],"dialect":"oniguruma","case":"exact"{more}}}"#
            )
        };
        stays(&replace(r#","first":true"#));
        is_boxed(&replace(""));
    }

    #[test]
    fn parts_that_differ_in_an_option_are_boxes_that_differ() {
        let capture = |more: &str| {
            let part = format!(
                r#"{{"call":"capture","args":[{{"field":"a"}}],"pattern":"\\p{{Greek}}","dialect":"re2"{more}}}"#
            );
            boxing(read(&part), &mut Vec::new())
        };
        let every = [
            "",
            r#","case":"simple""#,
            r#","group":1"#,
            r#","group":2"#,
            r#","all":true"#,
            r#","all":true,"max":5"#,
            r#","no_match":"empty""#,
            r#","flags":"s""#,
            r#","lists":"each""#,
        ];
        for (n, one) in every.iter().enumerate() {
            for other in &every[..n] {
                assert!(!same(&capture(one), &capture(other)), "{one} {other}");
            }
        }
        // An open one is open in the box too.
        becomes(
            r#"{"call":"capture","args":[],"pattern":"\\p{Greek}","dialect":"re2","case":{"open":["exact","simple"],"id":"x","reason":"y"}}"#,
            r#"{"box":"capture","args":[{"const":"\\p{Greek}"},["dialect",{"const":"re2"}],["case",{"open":[{"const":"exact"},{"const":"simple"}],"id":"x","reason":"y"}]],"why":"unsupported","reads":"args","same_answer":"always","on_failure":"missing"}"#,
            1,
        );
    }

    #[test]
    fn a_value_is_no_part_whatever_it_looks_like() {
        let part = r#"{"call":"capture","pattern":"\\p{Greek}","dialect":"re2","case":"exact"}"#;
        for key in ["const", "example", "empty"] {
            stays(&format!(r#"{{"{key}":{part}}}"#));
        }
        is_boxed(&format!(r#"{{"of":{part}}}"#));
    }

    /// What a part leaves open is asked in every way. Some of this changes no
    /// box, so it is read from the helpers.
    #[test]
    fn what_a_part_leaves_open_is_asked_every_way() {
        let open = read(r#"{"all":{"open":[true,false]},"case":{"open":"any"}}"#);
        assert!(asked_span(&open) == [Asks::Whole, Asks::Part]);
        assert!(asked_of(&open, "all", Asks::Groups, Asks::First) == [Asks::Groups, Asks::First]);
        assert!(matches!(
            cases_in(&open)[..],
            [Case::Exact, Case::Ascii, Case::Simple]
        ));
        // In Oniguruma's dialect the first match is read and every one is not:
        // here only the second ask of the two is unread.
        is_boxed(
            r#"{"call":"replace","args":[{"field":"a"},{"const":"a"},{"const":""}],"dialect":"oniguruma","first":{"open":[true,false]}}"#,
        );
        is_boxed(
            r#"{"op":"regex","values":[{"open":[{"const":"a"},{"open":[{"const":"\\p{Greek}"}]}]}],"dialect":"re2"}"#,
        );
    }

    /// The flags and the dialect of a part are the ones asked with, and its box
    /// stands where it stood.
    #[test]
    fn a_box_is_of_its_part_where_it_stands() {
        let test = |dialect: &str, pattern: &str, more: &str| {
            format!(
                r#"{{"op":"regex","values":[{{"const":"{pattern}"}}],"dialect":"{dialect}"{more}}}"#
            )
        };
        stays(&test("re2", "a", ""));
        is_boxed(&test("re2", "a", r#","flags":"x""#));
        stays(&test("rust", r"\\u0041", ""));
        is_boxed(&test("re2", r"\\u0041", ""));
        becomes(
            r#"{"call":"capture","pattern":"\\p{Greek}","dialect":"java","from":"rule","via":[1]}"#,
            r#"{"box":"capture","args":[{"const":"\\p{Greek}"},["dialect",{"const":"java"}]],"why":"unsupported","reads":"args","same_answer":"always","on_failure":"missing","from":"rule","via":[1]}"#,
            1,
        );
        let mut part = read(&test("re2", "a", r#","flags":"x""#));
        part.at = 7;
        assert_eq!(boxing(part, &mut Vec::new()).at, 7);
    }
}
